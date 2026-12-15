module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Covering a complex sup ball by a Gaussian grid

Normalize by the center and the radius before rounding. Take the product of
the same finite integer-pair box in every complex coordinate, then enumerate
that product directly to give the centers and their count.
-/

namespace GaussianGridBallCoverTeaching

open Metric Set

noncomputable section

private def gaussianValue (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private def nearestGaussian (z : ℂ) : ℤ × ℤ :=
  (round z.re, round z.im)

private def integerBox (M : ℕ) : Finset ℤ :=
  Finset.Icc (-(M : ℤ)) M

-- project-04 · P.M97394 · lines 47–59 · adapted
/-- Rounding stays inside the prescribed closed integer interval. -/
private theorem round_mem_integerBox {x K : ℝ} {M : ℕ} (hx : |x| < K) (hKM : K ≤ M) :
    round x ∈ integerBox M := by
  have xBounds := abs_lt.mp hx
  have roundBounds := abs_le.mp (abs_sub_round x)
  have lower : (-(M : ℝ)) - 1 < (round x : ℝ) := by linarith
  have upper : (round x : ℝ) < M + 1 := by linarith
  have lowerInt : -(M : ℤ) - 1 < round x := by exact_mod_cast lower
  have upperInt : round x < (M : ℤ) + 1 := by exact_mod_cast upper
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

-- project-04 · P.M97394 · lines 61–76 · adapted
/-- Two rounding errors of size at most one half give squared distance at most one half. -/
private theorem gaussianRoundingError (z : ℂ) :
    ‖z - gaussianValue (nearestGaussian z)‖ < 1 := by
  let e := z - gaussianValue (nearestGaussian z)
  have reError : e.re = z.re - round z.re := by simp [e, gaussianValue, nearestGaussian]
  have imError : e.im = z.im - round z.im := by simp [e, gaussianValue, nearestGaussian]
  have reSquare : e.re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [reError]
    exact sq_le_sq.mpr (by simpa using abs_sub_round z.re)
  have imSquare : e.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [imError]
    exact sq_le_sq.mpr (by simpa using abs_sub_round z.im)
  have normSquared : ‖e‖ ^ 2 = e.re ^ 2 + e.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  change ‖e‖ < 1
  nlinarith [norm_nonneg e]

-- project-04 · P.M97394 · lines 83–96 · adapted
private def grid (n M : ℕ) : Finset (Fin n → ℤ × ℤ) :=
  Fintype.piFinset fun _ => integerBox M ×ˢ integerBox M

private theorem grid_card (n M : ℕ) : (grid n M).card = (2 * M + 1) ^ (2 * n) := by
  have boxCard : (integerBox M).card = 2 * M + 1 := by
    rw [integerBox, Int.card_Icc]
    omega
  calc
    (grid n M).card = ((2 * M + 1) ^ 2) ^ n := by
      simp only [grid, Fintype.card_piFinset, Finset.card_product, boxCard,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_two]
    _ = (2 * M + 1) ^ (2 * n) := (pow_mul _ _ _).symm

-- project-04 · P.M97394 · lines 78–135 · adapted
/-- The number of grid centers depends on dimension and radius ratio, not on
the translation or the positive common scale. -/
theorem existsUniformBallCover (n : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ N : ℕ, (N : ℝ) ≤ (2 * K + 3) ^ (2 * n) ∧
      ∀ t > (0 : ℝ), ∀ y : Fin n → ℂ,
        ∃ p : Fin N → (Fin n → ℂ), ball y (K * t) ⊆ ⋃ i, ball (p i) t := by
  classical
  let M := ⌈K⌉₊
  let G := grid n M
  refine ⟨G.card, ?_, ?_⟩
  · have cardExact : G.card = (2 * M + 1) ^ (2 * n) := grid_card n M
    have ceilBound : (M : ℝ) < K + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [cardExact]
    push_cast
    apply pow_le_pow_left₀ (by positivity)
    linarith
  · intro t ht y
    let center (g : ↥G) : Fin n → ℂ := fun j => y j + (t : ℂ) * gaussianValue (g.val j)
    refine ⟨fun i => center (G.equivFin.symm i), ?_⟩
    intro z hz
    let normalized (j : Fin n) : ℂ := (z j - y j) / (t : ℂ)
    let rounded (j : Fin n) : ℤ × ℤ := nearestGaussian (normalized j)
    have coordDist : ∀ j, dist (z j) (y j) < K * t :=
      (dist_pi_lt_iff (show 0 < K * t by positivity)).1 (mem_ball.1 hz)
    have insideRadius (j : Fin n) : ‖normalized j‖ < K := by
      change ‖(z j - y j) / (t : ℂ)‖ < K
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, div_lt_iff₀ ht, ← dist_eq_norm]
      exact coordDist j
    have roundedInGrid : rounded ∈ G := by
      change rounded ∈ Fintype.piFinset (fun _ => integerBox M ×ˢ integerBox M)
      refine Fintype.mem_piFinset.mpr fun j => ?_
      apply Finset.mem_product.mpr
      exact ⟨round_mem_integerBox ((Complex.abs_re_le_norm _).trans_lt (insideRadius j)) (Nat.le_ceil K),
        round_mem_integerBox ((Complex.abs_im_le_norm _).trans_lt (insideRadius j)) (Nat.le_ceil K)⟩
    let g : ↥G := ⟨rounded, roundedInGrid⟩
    refine mem_iUnion.mpr ⟨G.equivFin g, ?_⟩
    change z ∈ ball (center (G.equivFin.symm (G.equivFin g))) t
    rw [Equiv.symm_apply_apply, mem_ball, dist_pi_lt_iff ht]
    intro j
    rw [dist_eq_norm]
    have tC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hScaled :
        z j - center g j = (t : ℂ) * (normalized j - gaussianValue (rounded j)) := by
      change z j - (y j + (t : ℂ) * gaussianValue (rounded j)) =
        (t : ℂ) * ((z j - y j) / (t : ℂ) - gaussianValue (rounded j))
      field_simp
      ring
    calc
      ‖z j - center g j‖ = t * ‖normalized j - gaussianValue (rounded j)‖ := by
        rw [hScaled, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      _ < t * 1 := mul_lt_mul_of_pos_left (gaussianRoundingError (normalized j)) ht
      _ = t := mul_one t

end

end GaussianGridBallCoverTeaching
