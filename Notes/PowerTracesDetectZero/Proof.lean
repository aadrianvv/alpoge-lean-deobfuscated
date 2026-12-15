module

public import P.Arithmetic.L.LinearFactorNewtonIdentities

@[expose] public section

noncomputable section

namespace PowerTracesDetectZeroTeaching

open Polynomial Module

-- project-02 · P.M67563 · lines 20–25 · adapted
/-- Evaluating the multiplication characteristic polynomial gives a field norm. -/
private theorem evalMultiplicationCharpoly {k K : Type*} [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] (u : K) (t : k) :
    (Algebra.lmul k K u).charpoly.eval t = Algebra.norm k (algebraMap k K t - u) := by
  have multiplication :
      algebraMap k (Module.End k K) t - Algebra.lmul k K u =
        Algebra.lmul k K (algebraMap k K t - u) := by
    ext x
    simp [Algebra.smul_def]
  rw [LinearMap.eval_charpoly, multiplication, ← Algebra.norm_apply]

variable {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K] [FiniteDimensional k K]

-- project-02 · P.M67563 · lines 15–27 · adapted
theorem multiplicationCharpolySplitsOverEmbeddings (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] (u : K) :
    (Algebra.lmul k K u).charpoly.map (algebraMap k Ω) = ∏ σ : K →ₐ[k] Ω, (X - C (σ u)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (algebraMap k Ω).injective)
  rintro _ ⟨t, rfl⟩
  calc
    eval (algebraMap k Ω t) ((Algebra.lmul k K u).charpoly.map (algebraMap k Ω)) =
        algebraMap k Ω (Algebra.norm k (algebraMap k K t - u)) := by
          rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval, evalMultiplicationCharpoly]
    _ = ∏ σ : K →ₐ[k] Ω, (algebraMap k Ω t - σ u) := by
          rw [Algebra.norm_eq_prod_embeddings k Ω]
          exact Finset.prod_congr rfl fun σ _ => by rw [map_sub, AlgHom.commutes]
    _ = eval (algebraMap k Ω t) (∏ σ : K →ₐ[k] Ω, (X - C (σ u))) := by
          simp [eval_prod]

-- project-02 · P.M67563 · lines 29–31 · adapted
private theorem coefficientOverEmbeddings (Ω : Type*) [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] (u : K) (i : ℕ) :
    algebraMap k Ω ((Algebra.lmul k K u).charpoly.coeff i) =
      (∏ σ : K →ₐ[k] Ω, (X - C (σ u))).coeff i := by
  rw [← multiplicationCharpolySplitsOverEmbeddings Ω u, coeff_map]

-- project-02 · P.M67563 · lines 33–43 · adapted
/-- Transport the linear-factor Newton identity through the algebraic closure. -/
theorem newtonIdentityForPowerTraces (u : K) {j : ℕ} (withinDegree : j ≤ finrank k K) :
    ∑ i ∈ Finset.range j, (Algebra.lmul k K u).charpoly.coeff (finrank k K - i) *
        Algebra.trace k K (u ^ (j - i)) =
      -(j : k) * (Algebra.lmul k K u).charpoly.coeff (finrank k K - j) := by
  let Ω := AlgebraicClosure k
  have traceOverEmbeddings (m : ℕ) :
      algebraMap k Ω (Algebra.trace k K (u ^ m)) = ∑ σ : K →ₐ[k] Ω, (σ u) ^ m := by
    rw [trace_eq_sum_embeddings]
    simp only [map_pow]
  have embeddingCount := AlgHom.card k K Ω
  have rootNewton := ArithmeticCore.FrobeniusProjectiveFiltration.newton_identity_prod_linear_factors
    (fun σ : K →ₐ[k] Ω => σ u) (embeddingCount ▸ withinDegree)
  apply (algebraMap k Ω).injective
  simp only [map_sum, map_mul, map_neg, map_natCast, coefficientOverEmbeddings, traceOverEmbeddings]
  simpa only [embeddingCount] using rootNewton

-- project-02 · P.M67563 · lines 45–70 · adapted
/-- Only the last Newton identity is needed: the constant coefficient is a norm. -/
theorem eqZeroOfFirstPowerTracesZero {u : K}
    (tracesVanish : ∀ j, j < finrank k K → Algebra.trace k K (u ^ (j + 1)) = 0) : u = 0 := by
  let d := finrank k K
  have terminalNewton := newtonIdentityForPowerTraces u (j := d) le_rfl
  have allTermsZero :
      ∑ i ∈ Finset.range d, (Algebra.lmul k K u).charpoly.coeff (d - i) *
          Algebra.trace k K (u ^ (d - i)) = 0 := by
    refine Finset.sum_eq_zero fun i inRange => ?_
    have iBeforeDegree := Finset.mem_range.mp inRange
    have positiveIndex : d - i = (d - i - 1) + 1 := by omega
    rw [positiveIndex, tracesVanish (d - i - 1) (by omega), mul_zero]
  have dNonzero : (d : k) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have constantZero : (Algebra.lmul k K u).charpoly.coeff 0 = 0 := by
    rw [allTermsZero, Nat.sub_self] at terminalNewton
    exact (mul_eq_zero.mp terminalNewton.symm).resolve_left (neg_ne_zero.mpr dNonzero)
  have negNormZero : Algebra.norm k (-u) = 0 := by
    calc
      Algebra.norm k (-u) = (Algebra.lmul k K u).charpoly.eval 0 := by
        simpa only [map_zero, zero_sub] using (evalMultiplicationCharpoly u (0 : k)).symm
      _ = 0 := by rwa [← coeff_zero_eq_eval_zero]
  exact neg_eq_zero.mp (Algebra.norm_eq_zero_iff.mp negNormZero)

end PowerTracesDetectZeroTeaching
