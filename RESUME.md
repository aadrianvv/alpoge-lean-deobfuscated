# Alpöge Lean deobfuscation handoff

This is a checkpoint on Adri's fork, not a proposed change to upstream. Base: upstream `efefbbd2a8412928ebe6e649964f1e05a4f5bcb9`. Do not merge this branch wholesale or add receipts for cached-only work.

## Start here

1. Refresh upstream main, open PR diffs and source claims. Compare archive IDs, renamed Edition source and original theorem type, not just paths.
2. Keep contributors' existing archive credit. Move one coherent packet to a fresh fork branch; leave internal handoff files and workflows out of upstream PRs.
3. For each teaching packet copy its files from `handoff/packets/Notes` to `Notes` on that clean branch, add the normal EXAMPLES entry, and run `lake env python3 scripts/check_examples.py Notes/<Topic> --record` on the repository's pinned Lean 4.34.1; then run `python3 scripts/check.py`. Keep exact type, binder, axiom and old-proof rejection gates. Use the genuine receipt, not a dry digest.
4. Only submit independently reviewed work after the exact proof/check bytes pass. Preserve upstream index and receipt rows if two chapters insert at the same place. #262 and #273 can be merged in that order; only EXAMPLES.md and data/example-checks.tsv collided in rehearsal, and the four rows can be preserved without modifying the proof files. The intervening P.M77686 lift is separate.

## Green work and release branches

- Resultant common roots and Sylvester homogeneity: upstream PR #290.
- Terminal Newton identity, three exact statements: `dot-record-power-traces-detect-zero` at `68bdef0b9d265df88eafee9b25bb5e0e4de1b8f7`, [pinned replay plus receipt](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49599784613/job/152739595064). Strip replay workflow and record clean source before filing.
- Closed Skolem numerical coefficient chain: `dot-replay-closed-skolem-numeric-chain` at `7dcb49bad80b704cc6c14ffc6d772c2e9f4bd4de`, [pinned numerical comparison](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49599376646/job/152738129957). Eight literal types, no supplied final premise, standard axioms only. This is a bounded projection, not a stock Edition receipt or a new proof of cutoff validity. Build a single coherent reader chapter from the authored files if resumed; do not ship archive slices.
- Full original Skolem positivity: `dot-skolem-positivity-unconditional-replay` at `41470fcc660278cb8e842f401b68c5c129c11c44`; the original ten-clause statement checks and retains documented old list-level and two arithmetic suppliers. Coordinate the broad source scope before filing; do not confuse this with the literal fixed-A Skolem-zero validity route or file a duplicate of #236.
- Other clean prepared fork commits:
  - [`87d3f734`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/87d3f734b5da26a943fdf5b169ae7ff4cf51fc4e): ResultantCommonRoots + SylvesterResultantHomogeneity
  - [`560e5c98`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/560e5c984fda88dd16226bd6ef76bfb970a9a8f7): FiniteEulerCorrection + FrobeniusPrimePowerSummability
  - [`16ed56ba`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/16ed56ba42b7c1484e4427bcf32f78191e7d33e4): ComplexGaussianFourier + GaussianFourierFirstMoment
  - [`2f755f43`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/2f755f43ef739a7f005969273559b56609280106): AnalyticOdeLocalUniqueness
  - [`75e28de2`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/75e28de23acbd0252370680a59618f4814769e86): BoundedIntegerAdditiveModels
  - [`383e5ba3`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/383e5ba3f02840211beaec506706373aec92e5cd): HolomorphicAreaMultiplicity
  - [`61581b29`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/61581b298c881e7713b976cb2088d9ff1772308b): ComplexAutomorphismOrbits
  - [`8c561de1`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/8c561de1a03154f99e60a673d9eb53d34c20176b): LaurentSeriesIntegralClosure
  - [`43f9a0eb`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/43f9a0eb402f3bbb70e7013bc55d8c0f080c5be5): CyclotomicFrobeniusCongruence
  - [`31e2ea7b`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/31e2ea7b5eb972df1be3b8e3440909ddaa34a7e2): AnalyticPicardSelection
  - [`d90c892b`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/commit/d90c892ba58963c689f7d8f9074e98e48dab4423): QuadraticHeightResidueCount
- Shifted q-series Frobenius: `dot-record-shifted-q-series-frobenius` at `39e37ae2b8bf086339c29124df8400f40ac23a6d`; check native job before preparing release.

## Cached-only complete proof packets

- P.M60229 CuspPowerSeries: power-series germ uniqueness, inverse q-parameter radius and factorial normalization. Six exported types; pinned replay pending.
- P.M30313 RegulatorSmallGenerators: polarization, Gram bound, one adjugate multiplier; retains the independent-lattice-vector estimate. Five exact theorem interfaces; pinned replay pending.
- P.M73714 optimal defect pullback: chain lengths and defect/optimality under restriction, not a counting theorem; native owner gate pending.
- P.M47473 short matrix words and integer Gram denominator: three exact statements checked, legacy imports; native owner and stock replay pending.
- P.M55677 RamifiedEulerCorrection: exact three identities, carries the Hecke-realization premise; #272 begins at the next passage. Native check pending.
- P.M81477/P.M98702 UnramifiedFrobeniusAverage: residue cancellation and a finite-fibre average; cached exact checks pass, native ownership and receipt remain unrun.
- P.M54838 prime-selection error budgets: two exact numerical inequalities, not an actual selector or a validity theorem. In `handoff/packets/P54838` use the replay driver against the authenticated upstream Edition root and authored artifacts only; inspect the environment variables at the top of the driver. Native proof replay pending.

## Incomplete

- P.M68606: authored octic proof plus three last elaboration errors and fixes in `handoff/wip/P68606`. Do not report squarefreeness or node equivalence as Lean-checked yet; exact comparator still needed.
- P.M00911: authored Schur complement proof and exact repair steps in `handoff/wip/P00911`; cached run failed in Fin.cons/Fin.cases elaboration, before checking later goals. No final comparator.
- P.M64554 (balanced element in an ideal), source scouting only: factor out a common size threshold (t), and use the normalized product inequality with the selected place. Verify the local norm/degree weights before replacing inequalities. No code committed for this.
- P.M74499 (prime cutoff), source scouting only: resume with exact theorem interfaces and audit the separately retained inputs before drafting either inequality. Avoid #158 sibling adapters. No code committed for this.

## Final PR batch

Opened upstream: [#290](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/290) resultant, [#291](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/291) local ODE uniqueness, [#292](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/292) Euler correction inputs, [#293](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/293) bounded additive models, and [#294](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/294) quadratic height counting. Do not duplicate these.

`dot-record-final-handoff-lean` batches exact pinned replays for the remaining clean release branches: Gaussian Fourier factors, holomorphic area, automorphism orbits, Laurent integral closure, cyclotomic congruence, analytic Picard selection, rational prime norms/Dirichlet weights, and prime-to-p roots of unity. Confirm each exact topic and receipt separately; do not use a successful source-only job as native proof verification.

The remaining eight prepared branches passed the [pinned batch replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49604706171) and were opened upstream:
- [#297](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/297): `dot-real-and-complex-gaussian-fourier-release`
- [#298](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/298): `dot-holomorphic-area-multiplicity-release`
- [#299](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/299): `dot-laurent-series-integral-closure-release`
- [#300](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/300): `dot-prime-to-p-unity-release`
- [#301](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/301): `dot-analytic-picard-selection-release`
- [#302](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/302): `dot-cyclotomic-frobenius-congruence-release`
- [#304](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/304): `dot-prime-norms-and-weights-release`
- [#305](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/305): `dot-complex-automorphism-orbits-release`

The cached-only and incomplete work above remains on this fork. No upstream changes were merged by us.
