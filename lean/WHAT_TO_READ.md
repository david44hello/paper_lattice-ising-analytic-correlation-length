# Proof Guide: Joint Real Analyticity of the Lattice Ising Inverse Correlation Length (Version 1)

Theorem numbers follow version 1 of *Any Nonzero Magnetic Field Makes the Lattice Ising Inverse Correlation Length Jointly Real Analytic Across All Temperatures* by Dave Goel (`doi:10.5281/zenodo.25631545`; concept `doi:10.5281/zenodo.25631544`; MathPreprints `TWLTR.KLZBN`).

## Note on Library Comments

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Conventions and Normalizations

- **Lattice and spin model:** The nearest-neighbor ferromagnetic Ising model on `ℤ^d` (`d ≥ 2`) uses Boolean spin configurations `σ : V → Bool` mapped to `{-1, +1}` via `isingSpin`, Hamiltonian `-∑_{i, j} (1/2) J_{i, j} σ_i σ_j - ∑_i h_i σ_i`, and truncated two-point covariance `G_box d n u x`, which equals `isingSpinCov 1 (u.1 • nnAdj (box d n)) (fun _ => u.2) {0} {x}` (absorbing inverse temperature `β = u.1` into `J` with constant field `h = u.2`, not `β h`) when `0, x ∈ box d n = [-n, n]^d`, and `0` otherwise.
- **Infinite-volume quantities:** `G_inf d u x` is defined as the limit along free-boundary boxes `box d n` (`limUnder atTop`), `tau d u x` is `limUnder atTop (fun n => -(1 / n) * Real.log (G_inf d u (floorVec n x)))`, and `polarBody d u` is `{ξ : RVec d | ∀ x, dotR ξ x ≤ tau d u x}`.
- **Parameter domains and unit sphere:** `nonzeroFieldDomain = {u : ℝ × ℝ | 0 < u.1 ∧ u.2 ≠ 0}`, `posFieldDomain = {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2}`, and `unitSphere d = {s : RVec d | ∑ i, (s i)^2 = 1}`.
- **Ambient analyticity in Theorem 1.1:** `theorem_1_1` proves `AnalyticAt ℝ (fun p : (ℝ × ℝ) × RVec d => tau d p.1 p.2) (u₀, s₀)` in the ambient space `(ℝ × ℝ) × ℝ^d` at every `u₀ ∈ nonzeroFieldDomain` and `s₀ ∈ unitSphere d`, which immediately restricts to joint real analyticity on `𝒰 × S^{d-1}`.

## Architecture and File Map

All proofs are written in Lean `v4.37.1` on top of Mathlib `v4.37.1` with explicit binders (`autoImplicit = false`), zero `sorry` across the entire `IsingAnalyticMass` library, and zero custom `axiom` declarations.

- `IsingAnalyticMass/Defs/Core.lean` — Definitions used in the numbered statements and the two input structures `ExternalIsingInputs d` and `ZeroFieldExternalInputs d`. The proofs introduce additional definitions, including the irreducible pieces, histories and transition factors in `FixedConeRenewalCore.lean`.
- `IsingAnalyticMass/External/` — Self-contained background theorems adapted under Apache-2.0 from Google DeepMind Formal Papers / `PaperLib` (`https://github.com/google-deepmind/formal-papers`), updated for Lean `v4.37.1` and `IsingAnalyticMass`:
  - `LatticeCorrelation.lean` — Ahlswede–Daykin four-functions theorem, Holley's criterion, and lattice FKG inequalities.
  - `IsingModel.lean` — Ferromagnetic Ising log-supermodularity, spin-flip symmetry, and cumulant/pressure derivatives.
  - `IsingCorrelation.lean` — Griffiths' first and second correlation inequalities on finite ferromagnetic Ising systems with inverse temperature `β ≥ 0` and all fields `hᵢ ≥ 0`.
  - `GriffithsHurstSherman.lean` — Griffiths–Hurst–Sherman (GHS) inequality (`∂_h ⟨σ_0; σ_x⟩ ≤ 0` for `h ≥ 0`).
  - `RandomCurrent.lean` — Random-current representation and the Griffiths–Hurst–Sherman / Aizenman switching lemma.
  - `AnalyticImplicit.lean` — Real-analytic implicit function theorem on finite-dimensional Euclidean spaces.
- `IsingAnalyticMass/Proofs/TwoConstants.lean` — Lemma 2.1 (`lee:two`), harmonic-measure two-constants theorem in `ℂ^k`.
- `IsingAnalyticMass/Proofs/LeeYang.lean` — Lemma 2.2 (`lee:zeros`), complex-coupling Lee–Yang zero-free theorem via Asano contraction.
- `IsingAnalyticMass/Proofs/ComplexPair.lean` — Proposition 2.3 (`lee:main`), complex-parameter analyticity and uniform exponential decay of `G_u(x)`.
- `IsingAnalyticMass/Proofs/SpinInterpolation.lean` — Lemma 3.1 (`oz:interp`), finite-volume spin-interpolation and cluster-exclusion near-factorization estimates.
- `IsingAnalyticMass/Proofs/ClusterComparison.lean` — Lemma 3.2 (`oz:comp`) and Lemma 3.3 (`oz:cont`), cluster-weight comparison, uniform volume tails, local Lipschitz continuity of `τ_u`, and Hausdorff convergence of `W_u`.
- `IsingAnalyticMass/Proofs/FixedConeRenewalCore.lean` — Steps 1–3 (Part 1) of Proposition 3.4 (`oz:renewal`): frozen cone `Y`, uniform mass-gap transfer (eq. (3.15)), irreducible cone alphabets and cluster-word bijection, exact `a_cluster` factorization, the history-dependent exclusion-factor quotient `phiTrans` in `Φ_u`, uniform exponential forgetting `(H2)` (eq. (3.18)), bounded history ratios (eq. (3.19)), and the Foster–Lyapunov leftward exploration bound (eq. (3.20)).
- `IsingAnalyticMass/Proofs/FixedConeRenewal.lean` — Steps 3 (Parts 2–3) and 4 of Proposition 3.4 (`oz:renewal`): cut-decomposition bijection, uniform renewal factorization and exponential tails (eqs. (3.13)–(3.14)), normalization `∑ p_u = 1`, directed mean, and `d + 1` affinely spanning irreducible diamonds for uniform positive-definite covariance.
- `IsingAnalyticMass/Proofs/AnalyticContinuation.lean` — Proposition 3.5 (`oz:main`), uniform real-parameter analytic continuation of `1 / Ĝ_u` establishing Properties `(R1)` and `(R2)`.
- `IsingAnalyticMass/Proofs/CrossLemma.lean` — Lemma 4.1 (`cr:cross`), elementary polydisc-chain cross lemma in several complex variables.
- `IsingAnalyticMass/Proofs/MainTheorem.lean` — Theorem 1.1 (`thm:main`), Corollary 4.2(i), and Corollary 4.2(ii) (`cr:mono`), combining Proposition 2.3, Proposition 3.5, Lemma 4.1, and the real-analytic implicit function theorem (plus GHS and high-temperature bounds for monotonicity).
- `IsingAnalyticMass/Paper/Statements.lean` — Assembles all 12 numbered statements of version 1 of the paper.
- `RegistryChallenge.lean` / `RegistrySolution.lean` / `comparator.json` — Comparator specification for the 2 compared headline theorems (`theorem_1_1` and `corollary_4_2_i`).
- `PrintAxioms.lean` — Direct `#check` and `#print axioms` probe covering all 12 numbered statements.

## Scope: Compared vs. Library-Only vs. Unformalized

1. **Compared in `RegistryChallenge.lean` / `comparator.json` (2 statements):** `IsingAnalyticMass.Paper.theorem_1_1` (Theorem 1.1) and `IsingAnalyticMass.Paper.corollary_4_2_i` (Corollary 4.2(i)). Both are proved for every `d ≥ 2` given `ext : ExternalIsingInputs d` (detailed below) and use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
2. **Additional proofs in `IsingAnalyticMass/Paper/Statements.lean` (10 statements, omitted from Comparator comparison):**
   - Unconditional (no external hypothesis structures): `lemma_2_1`, `lemma_2_2`, `lemma_4_1`.
   - Conditional on `ext : ExternalIsingInputs d`: `proposition_2_3`, `lemma_3_1`, `lemma_3_2`, `lemma_3_3`, `proposition_3_4`, `proposition_3_5`.
   - Conditional on `zf : ZeroFieldExternalInputs d`: `corollary_4_2_ii` (omitted from Comparator comparison because its main analyticity input is the cited external result of d'Alimonte–Gassmann 2026 Corollary 1.4).
3. **Assumptions passed as theorem parameters**
   - `ExternalIsingInputs d` packages eight assumptions for the nonzero-field ferromagnetic Ising model on `ℤ^d`. Three incorporate steps of this paper — the passage from graph to lattice distance, the change of rounding convention and the fixed-parameter renewal upper bound.
     1. `lml_tendsto_G`: assumes that the free-boundary finite-volume covariances `G_{Λ_n, u}(x)` on boxes `[-n, n]^d` converge as `n → ∞` for `β > 0, h ≠ 0` (following Lebowitz–Martin-Löf 1972, *Comm. Math. Phys.* 25, 276–282, Theorem 1, as used in Proposition 2.3 Step 2; Lean defines `G_inf` as this limit and does not state Gibbs-measure uniqueness).
     2. `ott_lem32_finite`: Ott (2020, Lemma 3.2) finite-graph exponential decay `G_graph V J (fun _ => h) i j ≤ (cosh h)^{-|i - j|₁}` for a finite `V ⊂ ℤ^d`, symmetric nonnegative couplings `J` vanishing off nearest-neighbor pairs (`IsNNCoupling V J`), and a constant field `h > 0` (absorbing the paper's one-line passage from graph distance `d_G` to `|i - j|₁`).
     3. `ott_thm12_tau_exists`, `ott_thm12_tau_norm`, `ott_thm12_upper`: Ott (2020, Theorem 1.2) existence of the directional limit `τ_u(x)` along `⌊n x⌋` (absorbing the paper's one-sentence equivalence of floor and nearest-point rounding), norm property, and upper bound `G_u(x) ≤ exp(-τ_u(x))`.
     4. `ott_lem31_supermult`: Ott (2020, Lemma 3.1) supermultiplicativity `G_u(x) G_u(y) ≤ G_u(x + y)`.
     5. `ott_thm13_diff`: Ott (2020, Theorem 1.3) differentiability of `τ_{u₀}` away from `0` at fixed `u₀ ∈ (0, ∞)²`.
     6. `ott_thm22_renewal_at_u0`: assumes the paper’s upper bound derived from Ott (2020, Theorem 2.2, Sections 6.2–6.3 and eq. (7)). For each `u₀ ∈ (0, ∞)²` and `ξ₀ ∈ ∂W_{u₀}`, one choice of cone, constants, measures and open neighborhood `V₀` of `ξ₀` must work for every natural `k` and every nonzero lattice point `x` dual to a point of `V₀ ∩ ∂W_{u₀}`. Then `u₀.2²` times the tilted weight `e^{ξ₀ · x} ∑_{𝒩_{Y₀} < k} w_{u₀}(C; x)` is at most `e^{-c₀ |x|}` plus the renewal sum over `M < k` for exponentially decaying nonnegative measures `ρ_{L,0}, ρ_{R,0}, p₀`. The input requires no probability normalization of `p₀`. It incorporates the restriction `|t - t₀| ≤ c/2` and the indicator for fewer than `k` decomposition points in Section 3.2, Step 1, using `𝒩_{Y₀} ≥ M + 1` on concatenations of `M` interior blocks.
   - `ZeroFieldExternalInputs d` (used only in `corollary_4_2_ii`, not compared) packages additional zero-field hypotheses (whose individual literature provenance is not separately cited beyond the paper's Corollary 4.2(ii) proof) for any positive real `beta_c > 0` (not identified in Lean with the critical temperature): convergence of free-boundary zero-field box covariances `zero_field_tendsto_G`, existence of `τ_{β, 0}`, nonnegativity/homogeneity/triangle inequality of `τ_{β, 0}` (without `τ = 0 ↔ x = 0`), plus `dAG_cor14_analytic` (d'Alimonte–Gassmann 2026, arXiv:2610.23843v1, Corollary 1.4 with `q = 2`, `β_Potts = 2β`).
   - Background results **proved in the library** (not assumed in `ExternalIsingInputs` or `ZeroFieldExternalInputs`): FKG, Griffiths II, GHS, random-current switching, and the real-analytic implicit function theorem (`IsingAnalyticMass/External/*`).
4. **Modelling notes and unformalized items:**
   - `G_inf` is defined as the limit of free-boundary box covariances on `[-n, n]^d` rather than through an infinite-volume Gibbs measure object.
   - Four parts of three library statements outside the comparison have weaker conclusions. In `lemma_2_1` the dimension `k` is fixed before `δ`, which in print depends on `ε` alone. The exported `lemma_3_1(i)` gives the exponential bound. Lean proves and uses the intermediate sum bound of eq. (3.2) internally in `SpinInterpolation.lean`. Parts (ii)–(iii) apply to induced nearest-neighbor subgraphs on finite `V ⊂ ℤ^d`, which cover the applications here. The convergence of `q_{Λ_n, u}(S)` in `lemma_3_2(i)` is pointwise in `u ∈ Q`. The uniform statement remains outside Lean.
   - Remark 3.6 (zero-field discussion below `β_c`) and Section 1.4 ("What remains open") are expository remarks and not formalized as separate theorems.

## Verification Checks

- **Lean 4 kernel + source/axiom audit:** `./scripts/check.sh` verifies frozen statement hashes, scans all Lean files for banned constructs (allowing only the 2 open goals in `RegistryChallenge.lean`), builds `IsingAnalyticMass` and `RegistrySolution`, and confirms via `#print axioms` that every mapped declaration in `CLAIM_MAP.tsv` depends only on `[propext, Classical.choice, Quot.sound]`.
- **Comparator (standard and `--paranoid`):** `lake comparator --config comparator.json` (and with `--paranoid`) verifies that `RegistrySolution` proves the exact 2 statements declared in `RegistryChallenge` under the permitted axioms, using Lean's kernel, `leanchecker-paranoid`, `con-leche`, `con-ron`, and `nanoda`.
- **Independent checker (`nanoda`):** Both bundled `nanoda` and standalone `nanoda` (0.4.32) independently replay and verify the exported proof environment.
