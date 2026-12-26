<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Theorem 1.1, Lemma 2.2, Proposition 2.3, Lemma 3.3, Propositions 3.4–3.5, Lemma 4.1, and Corollary 4.2(i) are proved in `IsingAnalyticMass`; Lemmas 2.1, 3.1, and 3.2 are proved in the slightly weaker forms listed under Modelling notes; and Corollary 4.2(ii) is proved on `(0, zf.beta_c)`, where `zf.beta_c` is any positive number that satisfies the zero-field hypotheses. In total, 12 numbered statements are proved: 3 statements without external hypothesis structures and 9 statements given Ising-model literature inputs (Lebowitz–Martin-Löf 1972, Ott 2020, and d'Alimonte–Gassmann 2026, plus an upper bound derived from Ott's Theorem 2.2 and further zero-field hypotheses, passed as theorem parameters; not formalized in Lean, and zero custom Lean axioms). Two headline statements (`theorem_1_1` and `corollary_4_2_i`) are compared with Comparator in `RegistryChallenge.lean`; Lemmas 2.1–2.2, Proposition 2.3, Lemmas 3.1–3.3, Propositions 3.4–3.5, Lemma 4.1, and Corollary 4.2(ii) are proved in `IsingAnalyticMass` and omitted from the `RegistryChallenge.lean` comparison. Each theorem uses only the inputs in its statement.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard axioms | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | the two compared theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_lattice-ising-analytic-correlation-length/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Any Nonzero Magnetic Field Makes the Lattice Ising Inverse Correlation Length Jointly Real Analytic Across All Temperatures

Theorem numbers as in version 1 of the paper.

3 of 12 statements (`lemma_2_1`, `lemma_2_2`, `lemma_4_1`) in `IsingAnalyticMass/Paper/Statements.lean` are proved without external hypothesis structures, 8 of 12 (`theorem_1_1`, `proposition_2_3`, `lemma_3_1`, `lemma_3_2`, `lemma_3_3`, `proposition_3_4`, `proposition_3_5`, `corollary_4_2_i`) are proved given the nonzero-field Ising literature inputs in `ExternalIsingInputs d` (Lebowitz–Martin-Löf 1972, Ott 2020, and one upper bound derived from Ott's Theorem 2.2, passed as an explicit theorem parameter; not formalized in Lean, and not custom Lean axioms), and 1 of 12 (`corollary_4_2_ii`) is proved given the zero-field hypotheses in `ZeroFieldExternalInputs d` (d'Alimonte–Gassmann 2026 Corollary 1.4, and further hypotheses without a separate citation, for any positive `beta_c` that satisfies them, passed as an explicit theorem parameter; not formalized in Lean, and not custom Lean axioms). Two headline statements (`theorem_1_1` and `corollary_4_2_i`) are compared by Comparator in `RegistryChallenge.lean` / `comparator.json`; the remaining 10 statements (supporting lemmas, intermediate propositions, and the zero-field Corollary 4.2(ii)) are proved in `IsingAnalyticMass` and omitted from the `RegistryChallenge.lean` comparison. Each theorem uses only the inputs in its statement.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_lattice-ising-analytic-correlation-length).

## What is proved

12 numbered statements of version 1 (Theorem 1.1, Lemmas 2.1–2.2, Proposition 2.3, Lemmas 3.1–3.3, Propositions 3.4–3.5, Lemma 4.1, and Corollary 4.2(i)–(ii)) are proved in `IsingAnalyticMass/Paper/Statements.lean` (exported through `RegistrySolution.lean`), with zero `sorry` in `IsingAnalyticMass` and zero custom `axiom` declarations (with the four weaker non-compared parts noted below: Lemma 2.1 with dimension `k` fixed before `δ`, Lemma 3.1(i) without the intermediate bound of eq. (3.2), Lemma 3.1(ii)–(iii) for induced subgraphs only, and Lemma 3.2(i) with a pointwise rather than uniform limit on `Q`). Background correlation inequalities and analysis tools cited in the paper—FKG, Griffiths' second inequality, the Griffiths–Hurst–Sherman (GHS) inequality, the random-current switching lemma, and the real-analytic implicit function theorem—are proved in `IsingAnalyticMass/External/` (adapted under Apache-2.0 from Google DeepMind `PaperLib`) rather than assumed.

### Compared with Comparator (2 statements in `RegistryChallenge.lean` / `comparator.json`)

1. **`IsingAnalyticMass.Paper.theorem_1_1`** — Theorem 1.1 (Joint real analyticity in a magnetic field): for every `d ≥ 2` and `ext : ExternalIsingInputs d`, for every `u₀ ∈ nonzeroFieldDomain` (`β > 0, h ≠ 0`) and `s₀ ∈ unitSphere d`, the map `(β, h, s) ↦ τ_{β, h}(s)` is jointly real analytic (`AnalyticAt ℝ` in `(ℝ × ℝ) × ℝ^d`) at `(u₀, s₀)`.
2. **`IsingAnalyticMass.Paper.corollary_4_2_i`** — Corollary 4.2(i) (Strict monotonicity in the magnetic field `h`): for every `d ≥ 2`, `ext : ExternalIsingInputs d`, `β > 0`, and `s ∈ unitSphere d`, the function `h ↦ τ_{β, h}(s)` is strictly increasing on `(0, ∞)` and strictly decreasing on `(-∞, 0)`.

### Also proved in `IsingAnalyticMass` (not compared in `RegistryChallenge.lean`)

- **Without external hypothesis structures (`IsingAnalyticMass/Paper/Statements.lean`):** `lemma_2_1` (Lemma 2.1, two-constants theorem in `ℂ^k`), `lemma_2_2` (Lemma 2.2, complex-coupling Lee–Yang zero-free theorem, eq. (2.1)), and `lemma_4_1` (Lemma 4.1, elementary polydisc-chain cross lemma in several complex variables).
- **Given `ext : ExternalIsingInputs d` (`IsingAnalyticMass/Paper/Statements.lean`):** `proposition_2_3` (Proposition 2.3, complex-parameter analyticity and uniform exponential decay of `G_u(x)`, eq. (2.2)), `lemma_3_1` (Lemma 3.1, spin-interpolation estimates, eqs. (3.2)–(3.5), omitting the middle sum in (3.2) and stating parts (ii)–(iii) for induced nearest-neighbor subgraphs on `V ⊂ ℤ^d`), `lemma_3_2` (Lemma 3.2, cluster-weight comparison and uniform volume tail, eqs. (3.7)–(3.8), with pointwise-in-`u` convergence of `q_{Λ_n, u}(S)`), `lemma_3_3` (Lemma 3.3, local Lipschitz continuity of `τ_u` and Hausdorff convergence of `W_u`), `proposition_3_4` (Proposition 3.4, uniform fixed-cone renewal representation, eqs. (3.13)–(3.14)), and `proposition_3_5` (Proposition 3.5, uniform real-parameter analytic continuation of `1 / Ĝ_u` with Properties `(R1)` and `(R2)`).
- **Given `zf : ZeroFieldExternalInputs d` (`IsingAnalyticMass/Paper/Statements.lean`):** `corollary_4_2_ii` (Corollary 4.2(ii), strict monotonicity of `β ↦ τ_{β, 0}(s)` on `(0, zf.beta_c)`, where `zf.beta_c > 0` is any positive number for which the listed zero-field inputs hold; Lean does not identify `zf.beta_c` with the critical temperature; omitted from Comparator comparison because its analyticity input is the cited external result of d'Alimonte–Gassmann 2026).

## What is assumed (explicit theorem parameters; zero custom axioms)

All cited external results are passed explicitly as structure parameters (`ext : ExternalIsingInputs d` or `zf : ZeroFieldExternalInputs d`, defined in `IsingAnalyticMass/Defs/Core.lean`), not as custom Lean axioms:

- **`ExternalIsingInputs d`** (used by `theorem_1_1`, `corollary_4_2_i`, `proposition_2_3`, `lemma_3_1`–`lemma_3_3`, and `proposition_3_4`–`proposition_3_5`):
  - `lml_tendsto_G`: assumes that the free-boundary finite-volume covariances `G_{Λ_n, u}(x)` on boxes `[-n, n]^d` converge as `n → ∞` for `β > 0, h ≠ 0` (following from Lebowitz–Martin-Löf 1972, *Comm. Math. Phys.* 25, 276–282, Theorem 1, as invoked in Proposition 2.3 Step 2; Lean defines `G_inf` as this limit and does not state Gibbs-measure uniqueness).
  - `ott_lem32_finite`: Ott (2020, Comm. Math. Phys. 374, arXiv:1810.06869v2, Lemma 3.2) finite-graph exponential decay `⟨σ_i; σ_j⟩_{V, J, h} ≤ (cosh h)^{-|i - j|₁}` for a finite `V ⊂ ℤ^d`, symmetric nonnegative couplings `J` that vanish off nearest-neighbor pairs (`IsNNCoupling V J`), and a constant field `h > 0` (absorbing the paper's one-line passage from graph distance `d_G` to `|i - j|₁`).
  - `ott_thm12_tau_exists`, `ott_thm12_tau_norm`, `ott_thm12_upper`, `ott_lem31_supermult`: Ott (2020, Theorem 1.2 and Lemma 3.1) for `β > 0` and `h ≠ 0`: existence of the directional limit `τ_u(x)` along `⌊n x⌋` (absorbing the paper's one-sentence equivalence of floor and nearest-point lattice rounding), norm property of `τ_u`, supermultiplicativity `G_u(x) G_u(y) ≤ G_u(x + y)`, and upper bound `G_u(x) ≤ exp(-τ_u(x))`.
  - `ott_thm13_diff`: Ott (2020, Theorem 1.3) differentiability of `τ_{u₀}` on `ℝ^d \ {0}` at fixed `u₀ ∈ (0, ∞)²`.
  - `ott_thm22_renewal_at_u0`: states an upper bound derived in the paper from Ott (2020, Theorem 2.2, Sections 6.2–6.3, and eq. (7)) at a single parameter `u₀ ∈ (0, ∞)²` and boundary point `ξ₀ ∈ ∂W_{u₀}`: for `x ≠ 0` dual to a point of `V₀`, `u₀.2²` times the tilted weight `e^{ξ₀ · x} ∑_{𝒩_{Y₀} < k} w_{u₀}(C; x)` of clusters with fewer than `k` `Y₀`-decomposition points is at most `e^{-c₀ |x|}` plus the renewal sum over `M < k` for exponentially decaying nonnegative measures `ρ_{L,0}, ρ_{R,0}, p₀` (without asserting that `p₀` is a probability measure; this pre-packages the short Section 3.2 Step 1 restriction `|t - t₀| ≤ c/2` and indicator `f(C) = 1{𝒩_{Y₀}(C; 0, x) < k}` with `𝒩_{Y₀} ≥ M + 1` on concatenations of `M` interior blocks).
- **`ZeroFieldExternalInputs d`** (used only by `corollary_4_2_ii`, omitted from Comparator comparison):
  - `beta_c`, `beta_c_pos`, `zero_field_tendsto_G`, `zero_field_tau_exists`, `zero_field_tau_norm`: additional zero-field hypotheses (whose individual literature provenance is not separately cited beyond the paper's Corollary 4.2(ii) proof) for any positive real number `beta_c > 0` on which the free-boundary zero-field box covariances converge on `(0, beta_c)`, the limit `τ_{β, 0}(x)` exists, and `τ_{β, 0}` satisfies nonnegativity, absolute homogeneity `τ(c x) = |c| τ(x)` for every real `c`, and the triangle inequality (Lean does not identify `beta_c` with the critical temperature and does not assume `τ_{β, 0}(x) = 0 ↔ x = 0`).
  - `dAG_cor14_analytic`: d'Alimonte–Gassmann (2026, arXiv:2610.23843v1, Corollary 1.4 with `q = 2, β_Potts = 2β`) real analyticity of `β ↦ τ_{β, 0}(s)` on `(0, beta_c)`.

## Modelling notes and what is not formalized

- `theorem_1_1` states real analyticity of `(u, x) ↦ τ_u(x)` in the ambient space `(ℝ × ℝ) × ℝ^d` at every `(u₀, s₀) ∈ 𝒰 × S^{d-1}`, which restricts to joint real analyticity on `𝒰 × S^{d-1}`.
- `G_inf` is defined as the limit of free-boundary box covariances on `[-n, n]^d` rather than through an infinite-volume Gibbs measure object.
- Four parts of three non-compared library statements have slightly weaker forms than printed: `lemma_2_1` quantifies the dimension `k` before choosing `δ` (whereas the printed statement chooses `δ` from `ε` alone); `lemma_3_1(i)` proves the exponential bound directly without stating the intermediate `∑∑ ⟨σ_i; σ_j⟩` bound of eq. (3.2); `lemma_3_1(ii)–(iii)` are stated for induced nearest-neighbor subgraphs on `V ⊂ ℤ^d` rather than arbitrary finite edge subgraphs `G = (V_G, E_G)` (covering every application in the paper); and `lemma_3_2(i)` states pointwise convergence of `q_{Λ_n, u}(S)` for each `u ∈ Q` rather than uniform convergence on `Q`.
- Remark 3.6 (discussion of zero field below `β_c`) and Section 1.4 ("What remains open") are expository remarks and are not formalized as separate Lean statements.

## Guide and claim map

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the file map, proof guide, and full discussion of inputs and verification checks, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the theorem-by-theorem mapping.

## How to verify

Install Lean via `elan` (the toolchain is pinned in `lean-toolchain` to `leanprover/lean4:v4.37.1`), then run from this directory:

```bash
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To verify that `RegistrySolution` proves the exact two statements in `RegistryChallenge` (running Lean's kernel and `nanoda`):

```bash
lake comparator --config comparator.json
```

Expected final line:

```text
Your solution is okay!
```

To inspect axioms directly for all 12 numbered statements in `IsingAnalyticMass`:

```bash
lake env lean PrintAxioms.lean
```

## Rights

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE` and `../NOTICE` (which documents the six background files in `IsingAnalyticMass/External/` adapted under Apache-2.0 from Google DeepMind `PaperLib`).
