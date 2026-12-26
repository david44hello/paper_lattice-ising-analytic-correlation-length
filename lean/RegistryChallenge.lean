-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

/-!
# Compared Statements for Joint Real Analyticity of the Lattice Ising Inverse Correlation Length

The definitions come first, matching `IsingAnalyticMass/Defs/Core.lean` verbatim.
The compared main theorems (`theorem_1_1` and `corollary_4_2_i`, theorem numbers as in version 1
of the paper) follow with open proof placeholders for independent verification by `lake comparator`.
The library `IsingAnalyticMass` proves versions of all twelve numbered statements (counting
Corollary 4.2 separately by part), including these two compared theorems under the same names,
with the non-compared library scope differences documented in `WHAT_TO_READ.md` and
`formalization.yaml`.
-/

namespace ProbabilityTheory

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

/-- For nonnegative weights `μ` of strictly positive total mass, this is the normalized
finite-volume Gibbs probability measure
$\mathbb{P}_\mu = \sum_{x \in L} \frac{\mu(x)}{\sum_{z \in L} \mu(z)} \delta_x$ on a finite
measurable space $L$. -/
noncomputable def latticeGibbsMeasure {L : Type*} [Fintype L] [MeasurableSpace L] (μ : L → ℝ) :
    Measure L := ∑ x : L, ENNReal.ofReal (μ x / ∑ z, μ z) • Measure.dirac x

/-- Ising spin encoding $s : \mathrm{Bool} \to \{-1, +1\} \subseteq \mathbb{R}$ sending `true` to
$+1$ and `false` to $-1$. -/
def isingSpin (b : Bool) : ℝ := if b then 1 else -1

/-- Multi-spin observable $\sigma_A(\omega) = \prod_{i \in A} s(\omega_i)$ over $A \subseteq V$. -/
def isingSpinProd {V : Type*} (A : Finset V) (ω : V → Bool) : ℝ := ∏ i ∈ A, isingSpin (ω i)

/-- Finite-volume Ising Hamiltonian
$H_{J, h}(\omega) = -\frac{1}{2}\sum_{i, j \in V} J_{i, j} s(\omega_i) s(\omega_j) -
\sum_{i \in V} h_i s(\omega_i)$. -/
noncomputable def isingHamiltonian {V : Type*} [Fintype V] (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) -
    ∑ i : V, h i * isingSpin (ω i)

/-- Unnormalized Ising Boltzmann weight $w_{\beta, J, h}(\omega) = \exp(-\beta H_{J, h}(\omega))$. -/
noncomputable def isingBoltzmannWeight {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) (ω : V → Bool) : ℝ := Real.exp (-β * isingHamiltonian J h ω)

/-- Finite-volume Ising partition function
$Z_V(\beta, J, h) = \sum_{\omega \in \{0, 1\}^V} \exp(-\beta H_{J, h}(\omega))$. -/
noncomputable def isingPartition {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : ℝ :=
  @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)))
    (isingBoltzmannWeight β J h)

/-- Finite-volume Ising Boltzmann–Gibbs probability measure $\mu_{\beta, J, h}$ on `V → Bool`,
defined via `latticeGibbsMeasure` of `isingBoltzmannWeight`. -/
noncomputable def isingGibbsMeasure {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ)
    (h : V → ℝ) : Measure (V → Bool) :=
  @latticeGibbsMeasure (V → Bool) (Fintype.ofFinite (V → Bool)) _ (isingBoltzmannWeight β J h)

/-- Expectation $\langle f \rangle_{\beta, J, h} = \int f\,d\mu_{\beta, J, h}$ of an observable
$f : (V \to \mathrm{Bool}) \to \mathbb{R}$ under the Ising Gibbs measure. -/
noncomputable def isingExpect {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (f : (V → Bool) → ℝ) : ℝ := ∫ ω, f ω ∂isingGibbsMeasure β J h

/-- Multi-spin covariance $\langle \sigma_A; \sigma_B \rangle_{\beta, J, h}$. -/
noncomputable def isingSpinCov {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (A B : Finset V) : ℝ :=
  isingExpect β J h (fun ω ↦ isingSpinProd A ω * isingSpinProd B ω) -
    isingExpect β J h (isingSpinProd A) * isingExpect β J h (isingSpinProd B)

end ProbabilityTheory

namespace IsingAnalyticMass

open Filter Topology ProbabilityTheory
open scoped BigOperators

/-- The `d`-dimensional integer lattice `ℤ^d`. -/
abbrev ZLat (d : ℕ) : Type := Fin d → ℤ

/-- Real `d`-dimensional coordinate space `ℝ^d`. -/
abbrev RVec (d : ℕ) : Type := Fin d → ℝ

/-- Embedding `ℤ^d → ℝ^d`. -/
def zToR {d : ℕ} (x : ZLat d) : RVec d := fun i => (x i : ℝ)

/-- Lattice `ℓ¹` norm `|x|₁` on `ℤ^d` as a natural number. -/
def l1NormZ {d : ℕ} (x : ZLat d) : ℕ := ∑ i : Fin d, (x i).natAbs

/-- Euclidean norm `|x| = √(∑ x_i²)` on `ℝ^d`. -/
noncomputable def l2NormR {d : ℕ} (x : RVec d) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ 2)

/-- Real dot product `x · y` on `ℝ^d`. -/
def dotR {d : ℕ} (x y : RVec d) : ℝ := ∑ i : Fin d, x i * y i

/-- Coordinatewise floor `⌊n x⌋ ∈ ℤ^d`. -/
noncomputable def floorVec {d : ℕ} (n : ℕ) (x : RVec d) : ZLat d :=
  fun i => ⌊(n : ℝ) * x i⌋

/-- Unit sphere `S^{d-1} = {s ∈ ℝ^d : ∑ s_i² = 1}`. -/
def unitSphere (d : ℕ) : Set (RVec d) :=
  {s : RVec d | ∑ i : Fin d, (s i) ^ 2 = 1}

/-- Nonzero-field parameter domain `𝒰 = {(β, h) ∈ (0, ∞) × ℝ : h ≠ 0}`. -/
def nonzeroFieldDomain : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | 0 < u.1 ∧ u.2 ≠ 0}

/-- Positive-field parameter domain `𝒰₊ = (0, ∞) × (0, ∞)`. -/
def posFieldDomain : Set (ℝ × ℝ) :=
  {u : ℝ × ℝ | 0 < u.1 ∧ 0 < u.2}

/-- Nearest-neighbor relation `|x - y|₁ = 1` on `ℤ^d`. -/
def isNearestNeighbor {d : ℕ} (x y : ZLat d) : Prop :=
  l1NormZ (x - y) = 1

instance instDecidableIsNearestNeighbor {d : ℕ} (x y : ZLat d) :
    Decidable (isNearestNeighbor x y) :=
  inferInstanceAs (Decidable (l1NormZ (x - y) = 1))

/-- The finite box `Λ_n = [-n, n]^d ⊂ ℤ^d`. -/
def box (d n : ℕ) : Finset (ZLat d) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ))

/-- Nearest-neighbor adjacency matrix on a finite vertex set `V ⊂ ℤ^d`. -/
def nnAdj {d : ℕ} (V : Finset (ZLat d)) : Matrix V V ℝ :=
  fun x y => if isNearestNeighbor x.1 y.1 then 1 else 0

/-- Symmetric nearest-neighbor nonnegative coupling matrix on `V ⊂ ℤ^d`. -/
def IsNNCoupling {d : ℕ} (V : Finset (ZLat d)) (J : Matrix V V ℝ) : Prop :=
  (∀ x y : V, J x y = J y x) ∧
  (∀ x y : V, 0 ≤ J x y) ∧
  (∀ x y : V, ¬ isNearestNeighbor x.1 y.1 → J x y = 0)

/-- Finite-volume truncated two-point function `⟨σ_i; σ_j⟩_{V, J, h}` on a finite graph `V`. -/
noncomputable def G_graph {d : ℕ} (V : Finset (ZLat d)) (J : Matrix V V ℝ) (h : V → ℝ)
    (i j : V) : ℝ :=
  isingSpinCov 1 J h {i} {j}

/-- Finite-volume truncated two-point function `⟨σ_0; σ_x⟩_{Λ_n, u}` on the box `Λ_n = [-n, n]^d`
(uses `isingSpinCov 1` with `J = u.1 • nnAdj` and constant field `u.2` when `0, x ∈ Λ_n`;
returns `0` otherwise). -/
noncomputable def G_box (d n : ℕ) (u : ℝ × ℝ) (x : ZLat d) : ℝ :=
  if hx : (0 : ZLat d) ∈ box d n ∧ x ∈ box d n then
    isingSpinCov 1 (u.1 • nnAdj (box d n)) (fun _ => u.2)
      {⟨0, hx.1⟩} {⟨x, hx.2⟩}
  else 0

/-- Infinite-volume truncated two-point function `G_u(x) = lim_{n → ∞} ⟨σ_0; σ_x⟩_{Λ_n, u}`
(represents the indicated limit when convergence holds). -/
noncomputable def G_inf (d : ℕ) (u : ℝ × ℝ) (x : ZLat d) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ => G_box d n u x)

/-- Directional inverse correlation length (mass)
`τ_u(x) = lim_{n → ∞} -(1/n) log G_u(⌊n x⌋)` (represents the indicated limit when convergence
holds and correlations are positive). -/
noncomputable def tau (d : ℕ) (u : ℝ × ℝ) (x : RVec d) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ =>
    -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)))

/-- Polar body `W_u = {ξ ∈ ℝ^d : ∀ x ∈ ℝ^d, ξ · x ≤ τ_u(x)}`. -/
def polarBody (d : ℕ) (u : ℝ × ℝ) : Set (RVec d) :=
  {ξ : RVec d | ∀ x : RVec d, dotR ξ x ≤ tau d u x}

/-- Normalized spin partition function `Z̃_V(J, h) = 2^{-|V|} Z_V(1, J, h)`. -/
noncomputable def Z_tilde {d : ℕ} (V : Finset (ZLat d)) (J : Matrix V V ℝ) (h : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ V.card * isingPartition 1 J (fun _ => h)

/-- Finite-volume cluster exclusion factor `q_{V, u}(S) = (Z̃_{V \ S}(β, h) / Z̃_V(β, h))²`. -/
noncomputable def q_graph {d : ℕ} (V : Finset (ZLat d)) (u : ℝ × ℝ) (S : Finset (ZLat d)) : ℝ :=
  (Z_tilde (V \ S) (u.1 • nnAdj (V \ S)) u.2 / Z_tilde V (u.1 • nnAdj V) u.2) ^ 2

/-- Infinite-volume cluster exclusion factor `q_u(S) = lim_{n → ∞} q_{Λ_n, u}(S)` (represents
the indicated limit when convergence holds). -/
noncomputable def q_inf (d : ℕ) (u : ℝ × ℝ) (S : Finset (ZLat d)) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ => q_graph (box d n) u S)

/-- A finite connected spatial subgraph `C = (S, E_C)` of `ℤ^d`. -/
structure SpatialCluster (d : ℕ) where
  verts : Finset (ZLat d)
  edges : Finset (Sym2 (ZLat d))
  verts_nonempty : verts.Nonempty
  edges_valid : ∀ e ∈ edges,
    ∃ x y : ZLat d, e = s(x, y) ∧ x ∈ verts ∧ y ∈ verts ∧ isNearestNeighbor x y
  connected : ∀ x ∈ verts, ∀ y ∈ verts,
    Relation.ReflTransGen (fun a b => s(a, b) ∈ edges) x y

/-- Single-edge parity-state weight: `0 ↦ 1`, `1 ↦ sinh β`, `2 ↦ cosh β - 1`. -/
noncomputable def edgeParityWeight (β : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Real.sinh β
  | ⟨2, _⟩ => Real.cosh β - 1

/-- Parity of a current assignment `n : C.edges → Fin 3` at `v ∈ ℤ^d`. -/
def hasOddDegree {d : ℕ} (C : SpatialCluster d) (n : C.edges → Fin 3) (v : ZLat d) : Prop :=
  Odd (Finset.univ.filter (fun e : C.edges => v ∈ e.1 ∧ n e = 1)).card

/-- Source set `∂n` of a parity-state current on `C.edges`. -/
noncomputable def paritySources {d : ℕ} (C : SpatialCluster d) (n : C.edges → Fin 3) :
    Finset (ZLat d) :=
  open Classical in C.verts.filter (fun v => hasOddDegree C n v)

/-- Spatial double-current weight `a_u(C; x)` expressed via parity states `n̄, m̄ ∈ {0, 1, 2}`. -/
noncomputable def a_cluster (d : ℕ) (β : ℝ) (C : SpatialCluster d) (x : ZLat d) : ℝ :=
  open Classical in
  if (0 : ZLat d) ∈ C.verts ∧ x ∈ C.verts then
    ∑ n : C.edges → Fin 3, ∑ m : C.edges → Fin 3,
      if paritySources C n = ∅ ∧
         paritySources C m = (if x = 0 then ∅ else {0, x}) ∧
         (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0) then
        ∏ e : C.edges, edgeParityWeight β (n e) * edgeParityWeight β (m e)
      else 0
  else 0

/-- Complete infinite-volume cluster weight `w_u(C; x) = a_u(C; x) q_u(V(C))`. -/
noncomputable def w_cluster (d : ℕ) (u : ℝ × ℝ) (C : SpatialCluster d) (x : ZLat d) : ℝ :=
  a_cluster d u.1 C x * q_inf d u C.verts

/-- Cone `Y = {y ∈ ℝ^d : ξ₀ · y > κ τ_{u₀}(y)}` (an open convex cone when `τ_{u₀}` is a norm
and `κ ≥ 0`). -/
def coneY (d : ℕ) (u₀ : ℝ × ℝ) (ξ₀ : RVec d) (κ : ℝ) : Set (RVec d) :=
  {y : RVec d | dotR ξ₀ y > κ * tau d u₀ y}

/-- Continuous geometric realization `C̃ ⊂ ℝ^d` of a spatial cluster `C`. -/
def clusterSegmentPts {d : ℕ} (C : SpatialCluster d) : Set (RVec d) :=
  {p : RVec d |
    (∃ v ∈ C.verts, p = zToR v) ∨
    (∃ x y : ZLat d, s(x, y) ∈ C.edges ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = fun i => (1 - t) * (x i : ℝ) + t * (y i : ℝ))}

/-- `v ∈ V(C)` is a `Y`-cone-point of `C` if `C̃ \ {v} ⊂ (v - Y) ∪ (v + Y)`. -/
def IsYConePoint {d : ℕ} (Y : Set (RVec d)) (C : SpatialCluster d) (v : ZLat d) : Prop :=
  v ∈ C.verts ∧
  ∀ p ∈ clusterSegmentPts C, p ≠ zToR v → (p - zToR v) ∈ Y ∨ (zToR v - p) ∈ Y

/-- `v ∈ V(C)` is a `Y`-decomposition point of `(C; 0, x)`. -/
def IsYDecompPoint {d : ℕ} (Y : Set (RVec d)) (C : SpatialCluster d) (x v : ZLat d) : Prop :=
  IsYConePoint Y C v ∧
  (v = 0 ∨ zToR v ∈ Y) ∧
  (v = x ∨ (zToR x - zToR v) ∈ Y)

/-- Number `𝒩_Y(C; 0, x)` of `Y`-decomposition points of `(C; 0, x)`. -/
noncomputable def decompCount {d : ℕ} (Y : Set (RVec d)) (C : SpatialCluster d) (x : ZLat d) : ℕ :=
  open Classical in (C.verts.filter (fun v => IsYDecompPoint Y C x v)).card

/-- Discrete convolution `(μ * ν)(x) = ∑'_y μ(y) ν(x - y)` on `ℤ^d` (represents the indicated
sum when convergence holds). -/
noncomputable def convZ {d : ℕ} (μ ν : ZLat d → ℝ) (x : ZLat d) : ℝ :=
  ∑' y : ZLat d, μ y * ν (x - y)

/-- Iterated convolution `p^{*M}` on `ℤ^d`. -/
noncomputable def iterConvZ {d : ℕ} (p : ZLat d → ℝ) : ℕ → ZLat d → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | M + 1 => convZ (iterConvZ p M) p

/-- Published external inputs for the nonzero-field ferromagnetic Ising model on `ℤ^d` (`d ≥ 2`):
- `lml_tendsto_G`: convergence of free-boundary box covariances for `β > 0, h ≠ 0` (following
  Lebowitz–Martin-Löf 1972, *Comm. Math. Phys.* 25, 276–282, Theorem 1).
- Ott (2020, CMP 374, arXiv:1810.06869v2): Theorem 1.2 & Lemmas 3.1–3.2 (norm `τ_u`,
  supermultiplicativity, `cosh(h)^{-|x|₁}` decay), Theorem 1.3 (differentiability of `τ_{u₀}`),
  and `ott_thm22_renewal_at_u0` (a fixed-parameter renewal upper bound derived from Theorem 2.2
  & Sections 6.2–6.3 at a single `u₀` and `ξ₀`, without asserting `p₀` is a probability measure).
FKG, GHS, Griffiths II, random-current switching, and real-analytic IFT are proved in the library
and are not assumed here. -/
structure ExternalIsingInputs (d : ℕ) : Prop where
  lml_tendsto_G :
    ∀ (u : ℝ × ℝ), u ∈ nonzeroFieldDomain → ∀ x : ZLat d,
      ∃ L : ℝ, Tendsto (fun n : ℕ => G_box d n u x) atTop (nhds L)
  ott_lem32_finite :
    ∀ (V : Finset (ZLat d)) (J : Matrix V V ℝ), IsNNCoupling V J →
      ∀ (h : ℝ), 0 < h → ∀ i j : V,
        G_graph V J (fun _ => h) i j ≤ ((Real.cosh h) ^ (l1NormZ (i.1 - j.1)))⁻¹
  ott_thm12_tau_exists :
    ∀ (u : ℝ × ℝ), u ∈ nonzeroFieldDomain → ∀ x : RVec d,
      ∃ L : ℝ, Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)))
        atTop (nhds L)
  ott_thm12_tau_norm :
    ∀ (u : ℝ × ℝ), u ∈ nonzeroFieldDomain →
      (∀ x : RVec d, 0 ≤ tau d u x) ∧
      (∀ x : RVec d, tau d u x = 0 ↔ x = 0) ∧
      (∀ (c : ℝ) (x : RVec d), tau d u (c • x) = |c| * tau d u x) ∧
      (∀ x y : RVec d, tau d u (x + y) ≤ tau d u x + tau d u y)
  ott_lem31_supermult :
    ∀ (u : ℝ × ℝ), u ∈ nonzeroFieldDomain → ∀ x y : ZLat d,
      G_inf d u x * G_inf d u y ≤ G_inf d u (x + y)
  ott_thm12_upper :
    ∀ (u : ℝ × ℝ), u ∈ nonzeroFieldDomain → ∀ x : ZLat d,
      G_inf d u x ≤ Real.exp (-tau d u (zToR x))
  ott_thm13_diff :
    ∀ (u₀ : ℝ × ℝ), u₀ ∈ posFieldDomain → ∀ x : RVec d, x ≠ 0 →
      DifferentiableAt ℝ (tau d u₀) x
  ott_thm22_renewal_at_u0 :
    ∀ (u₀ : ℝ × ℝ), u₀ ∈ posFieldDomain → ∀ ξ₀ ∈ frontier (polarBody d u₀),
      ∃ (δ₀ c₀ ν₀ : ℝ) (V₀ : Set (RVec d)) (ρL0 ρR0 p0 : ZLat d → ℝ),
        0 < δ₀ ∧ δ₀ < 1 ∧ 0 < c₀ ∧ 0 < ν₀ ∧
        IsOpen V₀ ∧ ξ₀ ∈ V₀ ∧
        (∀ y : ZLat d, 0 ≤ ρL0 y ∧ 0 ≤ ρR0 y ∧ 0 ≤ p0 y) ∧
        Summable (fun y : ZLat d => Real.exp (ν₀ * l2NormR (zToR y)) * ρL0 y) ∧
        Summable (fun y : ZLat d => Real.exp (ν₀ * l2NormR (zToR y)) * ρR0 y) ∧
        Summable (fun y : ZLat d => Real.exp (ν₀ * l2NormR (zToR y)) * p0 y) ∧
        (∀ (x : ZLat d), x ≠ 0 →
          (∃ t ∈ V₀ ∩ frontier (polarBody d u₀), dotR t (zToR x) = tau d u₀ (zToR x)) →
          ∀ (k : ℕ),
            u₀.2 ^ 2 * Real.exp (dotR ξ₀ (zToR x)) *
              (∑' C : SpatialCluster d,
                if decompCount (coneY d u₀ ξ₀ (1 - δ₀)) C x < k then
                  w_cluster d u₀ C x
                else 0)
            ≤ Real.exp (-c₀ * l2NormR (zToR x)) +
              ∑ M ∈ Finset.range k, convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x)

namespace Paper

/-- **Theorem 1.1 (Joint real analyticity in a magnetic field, version 1 of the paper).**
Assumes `d ≥ 2` and `ext : ExternalIsingInputs d` (box-covariance convergence following
Lebowitz–Martin-Löf 1972 uniqueness, Ott 2020 Theorems 1.2, 1.3 and Lemmas 3.1–3.2, and the
fixed-parameter renewal upper bound `ott_thm22_renewal_at_u0` derived from Ott 2020 Theorem 2.2 /
Sections 6.2–6.3; FKG, GHS, Griffiths II, random-current switching, and real-analytic IFT are
proved in the library). Concludes that for every `u₀ = (β₀, h₀) ∈ (0, ∞) × (ℝ \ {0})` and every
unit direction `s₀ ∈ S^{d-1}`, the directional inverse correlation length `(β, h, s) ↦ τ_{β, h}(s)`
is jointly real analytic at `(u₀, s₀)` in ambient `(ℝ × ℝ) × ℝ^d`. -/
theorem theorem_1_1 {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d) :
    ∀ u₀ ∈ nonzeroFieldDomain, ∀ s₀ ∈ unitSphere d,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × RVec d => tau d p.1 p.2) (u₀, s₀) := by
  sorry

/-- **Corollary 4.2(i) (Strict monotonicity in the magnetic field, version 1 of the paper).**
Assumes `d ≥ 2`, `ext : ExternalIsingInputs d` (as in `theorem_1_1`), `β > 0`, and
`s ∈ S^{d-1}`. Concludes that `h ↦ τ_{β, h}(s)` is strictly increasing on `(0, ∞)` and strictly
decreasing on `(-∞, 0)`. -/
theorem corollary_4_2_i {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {β : ℝ} (hβ : 0 < β) {s : RVec d} (hs : s ∈ unitSphere d) :
    StrictMonoOn (fun h : ℝ => tau d (β, h) s) (Set.Ioi 0) ∧
    StrictAntiOn (fun h : ℝ => tau d (β, h) s) (Set.Iio 0) := by
  sorry

end Paper

end IsingAnalyticMass
