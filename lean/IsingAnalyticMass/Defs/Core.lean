-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-!
# Core Definitions for Joint Real Analyticity of the Lattice Ising Inverse Correlation Length

This file defines the concrete lattice Ising model on `ℤ^d` (`d ≥ 2`), finite-volume and
infinite-volume truncated two-point functions, directional inverse correlation length `τ_u(x)`,
polar body `W_u`, complex-coupling Lee–Yang polynomials, spatial double random-current clusters,
fixed-cone decomposition objects, the Fourier–Laplace transform `Ĝ_u(ξ)`, properties `(R1)` and
`(R2)`, and the published external-input structures (`ExternalIsingInputs` and
`ZeroFieldExternalInputs`).

The nine core finite-volume Ising definitions in `namespace ProbabilityTheory` are adapted under
Apache-2.0 from Google DeepMind Formal Papers / `PaperLib`
(`https://github.com/google-deepmind/formal-papers`) and placed here in the exact order used in
`RegistryChallenge.lean`.
-/

namespace ProbabilityTheory

open Finset Matrix MeasureTheory
open scoped ENNReal NNReal

/-- Normalized finite-volume Gibbs measure $\mathbb{P}_\mu = \sum_{x \in L}
\frac{\mu(x)}{\sum_{z \in L} \mu(z)} \delta_x$ on a finite measurable space $L$. -/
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

/-! ### 1. Lattice, Vector Spaces, Norms, and Parameter Domains -/

/-- The `d`-dimensional integer lattice `ℤ^d`. -/
abbrev ZLat (d : ℕ) : Type := Fin d → ℤ

/-- Real `d`-dimensional coordinate space `ℝ^d`. -/
abbrev RVec (d : ℕ) : Type := Fin d → ℝ

/-- Complex `d`-dimensional coordinate space `ℂ^d`. -/
abbrev CVec (d : ℕ) : Type := Fin d → ℂ

/-- Embedding `ℤ^d → ℝ^d`. -/
def zToR {d : ℕ} (x : ZLat d) : RVec d := fun i => (x i : ℝ)

/-- Embedding `ℝ^d → ℂ^d`. -/
def rToC {d : ℕ} (x : RVec d) : CVec d := fun i => (x i : ℂ)

/-- Embedding `ℤ^d → ℂ^d`. -/
def zToC {d : ℕ} (x : ZLat d) : CVec d := fun i => (x i : ℂ)

/-- Real part of a complex vector in `ℂ^d`. -/
def reVec {d : ℕ} (ξ : CVec d) : RVec d := fun i => (ξ i).re

/-- Imaginary part of a complex vector in `ℂ^d`. -/
def imVec {d : ℕ} (ξ : CVec d) : RVec d := fun i => (ξ i).im

/-- Lattice `ℓ¹` norm `|x|₁` on `ℤ^d` as a natural number. -/
def l1NormZ {d : ℕ} (x : ZLat d) : ℕ := ∑ i : Fin d, (x i).natAbs

/-- Real `ℓ¹` norm `|x|₁ = ∑ |x_i|` on `ℝ^d`. -/
def l1NormR {d : ℕ} (x : RVec d) : ℝ := ∑ i : Fin d, |x i|

/-- Euclidean norm `|x| = √(∑ x_i²)` on `ℝ^d`. -/
noncomputable def l2NormR {d : ℕ} (x : RVec d) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ 2)

/-- Euclidean norm `|z| = √(∑ ‖z_i‖²)` on `ℂ^k`. -/
noncomputable def l2NormC {k : ℕ} (z : CVec k) : ℝ :=
  Real.sqrt (∑ i : Fin k, ‖z i‖ ^ 2)

/-- Real dot product `x · y` on `ℝ^d`. -/
def dotR {d : ℕ} (x y : RVec d) : ℝ := ∑ i : Fin d, x i * y i

/-- Complex bilinear dot product `ξ · ζ = ∑ ξ_i ζ_i` on `ℂ^d`. -/
def dotC {d : ℕ} (ξ ζ : CVec d) : ℂ := ∑ i : Fin d, ξ i * ζ i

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

/-- Coordinatewise Euclidean distance on `ℝ × ℝ`. -/
noncomputable def paramDist (u v : ℝ × ℝ) : ℝ :=
  Real.sqrt ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2)

/-- Coordinatewise Euclidean distance on `ℂ × ℂ`. -/
noncomputable def complexParamDist (u v : ℂ × ℂ) : ℝ :=
  Real.sqrt (‖u.1 - v.1‖ ^ 2 + ‖u.2 - v.2‖ ^ 2)

/-- Open polydisc `P(a, r) = {ξ ∈ ℂ^d : ∀ i, ‖ξ_i - a_i‖ < r}`. -/
def openPolydisc {d : ℕ} (a : CVec d) (r : ℝ) : Set (CVec d) :=
  {ξ : CVec d | ∀ i : Fin d, ‖ξ i - a i‖ < r}

/-! ### 2. Nearest-Neighbor Ising Model on `ℤ^d` -/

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

/-- Finite-volume truncated two-point function `⟨σ_0; σ_x⟩_{Λ_n, u}` on the box `Λ_n = [-n, n]^d`. -/
noncomputable def G_box (d n : ℕ) (u : ℝ × ℝ) (x : ZLat d) : ℝ :=
  if hx : (0 : ZLat d) ∈ box d n ∧ x ∈ box d n then
    isingSpinCov 1 (u.1 • nnAdj (box d n)) (fun _ => u.2)
      {⟨0, hx.1⟩} {⟨x, hx.2⟩}
  else 0

/-- Infinite-volume truncated two-point function `G_u(x) = lim_{n → ∞} ⟨σ_0; σ_x⟩_{Λ_n, u}`. -/
noncomputable def G_inf (d : ℕ) (u : ℝ × ℝ) (x : ZLat d) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ => G_box d n u x)

/-- Directional inverse correlation length (mass)
`τ_u(x) = lim_{n → ∞} -(1/n) log G_u(⌊n x⌋)`. -/
noncomputable def tau (d : ℕ) (u : ℝ × ℝ) (x : RVec d) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ =>
    -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)))

/-- Polar body `W_u = {ξ ∈ ℝ^d : ∀ x ∈ ℝ^d, ξ · x ≤ τ_u(x)}`. -/
def polarBody (d : ℕ) (u : ℝ × ℝ) : Set (RVec d) :=
  {ξ : RVec d | ∀ x : RVec d, dotR ξ x ≤ tau d u x}

/-! ### 3. Section 2: Complex-Coupling Lee–Yang Polynomial and Complex Partition Function -/

/-- Edge boundary `∂X` of `X ⊆ V` in a finite simple graph `G`: edges with exactly one endpoint in `X`. -/
def edgeBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => (e.toFinset ∩ X).card = 1)

/-- Multiaffine Lee–Yang polynomial `P(z) = ∑_{X ⊆ V} (∏_{e ∈ ∂X} A_e) (∏_{x ∈ X} z_x)` (eq. (2.1)). -/
noncomputable def leeYangPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Sym2 V → ℂ) (z : V → ℂ) : ℂ :=
  ∑ X ∈ (Finset.univ : Finset V).powerset,
    (∏ e ∈ edgeBoundary G X, A e) * (∏ x ∈ X, z x)

/-- Edge spin product `σ_x σ_y` for an edge `e = {x, y}` viewed in `ℂ`. -/
def spinEdgeC {V : Type*} [DecidableEq V] (e : Sym2 V) (σ : V → Bool) : ℂ :=
  ∏ x ∈ e.toFinset, (isingSpin (σ x) : ℂ)

/-- Complex-parameter partition function `Z = ∑_σ exp(∑_{e} β_e σ_e + ∑_x h_x σ_x)` (eq. (2.1)). -/
noncomputable def complexPartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℂ) (h : V → ℂ) : ℂ :=
  ∑ σ : V → Bool,
    Complex.exp ((∑ e ∈ G.edgeFinset, β e * spinEdgeC e σ) +
      ∑ x : V, h x * (isingSpin (σ x) : ℂ))

/-- Complex-parameter expectation of an observable `f : (V → Bool) → ℂ` on a finite graph `G`. -/
noncomputable def complexExpect {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℂ) (h : V → ℂ)
    (f : (V → Bool) → ℂ) : ℂ :=
  (complexPartition G β h)⁻¹ *
    ∑ σ : V → Bool,
      f σ * Complex.exp ((∑ e ∈ G.edgeFinset, β e * spinEdgeC e σ) +
        ∑ x : V, h x * (isingSpin (σ x) : ℂ))

theorem isNearestNeighbor_symm {d : ℕ} {x y : ZLat d} (h : isNearestNeighbor x y) :
    isNearestNeighbor y x := by
  unfold isNearestNeighbor l1NormZ at h ⊢
  have hneg : ∀ i : Fin d, (y i - x i).natAbs = (x i - y i).natAbs := fun i => by
    rw [← Int.natAbs_neg, neg_sub]
  simpa [Pi.sub_apply, hneg] using h

theorem isNearestNeighbor_irrefl {d : ℕ} (x : ZLat d) : ¬ isNearestNeighbor x x := by
  intro h
  unfold isNearestNeighbor l1NormZ at h
  simp only [sub_self, Pi.zero_apply, Int.natAbs_zero, Finset.sum_const_zero] at h
  exact Nat.zero_ne_one h

/-- Induced nearest-neighbor simple graph on a finite subset `V ⊂ ℤ^d`. -/
def inducedNN {d : ℕ} (V : Finset (ZLat d)) : SimpleGraph V where
  Adj x y := isNearestNeighbor x.1 y.1
  symm := ⟨fun _ _ h => isNearestNeighbor_symm h⟩
  loopless := ⟨fun x => isNearestNeighbor_irrefl x.1⟩

instance instDecidableRelInducedNN {d : ℕ} (V : Finset (ZLat d)) :
    DecidableRel (inducedNN V).Adj :=
  fun x y => instDecidableIsNearestNeighbor x.1 y.1

/-- Complex-parameter finite-volume covariance `⟨σ_0; σ_x⟩_{Λ_n, (β, h)}` on `Λ_n = [-n, n]^d`. -/
noncomputable def G_box_complex (d n : ℕ) (u : ℂ × ℂ) (x : ZLat d) : ℂ :=
  if hx : (0 : ZLat d) ∈ box d n ∧ x ∈ box d n then
    let G := inducedNN (box d n)
    let x0 : box d n := ⟨0, hx.1⟩
    let xx : box d n := ⟨x, hx.2⟩
    complexExpect G (fun _ => u.1) (fun _ => u.2) (fun σ => (isingSpin (σ x0) : ℂ) * (isingSpin (σ xx) : ℂ)) -
      complexExpect G (fun _ => u.1) (fun _ => u.2) (fun σ => (isingSpin (σ x0) : ℂ)) *
      complexExpect G (fun _ => u.1) (fun _ => u.2) (fun σ => (isingSpin (σ xx) : ℂ))
  else 0

/-! ### 4. Section 3: Spin Interpolation, Cluster Weights, and Fixed-Cone Renewal -/

/-- Normalized spin partition function `Z̃_V(J, h) = 2^{-|V|} Z_V(1, J, h)` (Lemma 3.1(ii)). -/
noncomputable def Z_tilde {d : ℕ} (V : Finset (ZLat d)) (J : Matrix V V ℝ) (h : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ V.card * isingPartition 1 J (fun _ => h)

/-- Finite-volume cluster exclusion factor `q_{V, u}(S) = (Z̃_{V \ S}(β, h) / Z̃_V(β, h))²`. -/
noncomputable def q_graph {d : ℕ} (V : Finset (ZLat d)) (u : ℝ × ℝ) (S : Finset (ZLat d)) : ℝ :=
  (Z_tilde (V \ S) (u.1 • nnAdj (V \ S)) u.2 / Z_tilde V (u.1 • nnAdj V) u.2) ^ 2

/-- Infinite-volume cluster exclusion factor `q_u(S) = lim_{n → ∞} q_{Λ_n, u}(S)`. -/
noncomputable def q_inf (d : ℕ) (u : ℝ × ℝ) (S : Finset (ZLat d)) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ => q_graph (box d n) u S)

/-- Spatial edges of a finite subset `V ⊂ ℤ^d` viewed as unordered nearest-neighbor pairs. -/
def spatialEdges {d : ℕ} (V : Finset (ZLat d)) : Finset (Sym2 (ZLat d)) :=
  (V.offDiag.filter (fun p => isNearestNeighbor p.1 p.2)).image (fun p => s(p.1, p.2))

/-- Spatial edges of `V` incident to `S ⊂ ℤ^d`. -/
def incSpatialEdges {d : ℕ} (V S : Finset (ZLat d)) : Finset (Sym2 (ZLat d)) :=
  (spatialEdges V).filter (fun e => ∃ v ∈ S, v ∈ e)

/-- Interpolated nearest-neighbor coupling matrix `J^{(s, t)}` equal to `s * β` on `E₁`,
`t * β` on `E₂`, and `β` on `spatialEdges V \ (E₁ ∪ E₂)`. -/
def interpCoupling {d : ℕ} (V : Finset (ZLat d)) (E₁ E₂ : Finset (Sym2 (ZLat d)))
    (β s t : ℝ) : Matrix V V ℝ :=
  fun x y =>
    if isNearestNeighbor x.1 y.1 then
      if s(x.1, y.1) ∈ E₁ then s * β
      else if s(x.1, y.1) ∈ E₂ then t * β
      else β
    else 0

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

/-- Spatial double-current weight `a_u(C; x)` expressed via parity states `n̄, m̄ ∈ {0, 1, 2}`
(Section 3.1 and Lemma 3.2 Step 3). -/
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

/-- Open convex cone `Y = {y ∈ ℝ^d : ξ₀ · y > κ τ_{u₀}(y)}`. -/
def coneY (d : ℕ) (u₀ : ℝ × ℝ) (ξ₀ : RVec d) (κ : ℝ) : Set (RVec d) :=
  {y : RVec d | dotR ξ₀ y > κ * tau d u₀ y}

/-- Continuous geometric realization `C̃ ⊂ ℝ^d` of a spatial cluster `C` (vertices and closed
unit edge segments). -/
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

/-- Discrete convolution `(μ * ν)(x) = ∑'_y μ(y) ν(x - y)` on `ℤ^d`. -/
noncomputable def convZ {d : ℕ} (μ ν : ZLat d → ℝ) (x : ZLat d) : ℝ :=
  ∑' y : ZLat d, μ y * ν (x - y)

/-- Iterated convolution `p^{*M}` on `ℤ^d`. -/
noncomputable def iterConvZ {d : ℕ} (p : ZLat d → ℝ) : ℕ → ZLat d → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | M + 1 => convZ (iterConvZ p M) p

/-- Mean displacement `μ = ∑'_y y p(y) ∈ ℝ^d`. -/
noncomputable def meanZ {d : ℕ} (p : ZLat d → ℝ) : RVec d :=
  fun i => ∑' y : ZLat d, (y i : ℝ) * p y

/-- Covariance quadratic form `vᵀ Cov(p) v = ½ ∑'_{y, z} p(y) p(z) (v · (y - z))²`. -/
noncomputable def covQuadZ {d : ℕ} (p : ZLat d → ℝ) (v : RVec d) : ℝ :=
  (1 / 2 : ℝ) * ∑' y : ZLat d, ∑' z : ZLat d, p y * p z * (dotR v (zToR (y - z))) ^ 2

/-- Rescaled boundary point `t_u = λ_u ξ₀ ∈ ∂W_u` (eq. (3.11)). -/
noncomputable def rescaledBoundaryPt (d : ℕ) (u : ℝ × ℝ) (ξ₀ : RVec d) : RVec d :=
  (sSup {r : ℝ | ∃ s ∈ unitSphere d, r = dotR ξ₀ s / tau d u s})⁻¹ • ξ₀

/-! ### 5. Section 3.3 & Section 4: Fourier–Laplace Transform and Properties (R1)–(R2) -/

/-- Fourier–Laplace transform `Ĝ_u(ξ) = ∑'_{x ∈ ℤ^d} G_u(x) exp(ξ · x)`. -/
noncomputable def G_hat (d : ℕ) (u : ℝ × ℝ) (ξ : CVec d) : ℂ :=
  ∑' x : ZLat d, (G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x))

/-- Absolute convergence of the Fourier–Laplace series for `Ĝ_u(ξ)`. -/
def G_hat_abs_conv (d : ℕ) (u : ℝ × ℝ) (ξ : CVec d) : Prop :=
  Summable (fun x : ZLat d => ‖(G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x))‖)

/-- Property `(R1)` of Section 4: uniform bounded analytic continuation of `1 / Ĝ_u` to `D`
for all `u ∈ I`. -/
def HasPropertyR1 (d : ℕ) (I : Set (ℝ × ℝ)) (D : Set (CVec d)) (M : ℝ)
    (F : (ℝ × ℝ) → CVec d → ℂ) : Prop :=
  (∀ u ∈ I, DifferentiableOn ℂ (F u) D) ∧
  (∀ u ∈ I, ∀ ξ ∈ D, ‖F u ξ‖ ≤ M) ∧
  (∀ u ∈ I, ∀ ξ ∈ D, G_hat_abs_conv d u ξ → G_hat d u ξ ≠ 0 ∧ F u ξ = (G_hat d u ξ)⁻¹)

/-- Property `(R2)` of Section 4: uniform local characterization of `int(W_u)` and `∂W_u` on a
single real ball `B_ℝ(ξ₀, r')`, nonvanishing gradient, and strictly positive curvature of `∂W_{u₀}`
at `ξ₀` (negative definite tangential Hessian of `F_{u₀}`). -/
def HasPropertyR2 (d : ℕ) (u₀ : ℝ × ℝ) (ξ₀ : RVec d) (I : Set (ℝ × ℝ)) (D : Set (CVec d))
    (F : (ℝ × ℝ) → CVec d → ℂ) : Prop :=
  ∃ r' : ℝ, 0 < r' ∧
    (∀ ξ : RVec d, l2NormR (ξ - ξ₀) < r' → rToC ξ ∈ D) ∧
    (∀ u ∈ I, ∀ ξ : RVec d, l2NormR (ξ - ξ₀) < r' →
      (F u (rToC ξ)).im = 0 ∧
      (0 < (F u (rToC ξ)).re ↔ ξ ∈ interior (polarBody d u)) ∧
      ((F u (rToC ξ)).re = 0 ↔ ξ ∈ frontier (polarBody d u))) ∧
    fderiv ℝ (fun ξ : RVec d => (F u₀ (rToC ξ)).re) ξ₀ ≠ 0 ∧
    (∃ c_curv : ℝ, 0 < c_curv ∧
      ∀ η : RVec d,
        fderiv ℝ (fun ξ : RVec d => (F u₀ (rToC ξ)).re) ξ₀ η = 0 →
        fderiv ℝ (fun ξ : RVec d => fderiv ℝ (fun ζ : RVec d => (F u₀ (rToC ζ)).re) ξ η) ξ₀ η
          ≤ -c_curv * (l2NormR η) ^ 2)

/-! ### 6. Published External Inputs (`LebowitzMartinLof`, `OttField`, `dAlimonteGassmann`) -/

/-- Published external theorems for the nonzero-field ferromagnetic Ising model on `ℤ^d` (`d ≥ 2`),
cited in the paper:
- Lebowitz–Martin-Löf (1972): uniqueness of the infinite-volume Gibbs state for `h ≠ 0`.
- Ott (2020, CMP 374, arXiv:1810.06869v2): Theorem 1.2 & Lemmas 3.1–3.2 (norm `τ_u`,
  supermultiplicativity, `cosh(h)^{-|x|₁}` decay), Theorem 1.3 (differentiability of `τ_{u₀}`),
  and Theorem 2.2 & Sections 6.2–6.3 (fixed-parameter Ornstein–Zernike renewal representation at a
  single parameter `u₀` and boundary point `ξ₀`).
Note: FKG, GHS, Griffiths II, random-current switching, and real-analytic IFT are NOT assumed here;
they are proved in `IsingAnalyticMass.External.*`. -/
structure ExternalIsingInputs (d : ℕ) : Prop where
  /-- `[LebowitzMartinLof]` (1972): uniqueness of the infinite-volume Gibbs state for `β > 0, h ≠ 0`
  gives thermodynamic-limit convergence of the finite-volume covariance `G_{Λ_n, u}(x)`. -/
  lml_tendsto_G :
    ∀ (u : ℝ × ℝ), u ∈ nonzeroFieldDomain → ∀ x : ZLat d,
      ∃ L : ℝ, Tendsto (fun n : ℕ => G_box d n u x) atTop (nhds L)
  /-- `[OttField]` Lemma 3.2 (2020): finite-graph exponential decay in positive field `h > 0`
  for any finite spatial subgraph `V ⊂ ℤ^d` with symmetric nearest-neighbor nonnegative couplings. -/
  ott_lem32_finite :
    ∀ (V : Finset (ZLat d)) (J : Matrix V V ℝ), IsNNCoupling V J →
      ∀ (h : ℝ), 0 < h → ∀ i j : V,
        G_graph V J (fun _ => h) i j ≤ ((Real.cosh h) ^ (l1NormZ (i.1 - j.1)))⁻¹
  /-- `[OttField]` Theorem 1.2 (2020): existence of the directional inverse correlation length
  limit `τ_u(x) = lim_{n → ∞} -(1/n) log G_u(⌊n x⌋)`. -/
  ott_thm12_tau_exists :
    ∀ (u : ℝ × ℝ), u ∈ nonzeroFieldDomain → ∀ x : RVec d,
      ∃ L : ℝ, Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)))
        atTop (nhds L)
  /-- `[OttField]` Theorem 1.2 (2020): `τ_u` is a norm on `ℝ^d` for every `u ∈ 𝒰`. -/
  ott_thm12_tau_norm :
    ∀ (u : ℝ × ℝ), u ∈ nonzeroFieldDomain →
      (∀ x : RVec d, 0 ≤ tau d u x) ∧
      (∀ x : RVec d, tau d u x = 0 ↔ x = 0) ∧
      (∀ (c : ℝ) (x : RVec d), tau d u (c • x) = |c| * tau d u x) ∧
      (∀ x y : RVec d, tau d u (x + y) ≤ tau d u x + tau d u y)
  /-- `[OttField]` Lemma 3.1 (2020): supermultiplicativity `G_u(x + y) ≥ G_u(x) G_u(y)`. -/
  ott_lem31_supermult :
    ∀ (u : ℝ × ℝ), u ∈ nonzeroFieldDomain → ∀ x y : ZLat d,
      G_inf d u x * G_inf d u y ≤ G_inf d u (x + y)
  /-- `[OttField]` Theorem 1.2 (2020): upper bound `G_u(x) ≤ exp(-τ_u(x))`. -/
  ott_thm12_upper :
    ∀ (u : ℝ × ℝ), u ∈ nonzeroFieldDomain → ∀ x : ZLat d,
      G_inf d u x ≤ Real.exp (-tau d u (zToR x))
  /-- `[OttField]` Theorem 1.3 (2020): at a fixed parameter `u₀ ∈ (0, ∞)²`, the norm `τ_{u₀}`
  is differentiable on `ℝ^d \ {0}`. -/
  ott_thm13_diff :
    ∀ (u₀ : ℝ × ℝ), u₀ ∈ posFieldDomain → ∀ x : RVec d, x ≠ 0 →
      DifferentiableAt ℝ (tau d u₀) x
  /-- `[OttField]` Theorem 2.2, Sections 6.2–6.3 (pp. 18–21), and eq. (7) (2020):
  fixed-parameter Ornstein–Zernike renewal representation at a single parameter `u₀ ∈ (0, ∞)²`
  and boundary point `ξ₀ ∈ ∂W_{u₀}`, yielding a cone `Y₀ = {y : ξ₀ · y > (1 - δ₀) τ_{u₀}(y)}`,
  an open neighborhood `V₀ ⊂ ∂W_{u₀}` of `ξ₀`, constants `c₀, ν₀ > 0`, and nonnegative measures
  `ρ_{L,0}, ρ_{R,0}, p₀` on `ℤ^d` with exponential tails such that for every `x ∈ ℤ^d \ {0}`
  dual to some `t ∈ V₀` and every `k : ℕ`, the tilted weight of clusters with `< k`
  `Y₀`-decomposition points is bounded by the `M < k` renewal sum plus `e^{-c₀ |x|}`
  (applying Ott Theorem 2.2 to `f(C) = 1{𝒩_{Y₀}(C; 0, x) < k}` and using `𝒩_{Y₀} ≥ M + 1`
  on concatenations of `M` interior blocks). -/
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

/-- Published external inputs for the subcritical zero-field Ising model (`h = 0, 0 < β < β_c`),
used ONLY for Corollary 4.2(ii): uniqueness of the subcritical zero-field Gibbs state, existence
of `τ_{β,0}` as a norm, and `[dAlimonteGassmann]` (arXiv:2610.23843v1, Corollary 1.4) real
analyticity of `β ↦ τ_{β,0}(s)` on `(0, β_c)`. -/
structure ZeroFieldExternalInputs (d : ℕ) where
  /-- Critical inverse temperature `β_c(d) > 0`. -/
  beta_c : ℝ
  beta_c_pos : 0 < beta_c
  /-- Uniqueness of the infinite-volume Gibbs measure for `h = 0, 0 < β < β_c` gives convergence
  of finite-volume two-point correlations `G_{Λ_n, (β, 0)}(x) → G_{(β, 0)}(x)`. -/
  zero_field_tendsto_G :
    ∀ β : ℝ, 0 < β → β < beta_c → ∀ x : ZLat d,
      ∃ L : ℝ, Tendsto (fun n : ℕ => G_box d n (β, 0) x) atTop (nhds L)
  /-- Existence of the inverse correlation length limit `τ_{β, 0}(x)` for `0 < β < β_c`. -/
  zero_field_tau_exists :
    ∀ β : ℝ, 0 < β → β < beta_c → ∀ x : RVec d,
      ∃ L : ℝ, Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (G_inf d (β, 0) (floorVec n x)))
        atTop (nhds L)
  /-- `τ_{β, 0}` is positively homogeneous and continuous (a norm) on `ℝ^d` for `0 < β < β_c`. -/
  zero_field_tau_norm :
    ∀ β : ℝ, 0 < β → β < beta_c →
      (∀ x : RVec d, 0 ≤ tau d (β, 0) x) ∧
      (∀ (c : ℝ) (x : RVec d), tau d (β, 0) (c • x) = |c| * tau d (β, 0) x) ∧
      (∀ x y : RVec d, tau d (β, 0) (x + y) ≤ tau d (β, 0) x + tau d (β, 0) y)
  /-- `[dAlimonteGassmann]` (arXiv:2610.23843v1, Corollary 1.4, with `q = 2, β_Potts = 2β`):
  for every `s ∈ S^{d-1}`, `β ↦ τ_{β, 0}(s)` is real analytic on `(0, β_c)`. -/
  dAG_cor14_analytic :
    ∀ s ∈ unitSphere d, AnalyticOnNhd ℝ (fun β : ℝ => tau d (β, 0) s) (Set.Ioo 0 beta_c)

end IsingAnalyticMass
