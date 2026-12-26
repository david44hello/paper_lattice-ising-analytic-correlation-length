-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core
import IsingAnalyticMass.Proofs.TwoConstants
import IsingAnalyticMass.Proofs.LeeYang
import IsingAnalyticMass.Proofs.ComplexPair
import IsingAnalyticMass.Proofs.SpinInterpolation
import IsingAnalyticMass.Proofs.ClusterComparison
import IsingAnalyticMass.Proofs.FixedConeRenewal
import IsingAnalyticMass.Proofs.AnalyticContinuation
import IsingAnalyticMass.Proofs.CrossLemma
import IsingAnalyticMass.Proofs.MainTheorem

@[expose] public section

/-!
# Paper Statements — *Any Nonzero Magnetic Field Makes the Lattice Ising Inverse Correlation Length Jointly Real Analytic Across All Temperatures*

Theorem numbers match version 1 of the paper. Each declaration links directly to its proof
in `IsingAnalyticMass.Proofs.*`.
-/

namespace IsingAnalyticMass.Paper

open Filter Topology ProbabilityTheory

/-- **Theorem 1.1 (`thm:main`, Joint real analyticity in a magnetic field, version 1 of the paper).**
Assumes `d ≥ 2` and `ext : ExternalIsingInputs d` (box-covariance convergence following
Lebowitz–Martin-Löf 1972 uniqueness, Ott 2020 Theorems 1.2, 1.3 and Lemmas 3.1–3.2, and the
fixed-parameter renewal upper bound `ott_thm22_renewal_at_u0` derived from Ott 2020 Theorem 2.2 /
Sections 6.2–6.3; FKG, GHS, Griffiths II, random-current switching, and real-analytic IFT are
proved in the library and not assumed). Concludes that for every `u₀ ∈ nonzeroFieldDomain` and
`s₀ ∈ unitSphere d`, `(β, h, s) ↦ τ_{β, h}(s)` is jointly real analytic at `(u₀, s₀)` in ambient
`(ℝ × ℝ) × ℝ^d`. -/
theorem theorem_1_1 {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d) :
    ∀ u₀ ∈ nonzeroFieldDomain, ∀ s₀ ∈ unitSphere d,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × RVec d => tau d p.1 p.2) (u₀, s₀) :=
  thm_1_1_joint_real_analyticity hd ext

/-- **Lemma 2.1 (`lee:two`, Two constants).** -/
theorem lemma_2_1 {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u₀ : RVec k) {ρ M q : ℝ}, 0 < ρ → 0 ≤ M → 0 < q → q ≤ 1 →
        ∀ (g : CVec k → ℂ),
          DifferentiableOn ℂ g {u : CVec k | l2NormC (u - rToC u₀) < ρ} →
          (∀ u : CVec k, l2NormC (u - rToC u₀) < ρ → ‖g u‖ ≤ M) →
          (∀ x : RVec k, l2NormR (x - u₀) < ρ → ‖g (rToC x)‖ ≤ M * q) →
          ∀ u : CVec k, l2NormR (reVec u - u₀) < ρ / 2 → l2NormR (imVec u) ≤ δ * ρ →
            ‖g u‖ ≤ M * q ^ (1 - ε) :=
  lemma_2_1_two_constants hε0 hε1

/-- **Lemma 2.2 (`lee:zeros`, Complex-coupling Lee–Yang theorem).** -/
theorem lemma_2_2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hdeg : ∀ x : V, G.degree x ≤ 2 * d)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (A : Sym2 V → ℂ)
    (hA1 : ∀ e ∈ G.edgeFinset, ‖A e‖ < 1)
    (hAim : ∀ e ∈ G.edgeFinset, |(A e).im| ≤ (1 / 4 : ℝ) * (1 - ‖A e‖ ^ 2) * (1 - r ^ 2))
    (z : V → ℂ) (hz : ∀ x : V, ‖z x‖ < r ^ (2 * d)) :
    leeYangPoly G A z ≠ 0 :=
  lemma_2_2_lee_yang_zeros G d hdeg hr0 hr1 A hA1 hAim z hz

/-- **Proposition 2.3 (`lee:main`, Complex-parameter analyticity and exponential decay of `G_u(x)`).** -/
theorem proposition_2_3 {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ nonzeroFieldDomain) :
    ∃ (ρ C ν : ℝ) (G_ext : ZLat d → CVec 2 → ℂ),
      0 < ρ ∧ 0 < C ∧ 0 < ν ∧
      (∀ x : ZLat d, DifferentiableOn ℂ (G_ext x)
        {u : CVec 2 | l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ}) ∧
      (∀ x : ZLat d, ∀ u : ℝ × ℝ,
        l2NormR (![u.1, u.2] - ![u₀.1, u₀.2]) < ρ →
        u ∈ nonzeroFieldDomain →
        G_ext x (rToC ![u.1, u.2]) = (G_inf d u x : ℂ)) ∧
      (∀ x : ZLat d, ∀ u : CVec 2,
        l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ →
        ‖G_ext x u‖ ≤ C * Real.exp (-ν * l2NormR (zToR x))) :=
  prop_2_3_complex_pair_decay hd ext hu₀

/-- **Lemma 3.1 (`oz:interp`, Spin-interpolation estimates).** -/
theorem lemma_3_1 {d : ℕ} (ext : ExternalIsingInputs d)
    {β_min β_max h_min h_max : ℝ}
    (hβ0 : 0 < β_min) (hβ : β_min ≤ β_max) (hh0 : 0 < h_min) (hh : h_min ≤ h_max)
    (V : Finset (ZLat d)) {u : ℝ × ℝ}
    (huβ : β_min ≤ u.1 ∧ u.1 ≤ β_max) (huh : h_min ≤ u.2 ∧ u.2 ≤ h_max) :
    let a : ℝ := Real.log (Real.cosh h_min)
    let C_int : ℝ := 8 * (d : ℝ) ^ 2 * β_max ^ 2 * (1 + Real.exp a) ^ 2
    (∀ (J : Matrix V V ℝ), IsNNCoupling V J →
      ∀ (A B : Finset V), (A.card = 1 ∨ A.card = 2) → (B.card = 1 ∨ B.card = 2) →
        |isingSpinCov 1 J (fun _ => u.2) A B|
          ≤ ∑ i ∈ A, ∑ j ∈ B, Real.exp (-a * (l1NormZ (i.1 - j.1) : ℝ))) ∧
    (∀ (E₁ E₂ : Finset (Sym2 (ZLat d))),
      E₁ ⊆ spatialEdges V → E₂ ⊆ spatialEdges V → Disjoint E₁ E₂ →
      let F : ℝ → ℝ → ℝ := fun s t =>
        Real.log (Z_tilde V (interpCoupling V E₁ E₂ u.1 s t) u.2)
      |F 0 0 - F 0 1 - F 1 0 + F 1 1|
        ≤ β_max ^ 2 * ∑ e ∈ E₁, ∑ f ∈ E₂, ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset,
            Real.exp (-a * (l1NormZ (i - j) : ℝ))) ∧
    (∀ (S : Finset (ZLat d)) (B : Finset (V \ S : Finset (ZLat d))),
      (B.card = 1 ∨ B.card = 2) →
      let B_in_V : Finset V := B.attach.image (fun x => ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩)
      |isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => u.2) (isingSpinProd B) -
       isingExpect 1 (u.1 • nnAdj V) (fun _ => u.2) (isingSpinProd B_in_V)|
        ≤ β_max * ∑ e ∈ incSpatialEdges V S, ∑ i ∈ e.toFinset, ∑ j ∈ B,
            Real.exp (-a * (l1NormZ (i - j.1) : ℝ))) ∧
    (∀ (P T : Finset (ZLat d)), P ⊆ V → T ⊆ V →
      (∀ z ∈ P, ∀ y ∈ T, 1 < l1NormZ (z - y)) →
      |Real.log (q_graph V u (P ∪ T) / (q_graph V u P * q_graph V u T))|
        ≤ C_int * ∑ z ∈ P, ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ))) :=
  lemma_3_1_spin_interpolation ext hβ0 hβ hh0 hh V huβ huh

/-- **Lemma 3.2 (`oz:comp`, Cluster-weight comparison and uniform volume tail).** -/
theorem lemma_3_2 {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {β_min β_max h_min h_max : ℝ}
    (hβ0 : 0 < β_min) (hβ : β_min ≤ β_max) (hh0 : 0 < h_min) (hh : h_min ≤ h_max) :
    let Q : Set (ℝ × ℝ) := {u | β_min ≤ u.1 ∧ u.1 ≤ β_max ∧ h_min ≤ u.2 ∧ u.2 ≤ h_max}
    let a₀ : ℝ := 2 * Real.log (Real.cosh h_min)
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ (S : Finset (ZLat d)) (u : ℝ × ℝ), u ∈ Q →
        Tendsto (fun n : ℕ => q_graph (box d n) u S) atTop (nhds (q_inf d u S)) ∧
        0 < q_inf d u S ∧
        ∀ x : ZLat d, q_inf d u (S.image (· + x)) = q_inf d u S) ∧
      (∀ u ∈ Q, ∀ x : ZLat d,
        HasSum (fun C : SpatialCluster d => w_cluster d u C x) (G_inf d u x) ∧
        ∀ k : ℕ, 1 ≤ k →
          (∑' C : SpatialCluster d,
            if k ≤ C.verts.card then w_cluster d u C x else 0)
            ≤ Real.exp (-a₀ * (k : ℝ))) ∧
      (∀ u ∈ Q, ∀ u₀ ∈ Q, ∀ x : ZLat d, ∀ C : SpatialCluster d,
        (0 : ZLat d) ∈ C.verts → x ∈ C.verts →
        Real.exp (-L * paramDist u u₀ * (C.verts.card : ℝ)) * w_cluster d u₀ C x
          ≤ w_cluster d u C x ∧
        w_cluster d u C x
          ≤ Real.exp (L * paramDist u u₀ * (C.verts.card : ℝ)) * w_cluster d u₀ C x) :=
  lemma_3_2_cluster_comparison hd ext hβ0 hβ hh0 hh

/-- **Lemma 3.3 (`oz:cont`, Local Lipschitz continuity of `τ_u` and Hausdorff convergence of `W_u`).** -/
theorem lemma_3_3 {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ nonzeroFieldDomain) :
    ∃ (r C_lip : ℝ), 0 < r ∧ 0 ≤ C_lip ∧
      (∀ u ∈ nonzeroFieldDomain, ∀ v ∈ nonzeroFieldDomain,
        paramDist u u₀ < r → paramDist v u₀ < r →
        ∀ x y : RVec d,
          |tau d u x - tau d v y|
            ≤ C_lip * (paramDist u v * l2NormR x + l2NormR (x - y))) ∧
      (∀ u ∈ nonzeroFieldDomain, paramDist u u₀ < r →
        ∀ s ∈ unitSphere d, |tau d u s - tau d u₀ s| ≤ C_lip * paramDist u u₀) ∧
      Tendsto (fun u : ℝ × ℝ => Metric.hausdorffDist (polarBody d u) (polarBody d u₀))
        (nhds u₀) (nhds 0) :=
  lemma_3_3_tau_locally_lipschitz hd ext hu₀

/-- **Proposition 3.4 (`oz:renewal`, Uniform fixed-cone renewal representation).** -/
theorem proposition_3_4 {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ posFieldDomain)
    {ξ₀ : RVec d} (hξ₀ : ξ₀ ∈ frontier (polarBody d u₀)) :
    ∃ (δ c_star ν_star C_star q₀ m₀ m₁ c_curv : ℝ)
      (ρL ρR p E : (ℝ × ℝ) → ZLat d → ℝ),
      0 < δ ∧ 0 < c_star ∧ 0 < ν_star ∧ 0 < C_star ∧
      0 < q₀ ∧ 0 < m₀ ∧ 0 < m₁ ∧ 0 < c_curv ∧
      let I : Set (ℝ × ℝ) := {u | paramDist u u₀ ≤ δ}
      I ⊆ posFieldDomain ∧
      ∀ u ∈ I,
        let t_u := rescaledBoundaryPt d u ξ₀
        (∀ y : ZLat d, 0 ≤ ρL u y ∧ 0 ≤ ρR u y ∧ 0 ≤ p u y) ∧
        (∑' y : ZLat d, p u y) = 1 ∧
        (∀ x : ZLat d,
          Real.exp (dotR t_u (zToR x)) * G_inf d u x
            = (∑' M : ℕ, convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x) + E u x ∧
          0 ≤ E u x ∧ E u x ≤ C_star * Real.exp (-c_star * l2NormR (zToR x))) ∧
        (∀ y : ZLat d,
          max (max (ρL u y) (ρR u y)) (p u y) ≤ C_star * Real.exp (-ν_star * l2NormR (zToR y))) ∧
        q₀ ≤ (∑' y : ZLat d, ρL u y) ∧
        1 ≤ (∑' y : ZLat d, ρR u y) ∧
        m₁ ≤ dotR t_u (meanZ (p u)) ∧
        m₀ ≤ l2NormR (meanZ (p u)) ∧
        (∀ v : RVec d, c_curv * (l2NormR v) ^ 2 ≤ covQuadZ (p u) v) :=
  prop_3_4_uniform_renewal hd ext hu₀ hξ₀

/-- **Proposition 3.5 (`oz:main`, Uniform real-parameter analytic continuation of `1 / Ĝ_u`).** -/
theorem proposition_3_5 {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ nonzeroFieldDomain)
    {ξ₀ : RVec d} (hξ₀ : ξ₀ ∈ frontier (polarBody d u₀)) :
    ∃ (I : Set (ℝ × ℝ)) (D : Set (CVec d)) (M : ℝ) (F : (ℝ × ℝ) → CVec d → ℂ),
      IsOpen I ∧ u₀ ∈ I ∧ I ⊆ nonzeroFieldDomain ∧
      IsOpen D ∧ IsConnected D ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → rToC (t • ξ₀) ∈ D) ∧
      0 ≤ M ∧
      HasPropertyR1 d I D M F ∧
      HasPropertyR2 d u₀ ξ₀ I D F :=
  prop_3_5_analytic_continuation hd ext hu₀ hξ₀

/-- **Lemma 4.1 (`cr:cross`, Elementary polydisc-chain cross lemma).** -/
theorem lemma_4_1 {k d : ℕ}
    {u₀ : RVec k} {ρ_u : ℝ} (hρ_u : 0 < ρ_u)
    {D : Set (CVec d)} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    {a₀ : CVec d} {r₀ : ℝ} (hr₀ : 0 < r₀) (hD0_sub : openPolydisc a₀ r₀ ⊆ D)
    {M : ℝ} (hM : 0 ≤ M)
    (F : CVec k → CVec d → ℂ)
    (hF_joint : DifferentiableOn ℂ (Function.uncurry F)
      ({u : CVec k | l2NormC (u - rToC u₀) < ρ_u} ×ˢ openPolydisc a₀ r₀))
    (hF_bdd_joint : ∀ u : CVec k, l2NormC (u - rToC u₀) < ρ_u →
      ∀ ξ ∈ openPolydisc a₀ r₀, ‖F u ξ‖ ≤ M)
    (hF_real_holo : ∀ x : RVec k, l2NormR (x - u₀) < ρ_u →
      DifferentiableOn ℂ (F (rToC x)) D)
    (hF_real_bdd : ∀ x : RVec k, l2NormR (x - u₀) < ρ_u →
      ∀ ξ ∈ D, ‖F (rToC x) ξ‖ ≤ M)
    {ξ₀ : CVec d} (hξ₀ : ξ₀ ∈ D) :
    ∃ (ρ' r' : ℝ) (F_ext : CVec k → CVec d → ℂ),
      0 < ρ' ∧ ρ' ≤ ρ_u ∧ 0 < r' ∧ openPolydisc ξ₀ r' ⊆ D ∧
      DifferentiableOn ℂ (Function.uncurry F_ext)
        ({u : CVec k | l2NormC (u - rToC u₀) < ρ'} ×ˢ openPolydisc ξ₀ r') ∧
      ∀ x : RVec k, l2NormR (x - u₀) < ρ' →
        ∀ ξ ∈ openPolydisc ξ₀ r', F_ext (rToC x) ξ = F (rToC x) ξ :=
  lemma_4_1_cross_lemma hρ_u hD_open hD_conn hr₀ hD0_sub hM F
    hF_joint hF_bdd_joint hF_real_holo hF_real_bdd hξ₀

/-- **Corollary 4.2(i) (`cr:mono`, Strict monotonicity in `h`, version 1 of the paper).**
Assumes `d ≥ 2`, `ext : ExternalIsingInputs d` (as in `theorem_1_1`), `β > 0`, and
`s ∈ unitSphere d`. Concludes that `h ↦ τ_{β, h}(s)` is strictly increasing on `(0, ∞)` and
strictly decreasing on `(-∞, 0)`. -/
theorem corollary_4_2_i {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {β : ℝ} (hβ : 0 < β) {s : RVec d} (hs : s ∈ unitSphere d) :
    StrictMonoOn (fun h : ℝ => tau d (β, h) s) (Set.Ioi 0) ∧
    StrictAntiOn (fun h : ℝ => tau d (β, h) s) (Set.Iio 0) :=
  cor_4_2_i_strict_monotone_field hd ext hβ hs

/-- **Corollary 4.2(ii) (`cr:mono`, Strict monotonicity in `β` at zero field).** -/
theorem corollary_4_2_ii {d : ℕ} (hd : 2 ≤ d) (zf : ZeroFieldExternalInputs d)
    {s : RVec d} (hs : s ∈ unitSphere d) :
    StrictAntiOn (fun β : ℝ => tau d (β, 0) s) (Set.Ioo 0 zf.beta_c) :=
  cor_4_2_ii_strict_monotone_beta hd zf hs

end IsingAnalyticMass.Paper
