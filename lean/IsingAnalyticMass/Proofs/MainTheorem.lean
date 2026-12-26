-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core
public import IsingAnalyticMass.External.AnalyticImplicit
public import IsingAnalyticMass.External.GriffithsHurstSherman
public import IsingAnalyticMass.External.IsingCorrelation
public import IsingAnalyticMass.Proofs.ComplexPair
public import IsingAnalyticMass.Proofs.AnalyticContinuation
public import IsingAnalyticMass.Proofs.CrossLemma

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

/-!
# Theorem 1.1 (`thm:main`) and Corollary 4.2 (`cr:mono`)

Proves:
- **Theorem 1.1**: `(β, h, s) ↦ τ_{β, h}(s)` is jointly real analytic on
  `{(β, h) ∈ (0, ∞) × ℝ : h ≠ 0} × S^{d-1}` (in fact `AnalyticAt ℝ` on `ℝ² × ℝ^d` at every
  point `(u₀, s₀) ∈ 𝒰 × S^{d-1}`).
- **Corollary 4.2(i)**: For every `β > 0` and `s ∈ S^{d-1}`, `h ↦ τ_{β, h}(s)` is strictly
  increasing on `(0, ∞)` and strictly decreasing on `(-∞, 0)`.
- **Corollary 4.2(ii)**: For every `s ∈ S^{d-1}`, `β ↦ τ_{β, 0}(s)` is strictly decreasing
  on `(0, β_c)`.
-/

namespace IsingAnalyticMass

open Filter Topology ProbabilityTheory Set
open scoped BigOperators

/-! ### Part 1: Polar body support-function duality and elementary helpers -/

private lemma dotR_comm {d : ℕ} (x y : RVec d) : dotR x y = dotR y x := by
  unfold dotR; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma dotR_add_left {d : ℕ} (x y z : RVec d) : dotR (x + y) z = dotR x z + dotR y z := by
  unfold dotR; simp_rw [Pi.add_apply, add_mul]; exact Finset.sum_add_distrib

private lemma dotR_add_right {d : ℕ} (x y z : RVec d) : dotR x (y + z) = dotR x y + dotR x z := by
  unfold dotR; simp_rw [Pi.add_apply, mul_add]; exact Finset.sum_add_distrib

private lemma dotR_sub_left {d : ℕ} (x y z : RVec d) : dotR (x - y) z = dotR x z - dotR y z := by
  unfold dotR; simp_rw [Pi.sub_apply, sub_mul]; rw [Finset.sum_sub_distrib]

private lemma dotR_sub_right {d : ℕ} (x y z : RVec d) : dotR x (y - z) = dotR x y - dotR x z := by
  unfold dotR; simp_rw [Pi.sub_apply, mul_sub]; rw [Finset.sum_sub_distrib]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  refine div_pos ?_ (Real.cosh_pos x)
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
  have h2 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · exact (tanh_pos_of_pos hpos).le

private lemma dotR_smul_left {d : ℕ} (c : ℝ) (x y : RVec d) : dotR (c • x) y = c * dotR x y := by
  unfold dotR; simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc]; exact (Finset.mul_sum _ _ _).symm

private lemma dotR_smul_right {d : ℕ} (c : ℝ) (x y : RVec d) : dotR x (c • y) = c * dotR x y := by
  rw [dotR_comm, dotR_smul_left, dotR_comm]

private lemma unitSphere_ne_zero {d : ℕ} {s : RVec d} (hs : s ∈ unitSphere d) : s ≠ 0 := by
  intro h0
  subst h0
  have : (0 : ℝ) = 1 := by simpa [unitSphere] using hs
  norm_num at this

private lemma l2NormR_unitSphere {d : ℕ} {s : RVec d} (hs : s ∈ unitSphere d) : l2NormR s = 1 := by
  unfold l2NormR; rw [hs, Real.sqrt_one]

private lemma l1NormR_ge_l2NormR {d : ℕ} (x : RVec d) : l2NormR x ≤ l1NormR x := by
  unfold l2NormR l1NormR
  rw [Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have h1 : ∑ i : Fin d, (x i) ^ 2 = ∑ i : Fin d, |x i| ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq_abs _).symm
  rw [h1, sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j : Fin d => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    (abs_nonneg _)

/-- Every norm `τ_u` is attained as the support function of its polar body `W_u`:
for every `x ∈ ℝ^d`, there exists `ξ ∈ W_u` with `ξ · x = τ_u(x)`. If `x ≠ 0`, then `ξ ∈ ∂W_u`. -/
lemma polarBody_support_exists {d : ℕ} (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) (x : RVec d) :
    ∃ ξ ∈ polarBody d u, dotR ξ x = tau d u x ∧ (x ≠ 0 → ξ ∈ frontier (polarBody d u)) := by
  obtain ⟨hnn, hzero, hhom, htri⟩ := ext.ott_thm12_tau_norm u hu
  -- Define linear functional f₀ on ℝ • x sending t • x ↦ t * tau d u x
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨0, fun y => by simp [dotR, hnn y], ?_, fun h => absurd rfl h⟩
    have h0 : tau d u 0 = 0 := (hzero 0).mpr rfl
    simp [dotR, h0]
  · let S : Submodule ℝ (RVec d) := Submodule.span ℝ {x}
    have hcoeff : ∀ y ∈ S, ∃! t : ℝ, t • x = y := by
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨t, rfl⟩
      refine ⟨t, rfl, fun t' ht' => ?_⟩
      have hsub : (t' - t) • x = 0 := by rw [sub_smul, ht', sub_self]
      rcases smul_eq_zero.mp hsub with h | h
      · linarith
      · exact absurd h hx0
    let f₀ : RVec d →ₗ.[ℝ] ℝ :=
      { domain := S
        toFun :=
          { toFun := fun y => (Classical.choose (hcoeff y.1 y.2)) * tau d u x
            map_add' := fun y₁ y₂ => by
              have h1 : Classical.choose (hcoeff y₁.1 y₁.2) • x = y₁.1 :=
                (Classical.choose_spec (hcoeff y₁.1 y₁.2)).1
              have h2 : Classical.choose (hcoeff y₂.1 y₂.2) • x = y₂.1 :=
                (Classical.choose_spec (hcoeff y₂.1 y₂.2)).1
              have hsum : (Classical.choose (hcoeff y₁.1 y₁.2) + Classical.choose (hcoeff y₂.1 y₂.2)) • x =
                  (y₁ + y₂).1 := by
                rw [add_smul, h1, h2]; rfl
              have h12 := (Classical.choose_spec (hcoeff (y₁ + y₂).1 (y₁ + y₂).2)).2 _ hsum
              rw [← h12]; ring
            map_smul' := fun c y => by
              have h1 : Classical.choose (hcoeff y.1 y.2) • x = y.1 :=
                (Classical.choose_spec (hcoeff y.1 y.2)).1
              have hsm : (c * Classical.choose (hcoeff y.1 y.2)) • x = (c • y).1 := by
                rw [mul_smul, h1]; rfl
              have hc := (Classical.choose_spec (hcoeff (c • y).1 (c • y).2)).2 _ hsm
              simp only [RingHom.id_apply, smul_eq_mul]
              rw [← hc]; ring } }
    have hf₀_le : ∀ y : f₀.domain, f₀ y ≤ tau d u y.1 := by
      intro y
      have hy_eq : (Classical.choose (hcoeff y.1 y.2)) • x = y.1 :=
        (Classical.choose_spec (hcoeff y.1 y.2)).1
      change (Classical.choose (hcoeff y.1 y.2)) * tau d u x ≤ tau d u y.1
      conv_rhs => rw [← hy_eq]
      rw [hhom]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (hnn x)
    obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f₀ (tau d u)
      (fun c hc y => by rw [hhom, abs_of_pos hc]) htri hf₀_le
    let ξ : RVec d := fun i => g (Pi.single i 1)
    have hdot_eq : ∀ y : RVec d, dotR ξ y = g y := by
      intro y
      have hy : y = ∑ i : Fin d, y i • Pi.single i (1 : ℝ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy, map_sum]
      unfold dotR
      refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have hξ_mem : ξ ∈ polarBody d u := fun y => (hdot_eq y).trans_le (hg_le y)
    have hξ_x : dotR ξ x = tau d u x := by
      rw [hdot_eq]
      have hxS : x ∈ S := Submodule.subset_span (Set.mem_singleton x)
      have h1 := hg_ext ⟨x, hxS⟩
      have hc1 : Classical.choose (hcoeff x hxS) = 1 :=
        ((Classical.choose_spec (hcoeff x hxS)).2 1 (one_smul ℝ x)).symm
      simpa [f₀, hc1] using h1
    refine ⟨ξ, hξ_mem, hξ_x, fun _ => ?_⟩
    -- Show ξ ∈ frontier (polarBody d u) = closure (polarBody d u) \ interior (polarBody d u)
    have hclosed : IsClosed (polarBody d u) := by
      have heq : polarBody d u = ⋂ y : RVec d, {ζ : RVec d | dotR ζ y ≤ tau d u y} := by
        ext ζ; simp [polarBody]
      rw [heq]
      refine isClosed_iInter fun y => isClosed_le ?_ continuous_const
      unfold dotR
      fun_prop
    rw [frontier, hclosed.closure_eq]
    refine ⟨hξ_mem, fun hint => ?_⟩
    obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ξ hint
    have htau_pos : 0 < tau d u x :=
      lt_of_le_of_ne (hnn x) (fun h => hx0 ((hzero x).mp h.symm))
    have hξ_ne : ξ ≠ 0 := by
      intro h0; rw [h0] at hξ_x; simp [dotR] at hξ_x; linarith
    have hξ_norm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ_ne
    let δ : ℝ := ε / (2 * ‖ξ‖)
    have hδ0 : 0 < δ := by positivity
    have hmem_ball : (1 + δ) • ξ ∈ Metric.ball ξ ε := by
      rw [Metric.mem_ball, dist_eq_norm, show (1 + δ) • ξ - ξ = δ • ξ by rw [add_smul, one_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
      dsimp [δ]; field_simp [hξ_norm_pos.ne']; linarith
    have hmem_W : (1 + δ) • ξ ∈ polarBody d u := interior_subset (hball hmem_ball)
    have hle := hmem_W x
    rw [dotR_smul_left, hξ_x] at hle
    nlinarith

/-- Generic finite-volume diagonal spin-covariance lower bound `⟨σ_{v0}; σ_{v0}⟩ ≥ 1 - (tanh M)^2`
when the local effective field at `v0` is bounded in absolute value by `M`. -/
private lemma isingSpinCov_diag_ge_one_sub_tanh_sq {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (hJ_sym : ∀ x y : V, J x y = J y x) (hJ_diag : ∀ x : V, J x x = 0)
    (h_ext M : ℝ) (v0 : V) (hM_nn : 0 ≤ M)
    (hJ_bound : |h_ext| + ∑ y ∈ Finset.univ.erase v0, |J v0 y| ≤ M) :
    1 - (Real.tanh M) ^ 2 ≤ isingSpinCov 1 J (fun _ => h_ext) {v0} {v0} := by
  have htanh_nn : 0 ≤ Real.tanh M := tanh_nonneg_of_nonneg hM_nn
  have hcov_eq : isingSpinCov 1 J (fun _ => h_ext) {v0} {v0} =
      1 - (isingExpect 1 J (fun _ => h_ext) (isingSpinProd {v0})) ^ 2 := by
    rw [isingSpinCov_def]
    have hsq1 : (fun ω : V → Bool => isingSpinProd {v0} ω * isingSpinProd {v0} ω) = fun _ => 1 := by
      funext ω; simp only [isingSpinProd_def, Finset.prod_singleton, isingSpin]; cases ω v0 <;> norm_num
    have hexp1 : isingExpect 1 J (fun _ => h_ext) (fun _ => 1) = 1 := by
      rw [isingExpect_eq_sum, isingPartition_def]; simp only [mul_one]
      exact div_self (isingPartition_pos 1 J (fun _ => h_ext)).ne'
    rw [hsq1, hexp1, sq]
  rw [hcov_eq]
  have hmag_le : |isingExpect 1 J (fun _ => h_ext) (isingSpinProd {v0})| ≤ Real.tanh M := by
    let V' : Finset V := Finset.univ.erase v0
    let split : (V → Bool) ≃ Bool × (V' → Bool) :=
      { toFun := fun ω => (ω v0, fun y => ω y.1)
        invFun := fun p y => if hy : y = v0 then p.1 else p.2 ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩
        left_inv := fun ω => by funext y; dsimp; by_cases hy : y = v0 <;> simp [hy]
        right_inv := fun ⟨b, f⟩ =>
          Prod.ext (by simp) (funext fun y => by simp [(Finset.mem_erase.mp y.2).1]) }
    let hf : (V' → Bool) → ℝ := fun f => h_ext + ∑ y : V', J v0 y.1 * isingSpin (f y)
    let Ef : (V' → Bool) → ℝ := fun f =>
      (1 / 2 : ℝ) * (∑ x : V', ∑ y : V', J x.1 y.1 * isingSpin (f x) * isingSpin (f y)) +
        ∑ x : V', h_ext * isingSpin (f x)
    have hfle : ∀ f : V' → Bool, |hf f| ≤ M := by
      intro f
      calc |hf f| ≤ |h_ext| + |∑ y : V', J v0 y.1 * isingSpin (f y)| := abs_add_le _ _
        _ ≤ |h_ext| + ∑ y : V', |J v0 y.1 * isingSpin (f y)| :=
            add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
        _ = |h_ext| + ∑ y : V', |J v0 y.1| := by
            congr 1; refine Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_isingSpin, mul_one]
        _ = |h_ext| + ∑ y ∈ V', |J v0 y| := by
            congr 1; exact Finset.sum_coe_sort V' (fun y => |J v0 y|)
        _ ≤ M := hJ_bound
    have hfeq : ∀ (f : V' → Bool) (b : Bool),
        isingBoltzmannWeight 1 J (fun _ => h_ext) (split.symm (b, f)) =
          Real.exp (Ef f) * Real.exp (hf f * isingSpin b) := by
      intro f b
      rw [isingBoltzmannWeight_def, ← Real.exp_add]; congr 1
      rw [neg_one_mul, isingHamiltonian_def]
      let ω := split.symm (b, f)
      have hω0 : ω v0 = b := by simp [ω, split]
      have hω' : ∀ y : V', ω y.1 = f y := fun y => by simp [ω, split, (Finset.mem_erase.mp y.2).1]
      have hsum_field : ∑ x : V, h_ext * isingSpin (ω x) =
          h_ext * isingSpin b + ∑ x : V', h_ext * isingSpin (f x) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0), hω0]
        congr 1; rw [← Finset.sum_attach V' (fun x => h_ext * isingSpin (ω x))]
        exact Finset.sum_congr rfl fun x _ => by rw [hω' x]
      have hsum_pair : ∑ x : V, ∑ y : V, J x y * isingSpin (ω x) * isingSpin (ω y) =
          2 * (∑ y : V', J v0 y.1 * isingSpin (f y)) * isingSpin b +
          ∑ x : V', ∑ y : V', J x.1 y.1 * isingSpin (f x) * isingSpin (f y) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
        have hrow0 : ∑ y : V, J v0 y * isingSpin (ω v0) * isingSpin (ω y) =
            (∑ y : V', J v0 y.1 * isingSpin (f y)) * isingSpin b := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0), hJ_diag v0, zero_mul, zero_mul, zero_add,
            hω0, Finset.sum_mul, ← Finset.sum_attach V' (fun y => J v0 y * isingSpin b * isingSpin (ω y))]
          refine Finset.sum_congr rfl fun y _ => by rw [hω' y]; ring
        have hrest : ∑ x ∈ V', ∑ y : V, J x y * isingSpin (ω x) * isingSpin (ω y) =
            (∑ y : V', J v0 y.1 * isingSpin (f y)) * isingSpin b +
            ∑ x : V', ∑ y : V', J x.1 y.1 * isingSpin (f x) * isingSpin (f y) := by
          have hinner : ∀ x ∈ V', ∑ y : V, J x y * isingSpin (ω x) * isingSpin (ω y) =
              J v0 x * isingSpin (ω x) * isingSpin b + ∑ y ∈ V', J x y * isingSpin (ω x) * isingSpin (ω y) := by
            intro x _
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0), hω0, hJ_sym x v0]
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.sum_mul, ← Finset.sum_attach V' (fun x => J v0 x * isingSpin (ω x) * isingSpin b)]
            exact Finset.sum_congr rfl fun x _ => by rw [hω' x]
          · rw [← Finset.sum_attach V' (fun x => ∑ y ∈ V', J x y * isingSpin (ω x) * isingSpin (ω y))]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_attach V' (fun y => J x.1 y * isingSpin (ω x.1) * isingSpin (ω y))]
            exact Finset.sum_congr rfl fun y _ => by rw [hω' x, hω' y]
        rw [hrow0, hrest]; ring
      rw [hsum_pair, hsum_field]; dsimp [Ef, hf]; ring
    rw [isingExpect_eq_sum, abs_div, abs_of_pos (isingPartition_pos _ _ _),
      div_le_iff₀ (isingPartition_pos _ _ _)]
    have heq_univ : @Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)) = Finset.univ :=
      congrArg (@Finset.univ (V → Bool)) (Subsingleton.elim _ _)
    rw [isingPartition_def, heq_univ]
    have hnum_rw : ∑ ω : V → Bool, isingBoltzmannWeight 1 J (fun _ => h_ext) ω * isingSpinProd {v0} ω =
        ∑ f : V' → Bool, Real.exp (Ef f) * (2 * Real.sinh (hf f)) := by
      rw [← Fintype.sum_equiv split.symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fintype.sum_bool, hfeq f true, hfeq f false]
      have hs1 : isingSpinProd {v0} (split.symm (true, f)) = 1 := by simp [isingSpinProd_def, split, isingSpin]
      have hs2 : isingSpinProd {v0} (split.symm (false, f)) = -1 := by simp [isingSpinProd_def, split, isingSpin]
      rw [hs1, hs2]; simp only [isingSpin, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg, Real.sinh_eq]; ring
    have hden_rw : ∑ ω : V → Bool, isingBoltzmannWeight 1 J (fun _ => h_ext) ω =
        ∑ f : V' → Bool, Real.exp (Ef f) * (2 * Real.cosh (hf f)) := by
      rw [← Fintype.sum_equiv split.symm _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Fintype.sum_bool, hfeq f true, hfeq f false]
      simp only [isingSpin, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg, Real.cosh_eq]; ring
    rw [hnum_rw, hden_rw, Finset.mul_sum]
    calc |∑ f : V' → Bool, Real.exp (Ef f) * (2 * Real.sinh (hf f))|
        ≤ ∑ f : V' → Bool, |Real.exp (Ef f) * (2 * Real.sinh (hf f))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ f : V' → Bool, Real.tanh M * (Real.exp (Ef f) * (2 * Real.cosh (hf f))) := by
          refine Finset.sum_le_sum fun f _ => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hsinh_le : |Real.sinh (hf f)| ≤ Real.tanh M * Real.cosh (hf f) := by
            rw [← div_le_iff₀ (Real.cosh_pos _), ← abs_of_pos (Real.cosh_pos (hf f)), ← abs_div,
              ← Real.tanh_eq_sinh_div_cosh]
            have hmono : ∀ a b : ℝ, a ≤ b → Real.tanh a ≤ Real.tanh b := by
              intro a b hab
              rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
                div_le_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
              rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
              have h1 : Real.exp (a - b) ≤ Real.exp (b - a) := Real.exp_le_exp.mpr (by linarith)
              have hid : (Real.exp a - Real.exp (-a)) * (Real.exp b + Real.exp (-b)) -
                  (Real.exp b - Real.exp (-b)) * (Real.exp a + Real.exp (-a)) =
                  2 * (Real.exp (a - b) - Real.exp (b - a)) := by
                rw [Real.exp_sub, Real.exp_sub, Real.exp_neg, Real.exp_neg]
                field_simp [(Real.exp_pos a).ne', (Real.exp_pos b).ne']; ring
              linarith
            rw [abs_le]
            have hodd : Real.tanh (-M) = -Real.tanh M := by
              rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]
            exact ⟨hodd ▸ hmono (-M) (hf f) (abs_le.mp (hfle f)).1, hmono (hf f) M (abs_le.mp (hfle f)).2⟩
          nlinarith [Real.exp_pos (Ef f)]
  have hsq_le : (isingExpect 1 J (fun _ => h_ext) (isingSpinProd {v0})) ^ 2 ≤ (Real.tanh M) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (isingExpect 1 J (fun _ => h_ext) (isingSpinProd {v0})), htanh_nn]
  linarith

/-- Uniform positive lower bound on `G_box d n u 0` (hence `G_inf d u 0 > 0`) for any `u ∈ 𝒰`. -/
lemma G_inf_zero_pos {d : ℕ} (ext : ExternalIsingInputs d) {u : ℝ × ℝ}
    (hu : u ∈ nonzeroFieldDomain) :
    0 < G_inf d u 0 := by
  let M : ℝ := 2 * (d : ℝ) * u.1 + |u.2|
  have hM_nn : 0 ≤ M := by have := hu.1; positivity
  let c₀ : ℝ := 1 - (Real.tanh M) ^ 2
  have htanh_lt1 : Real.tanh M < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos M), Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-M)]
  have htanh_nn : 0 ≤ Real.tanh M := tanh_nonneg_of_nonneg hM_nn
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; nlinarith
  obtain ⟨L, hL⟩ := ext.lml_tendsto_G u hu 0
  rw [show G_inf d u 0 = L from hL.limUnder_eq]
  refine lt_of_lt_of_le hc₀_pos (ge_of_tendsto hL (Eventually.of_forall fun n => ?_))
  have h0_mem : (0 : ZLat d) ∈ box d n := by
    unfold box; rw [Fintype.mem_piFinset]; intro i; simp
  dsimp only [G_box]; rw [dif_pos ⟨h0_mem, h0_mem⟩]
  let V := box d n
  let v0 : V := ⟨0, h0_mem⟩
  let J := u.1 • nnAdj V
  refine isingSpinCov_diag_ge_one_sub_tanh_sq J ?_ ?_ u.2 M v0 hM_nn ?_
  · intro x y
    simp only [J, Matrix.smul_apply, nnAdj, smul_eq_mul]
    have hsym : isNearestNeighbor x.1 y.1 ↔ isNearestNeighbor y.1 x.1 :=
      ⟨isNearestNeighbor_symm, isNearestNeighbor_symm⟩
    by_cases h : isNearestNeighbor x.1 y.1
    · rw [if_pos h, if_pos (hsym.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hsym.mpr h'))]
  · intro x; simp [J, nnAdj, isNearestNeighbor_irrefl]
  · have hsub : (inducedNN V).neighborFinset v0 ⊆ Finset.univ.erase v0 := fun y hy =>
      Finset.mem_erase.mpr ⟨((inducedNN V).ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).symm, Finset.mem_univ y⟩
    have h2 : ∑ y ∈ Finset.univ.erase v0, |J v0 y| = ∑ y ∈ (inducedNN V).neighborFinset v0, u.1 := by
      rw [← Finset.sum_subset hsub (fun y _ hy => by
        have hnadj : ¬ isNearestNeighbor v0.1 y.1 := fun hnn =>
          hy ((SimpleGraph.mem_neighborFinset _ _ _).mpr hnn)
        simp [J, nnAdj, hnadj])]
      refine Finset.sum_congr rfl fun y hy => by
        have hnn : isNearestNeighbor v0.1 y.1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
        simp [J, nnAdj, hnn, abs_of_pos hu.1]
    rw [h2, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have hdeg : ((inducedNN V).degree v0 : ℝ) * u.1 ≤ 2 * (d : ℝ) * u.1 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast degree_inducedNN_le V v0) hu.1.le
    dsimp [M]; linarith

/-- `0` lies in the interior of the polar body `polarBody d u` for every `u ∈ nonzeroFieldDomain`. -/
private lemma zero_mem_interior_polarBody {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) :
    (0 : RVec d) ∈ interior (polarBody d u) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hnn, hzero, hhom, htri⟩ := ext.ott_thm12_tau_norm u hu
  have htau_cont : Continuous (tau d u) := by
    let basis : Fin d → RVec d := fun i j => if j = i then 1 else 0
    let C_b : ℝ := ∑ i : Fin d, tau d u (basis i)
    have hCnn : 0 ≤ C_b := Finset.sum_nonneg fun i _ => hnn _
    have hbound : ∀ z : RVec d, tau d u z ≤ C_b * ‖z‖ := by
      intro z
      have hz : z = ∑ i : Fin d, z i • basis i := by
        funext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp [basis]
        · intro i _ hij; simp [basis, hij.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hsum_tri : ∀ S : Finset (Fin d), tau d u (∑ i ∈ S, z i • basis i) ≤
          ∑ i ∈ S, |z i| * tau d u (basis i) := by
        intro S; induction S using Finset.induction_on with
        | empty => simp [(hzero 0).mpr rfl]
        | @insert i S hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          exact (htri _ _).trans (add_le_add (by rw [hhom]) ih)
      calc tau d u z = tau d u (∑ i : Fin d, z i • basis i) := by rw [← hz]
        _ ≤ ∑ i : Fin d, |z i| * tau d u (basis i) := hsum_tri Finset.univ
        _ ≤ ∑ i : Fin d, ‖z‖ * tau d u (basis i) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (hnn _)
        _ = C_b * ‖z‖ := by rw [← Finset.mul_sum, mul_comm]
    have hlip : ∀ x y : RVec d, |tau d u x - tau d u y| ≤ C_b * ‖x - y‖ := by
      intro x y; rw [abs_le]
      have h1 : tau d u x ≤ tau d u y + tau d u (x - y) := by simpa [add_sub_cancel] using htri y (x - y)
      have h2 : tau d u y ≤ tau d u x + tau d u (y - x) := by simpa [add_sub_cancel] using htri x (y - x)
      have hsym : tau d u (y - x) = tau d u (x - y) := by
        have : y - x = (-1 : ℝ) • (x - y) := by ext i; simp
        rw [this, hhom]; norm_num
      exact ⟨by linarith [hbound (x - y)], by linarith [hbound (x - y)]⟩
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (C_b + 1), div_pos hε (by linarith), fun y hy => ?_⟩
    rw [Real.dist_eq]
    have h1 := hlip y x; rw [← dist_eq_norm] at h1
    have h2 : dist y x * (C_b + 1) < ε := (lt_div_iff₀ (by linarith)).mp hy
    nlinarith [dist_nonneg (x := y) (y := x)]
  have hcomp_sph : IsCompact (Metric.sphere (0 : RVec d) 1) := isCompact_sphere 0 1
  have hsph_ne : (Metric.sphere (0 : RVec d) 1).Nonempty := by
    let e0 : RVec d := fun j => if j = ⟨0, by omega⟩ then 1 else 0
    refine ⟨e0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j; dsimp [e0]; split_ifs <;> simp
    · have h0 := norm_le_pi_norm e0 ⟨0, by omega⟩
      simpa [e0] using h0
  obtain ⟨x_min, hx_min_sph, hx_min_le⟩ := hcomp_sph.exists_isMinOn hsph_ne htau_cont.continuousOn
  have hx_min_ne : x_min ≠ 0 := by
    intro h0; rw [h0, Metric.mem_sphere, dist_self] at hx_min_sph; norm_num at hx_min_sph
  have hc_pos : 0 < tau d u x_min := lt_of_le_of_ne (hnn x_min) (fun h => hx_min_ne ((hzero _).mp h.symm))
  let c_ball : ℝ := tau d u x_min / (d : ℝ)
  have hcb_pos : 0 < c_ball := div_pos hc_pos hd_pos
  rw [mem_interior]
  refine ⟨Metric.ball 0 c_ball, fun ζ hζ y => ?_, Metric.isOpen_ball, Metric.mem_ball_self hcb_pos⟩
  by_cases hy0 : y = 0
  · subst hy0; simp [dotR, hnn]
  · have hyn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_sph : (‖y‖⁻¹ • y) ∈ Metric.sphere (0 : RVec d) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn_pos.ne']
    have htau_y : tau d u x_min * ‖y‖ ≤ tau d u y := by
      have h1 : tau d u x_min ≤ tau d u (‖y‖⁻¹ • y) := hx_min_le hy_sph
      rw [hhom, abs_of_pos (inv_pos.mpr hyn_pos)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 hyn_pos.le
      rw [mul_comm (‖y‖⁻¹), mul_assoc, inv_mul_cancel₀ hyn_pos.ne', mul_one] at h2
      exact h2
    have hdot_le : dotR ζ y ≤ (d : ℝ) * ‖ζ‖ * ‖y‖ := by
      unfold dotR
      have hterm : ∀ i : Fin d, ζ i * y i ≤ ‖ζ‖ * ‖y‖ := fun i =>
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_mul (norm_le_pi_norm ζ i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _))
      calc ∑ i : Fin d, ζ i * y i
          ≤ ∑ _i : Fin d, (‖ζ‖ * ‖y‖) := Finset.sum_le_sum fun i _ => hterm i
        _ = (d : ℝ) * ‖ζ‖ * ‖y‖ := by simp [mul_assoc]
    have hζ_lt : ‖ζ‖ < c_ball := by simpa [Metric.mem_ball] using hζ
    have h1 : (d : ℝ) * ‖ζ‖ ≤ tau d u x_min := by
      dsimp [c_ball] at hζ_lt; linarith [(lt_div_iff₀ hd_pos).mp hζ_lt]
    exact hdot_le.trans ((mul_le_mul_of_nonneg_right h1 hyn_pos.le).trans htau_y)

/-! ### Part 2: Theorem 1.1 (`thm_1_1_joint_real_analyticity`) -/

/-- Summability of `∏ i, exp(-α * |x i|)` over `ZLat d` for `α > 0`. -/
private lemma summable_prod_exp_neg_natAbs : ∀ (m : ℕ) {α : ℝ}, 0 < α →
    Summable (fun x : ZLat m => ∏ i : Fin m, Real.exp (-α * ((x i).natAbs : ℝ)))
  | 0, _, _ => (hasSum_fintype _).summable
  | m + 1, α, hα => by
    have h1D : Summable (fun k : ℤ => Real.exp (-α * (k.natAbs : ℝ))) := by
      let q : ℝ := Real.exp (-α)
      have hq0 : 0 ≤ q := (Real.exp_pos _).le
      have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hnat : Summable (fun n : ℕ => Real.exp (-α * (n : ℝ))) := by
        have : (fun n : ℕ => Real.exp (-α * (n : ℝ))) = fun n : ℕ => q ^ n := by
          funext n; dsimp [q]; rw [← Real.exp_natCast_mul]; congr 1; ring
        rw [this]; exact summable_geometric_of_lt_one hq0 hq1
      have hpos_part : Summable (fun n : ℕ => Real.exp (-α * ((n : ℤ).natAbs : ℝ))) := by simpa using hnat
      have hneg_part : Summable (fun n : ℕ => Real.exp (-α * ((-(n + 1 : ℤ)).natAbs : ℝ))) := by
        have h1 : (fun n : ℕ => Real.exp (-α * ((-(n + 1 : ℤ)).natAbs : ℝ))) =
            fun n : ℕ => Real.exp (-α * ((n + 1 : ℕ) : ℝ)) := by
          funext n
          have hna : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
          rw [hna]
        rw [h1]; exact hnat.comp_injective Nat.succ_injective
      refine summable_of_sum_le (c := (∑' n : ℕ, Real.exp (-α * ((n : ℤ).natAbs : ℝ))) +
          (∑' n : ℕ, Real.exp (-α * ((-(n + 1 : ℤ)).natAbs : ℝ))))
        (fun _ => (Real.exp_pos _).le) fun s => ?_
      let s_pos : Finset ℤ := s.filter (fun k : ℤ => 0 ≤ k)
      let s_neg : Finset ℤ := s.filter (fun k : ℤ => k < 0)
      have hsplit : ∑ k ∈ s, Real.exp (-α * (k.natAbs : ℝ)) =
          (∑ k ∈ s_pos, Real.exp (-α * (k.natAbs : ℝ))) + (∑ k ∈ s_neg, Real.exp (-α * (k.natAbs : ℝ))) := by
        rw [← Finset.sum_union]
        · congr 1; ext k; simp only [s_pos, s_neg, Finset.mem_union, Finset.mem_filter]
          by_cases hk : k ∈ s <;> simp [hk, le_or_gt]
        · rw [Finset.disjoint_left]; intro k h1 h2
          simp only [s_pos, s_neg, Finset.mem_filter] at h1 h2; omega
      rw [hsplit]
      refine add_le_add ?_ ?_
      · let t1 : Finset ℕ := s_pos.image Int.toNat
        have heq1 : ∑ k ∈ s_pos, Real.exp (-α * (k.natAbs : ℝ)) =
            ∑ n ∈ t1, Real.exp (-α * ((n : ℤ).natAbs : ℝ)) := by
          refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_image_of_mem _ hk
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            omega
          · intro n hn; rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
          · intro k hk
            have h1 := (Finset.mem_filter.mp hk).2
            have hint : ((k.toNat : ℤ)) = k := by omega
            rw [hint]
        rw [heq1]; exact hpos_part.sum_le_tsum t1 (fun _ _ => (Real.exp_pos _).le)
      · let t2 : Finset ℕ := s_neg.image (fun k : ℤ => (-k - 1).toNat)
        have heq2 : ∑ k ∈ s_neg, Real.exp (-α * (k.natAbs : ℝ)) =
            ∑ n ∈ t2, Real.exp (-α * ((-(n + 1 : ℤ)).natAbs : ℝ)) := by
          refine Finset.sum_bij (fun k _ => (-k - 1).toNat) ?_ ?_ ?_ ?_
          · intro k hk; exact Finset.mem_image_of_mem _ hk
          · intro k₁ hk₁ k₂ hk₂ heq
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            omega
          · intro n hn; rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
          · intro k hk
            have h1 := (Finset.mem_filter.mp hk).2
            have hint : -(((-k - 1).toNat : ℤ) + 1) = k := by omega
            rw [hint]
        rw [heq2]; exact hneg_part.sum_le_tsum t2 (fun _ _ => (Real.exp_pos _).le)
    have ih := summable_prod_exp_neg_natAbs m hα
    let e : ZLat (m + 1) ≃ ℤ × ZLat m :=
      { toFun := fun x => (x 0, Fin.tail x)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun x => by funext j; refine Fin.cases (by simp) (fun i => by simp [Fin.tail]) j
        right_inv := fun ⟨k, y⟩ => by ext <;> simp }
    have hmul : Summable (fun p : ℤ × ZLat m =>
        Real.exp (-α * (p.1.natAbs : ℝ)) * ∏ i : Fin m, Real.exp (-α * ((p.2 i).natAbs : ℝ))) :=
      h1D.mul_of_nonneg ih (fun _ => (Real.exp_pos _).le)
        (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    exact (e.summable_iff.mpr hmul).congr fun x => by
      rw [Fin.prod_univ_succ]; rfl

/-- Summability of `exp(-ν * l2NormR (zToR x))` over `x : ZLat d` for `ν > 0`. -/
private lemma summable_exp_neg_l2NormZ {d : ℕ} {ν : ℝ} (hν : 0 < ν) :
    Summable (fun x : ZLat d => Real.exp (-ν * l2NormR (zToR x))) := by
  by_cases hd0 : d = 0
  · subst hd0; exact (hasSum_fintype _).summable
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  let α : ℝ := ν / Real.sqrt (d : ℝ)
  have hα_pos : 0 < α := div_pos hν (Real.sqrt_pos.mpr hd_pos)
  have hprod := summable_prod_exp_neg_natAbs d hα_pos
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun x => ?_) hprod
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hcs : (∑ i : Fin d, |(x i : ℝ)|) ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, (x i : ℝ) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) (fun i : Fin d => |(x i : ℝ)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq_abs] at h
    exact h
  have hsqrt_le : (∑ i : Fin d, ((x i).natAbs : ℝ)) ≤ Real.sqrt (d : ℝ) * l2NormR (zToR x) := by
    have heq : ∑ i : Fin d, ((x i).natAbs : ℝ) = ∑ i : Fin d, |(x i : ℝ)| :=
      Finset.sum_congr rfl fun i _ => by simp
    rw [heq, l2NormR, ← Real.sqrt_mul hd_pos.le]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum_neg : ∑ i : Fin d, -α * ((x i).natAbs : ℝ) = -α * ∑ i : Fin d, ((x i).natAbs : ℝ) :=
    (Finset.mul_sum _ _ _).symm
  rw [hsum_neg]
  have h1 : α * (Real.sqrt (d : ℝ) * l2NormR (zToR x)) = ν * l2NormR (zToR x) := by
    dsimp [α]; field_simp [(Real.sqrt_pos.mpr hd_pos).ne']
  nlinarith [hα_pos]

/-- Construct a continuous multilinear monomial map `v ↦ ∏ k : Fin N, v k (idx k)` of norm `≤ 1`. -/
private noncomputable def multilinearCoordProd {m N : ℕ} (idx : Fin N → Fin m) :
    ContinuousMultilinearMap ℂ (fun _ : Fin N => CVec m) ℂ :=
  ContinuousMultilinearMap.mkPiAlgebraFin ℂ N ℂ |>.compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (R := ℂ) (idx k))

private lemma norm_multilinearCoordProd_le {m N : ℕ} (idx : Fin N → Fin m) :
    ‖multilinearCoordProd idx‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  simp only [multilinearCoordProd, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, ContinuousLinearMap.proj_apply, one_mul,
    List.prod_ofFn]
  rw [norm_prod]
  have hle : ∀ s : Finset (Fin N), ∏ k ∈ s, ‖v k (idx k)‖ ≤ ∏ k ∈ s, ‖v k‖ := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.prod_insert hk]
      exact mul_le_mul (norm_le_pi_norm (v k) (idx k)) ih
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
  exact hle Finset.univ

/-- Any complex-differentiable bounded function on an open polydisc `openPolydisc a R ⊂ CVec m`
is `AnalyticAt ℂ` at `a`. -/
private lemma analyticAt_of_differentiableOn_openPolydisc {m : ℕ} {g : CVec m → ℂ} {a : CVec m}
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (openPolydisc a R))
    (hbdd : ∀ z ∈ openPolydisc a R, ‖g z‖ ≤ M) :
    AnalyticAt ℂ g a := by
  classical
  let s : ℝ := R / 2
  have hs0 : 0 < s := half_pos hR
  have hsR : s < R := half_lt_self hR
  -- For each multi-index α : Fin m → ℕ with ∑ j, α j = N, pick an assignment idx : Fin N → Fin m
  -- whose fiber over j has cardinality α j
  have hex_idx : ∀ (N : ℕ) (α : Fin m → ℕ), (∑ j : Fin m, α j) = N →
      ∃ idx : Fin N → Fin m, ∀ y : CVec m, (∏ k : Fin N, y (idx k)) = ∏ j : Fin m, (y j) ^ α j := by
    intro N α hsum
    -- Construct Fin (∑ j, α j) ≃ Σ j : Fin m, Fin (α j)
    let e : (Σ j : Fin m, Fin (α j)) ≃ Fin N :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hsum]))
    refine ⟨fun k => (e.symm k).1, fun y => ?_⟩
    calc ∏ k : Fin N, y (e.symm k).1
        = ∏ p : (Σ j : Fin m, Fin (α j)), y p.1 := Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
      _ = ∏ j : Fin m, ∏ _r : Fin (α j), y j := Fintype.prod_sigma _
      _ = ∏ j : Fin m, (y j) ^ α j := by simp
  let idxOf (N : ℕ) (α : {α : Fin m → ℕ // (∑ j : Fin m, α j) = N}) : Fin N → Fin m :=
    Classical.choose (hex_idx N α.1 α.2)
  have hidx_eq (N : ℕ) (α : {α : Fin m → ℕ // (∑ j : Fin m, α j) = N}) (y : CVec m) :
      (∏ k : Fin N, y (idxOf N α k)) = ∏ j : Fin m, (y j) ^ α.1 j :=
    Classical.choose_spec (hex_idx N α.1 α.2) y
  let degSet (N : ℕ) : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun _ : Fin m => Finset.range (N + 1)).filter (fun α => (∑ j : Fin m, α j) = N)
  have hmem_degSet : ∀ N α, α ∈ degSet N ↔ (∑ j : Fin m, α j) = N := by
    intro N α
    simp only [degSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
    intro hsum j
    have hle : α j ≤ ∑ i : Fin m, α i :=
      Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  let p : FormalMultilinearSeries ℂ (CVec m) ℂ := fun N =>
    ∑ α ∈ (degSet N).attach,
      (polydiscCoeff g a s α.1) • multilinearCoordProd (idxOf N ⟨α.1, (hmem_degSet N α.1).mp α.2⟩)
  -- Check radius > 0: on radius s/2, ‖p N‖ * (s/2)^N is bounded!
  let r_ser : ℝ := s / 2
  have hr_ser_pos : 0 < r_ser := half_pos hs0
  have hp_norm : ∀ N : ℕ, ‖p N‖ * r_ser ^ N ≤ M * ((N + 1 : ℝ) ^ m * (1 / 2 : ℝ) ^ N) := by
    intro N
    have hcard : (degSet N).card ≤ (N + 1) ^ m := by
      calc (degSet N).card
          ≤ (Fintype.piFinset fun _ : Fin m => Finset.range (N + 1)).card := Finset.card_filter_le _ _
        _ = (N + 1) ^ m := by simp [Fintype.card_piFinset]
    have hle : ‖p N‖ ≤ ((degSet N).card : ℝ) * (M / s ^ N) := by
      dsimp [p]
      calc ‖∑ α ∈ (degSet N).attach, _‖
          ≤ ∑ α ∈ (degSet N).attach, ‖(polydiscCoeff g a s α.1) •
              multilinearCoordProd (idxOf N ⟨α.1, (hmem_degSet N α.1).mp α.2⟩)‖ := norm_sum_le _ _
        _ ≤ ∑ _α ∈ (degSet N).attach, (M / s ^ N) := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [norm_smul]
            have hc := polydiscCoeff_norm_le hs0 hsR hM hbdd α.1
            rw [(hmem_degSet N α.1).mp α.2] at hc
            have h1 := norm_multilinearCoordProd_le (idxOf N ⟨α.1, (hmem_degSet N α.1).mp α.2⟩)
            exact (mul_le_mul hc h1 (norm_nonneg _) (div_nonneg hM (pow_nonneg hs0.le _))).trans_eq (mul_one _)
        _ = ((degSet N).card : ℝ) * (M / s ^ N) := by simp
    have hcardR : ((degSet N).card : ℝ) ≤ (N + 1 : ℝ) ^ m := by exact_mod_cast hcard
    calc ‖p N‖ * r_ser ^ N
        ≤ (((degSet N).card : ℝ) * (M / s ^ N)) * (s / 2) ^ N :=
          mul_le_mul_of_nonneg_right hle (pow_nonneg hr_ser_pos.le _)
      _ = M * (((degSet N).card : ℝ) * (1 / 2 : ℝ) ^ N) := by
          have hgen : ∀ x : ℝ, x ≠ 0 → (M / x ^ N) * (x / 2) ^ N = M * (1 / 2 : ℝ) ^ N := fun x hx => by
            rw [div_pow, one_div, inv_pow]; field_simp [pow_ne_zero N hx]
          have h1 : (M / s ^ N) * (s / 2) ^ N = M * (1 / 2 : ℝ) ^ N := hgen s hs0.ne'
          calc (((degSet N).card : ℝ) * (M / s ^ N)) * (s / 2) ^ N
              = ((degSet N).card : ℝ) * ((M / s ^ N) * (s / 2) ^ N) := mul_assoc _ _ _
            _ = ((degSet N).card : ℝ) * (M * (1 / 2 : ℝ) ^ N) := by rw [h1]
            _ = M * (((degSet N).card : ℝ) * (1 / 2 : ℝ) ^ N) := by ring
      _ ≤ M * ((N + 1 : ℝ) ^ m * (1 / 2 : ℝ) ^ N) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardR (by positivity)) hM
  let r_ball : ℝ := s / 4
  have hr_ball_pos : 0 < r_ball := by positivity
  have htend_zero : Tendsto (fun N : ℕ => M * (((N : ℝ) + 1) ^ m * (1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => ((N : ℝ) ^ m) / (2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1 : ℝ) < 2)
    have hshift := (h0.comp (tendsto_add_atTop_nat 1)).const_mul (2 * M)
    rw [mul_zero] at hshift
    refine hshift.congr fun N => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ, one_div, inv_pow]
    field_simp
  have hbdd_seq : ∃ B : ℝ, ∀ N : ℕ, ‖p N‖ * r_ser ^ N ≤ B := by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_zero 1 zero_lt_one
    let B : ℝ := max 1 (∑ N ∈ Finset.range N₀, M * (((N : ℝ) + 1) ^ m * (1 / 2 : ℝ) ^ N))
    refine ⟨B, fun N => (hp_norm N).trans ?_⟩
    by_cases hN : N < N₀
    · refine le_trans ?_ (le_max_right _ _)
      exact Finset.single_le_sum (f := fun k : ℕ => M * (((k : ℝ) + 1) ^ m * (1 / 2 : ℝ) ^ k))
        (fun k _ => mul_nonneg hM (mul_nonneg (pow_nonneg (by positivity) m) (pow_nonneg (by norm_num) k)))
        (Finset.mem_range.mpr hN)
    · have h1 := hN₀ N (Nat.le_of_not_lt hN)
      have hterm_nn : 0 ≤ M * (((N : ℝ) + 1) ^ m * (1 / 2 : ℝ) ^ N) :=
        mul_nonneg hM (mul_nonneg (pow_nonneg (by positivity) m) (pow_nonneg (by norm_num) N))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hterm_nn] at h1
      exact h1.le.trans (le_max_left _ _)
  rcases hbdd_seq with ⟨B, hB⟩
  have hradius_ge : ENNReal.ofReal r_ser ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p B fun N => ?_
    simpa [Real.norm_eq_abs, abs_of_pos hr_ser_pos, max_eq_left hr_ser_pos.le] using hB N
  have hball_ser : HasFPowerSeriesOnBall g p a (ENNReal.ofReal r_ser) := by
    refine ⟨hradius_ge, ENNReal.ofReal_pos.mpr hr_ser_pos, fun {y} hy => ?_⟩
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
    have hy_norm : ‖y‖ < r_ser := by
      rw [ENNReal.ofReal_eq_coe_nnreal hr_ser_pos.le] at hy
      exact_mod_cast (ENNReal.coe_lt_coe.mp hy)
    have hay_mem : a + y ∈ openPolydisc a s := fun j => by
      simp only [Pi.add_apply, add_sub_cancel_left]
      exact lt_of_le_of_lt (norm_le_pi_norm y j) (lt_trans hy_norm (half_lt_self hs0))
    have hsum_mv := polydiscCoeff_hasSum hs0 hsR hM hg hbdd (a + y) hay_mem
    have hsum_mv' : HasSum (fun α : Fin m → ℕ => polydiscCoeff g a s α * ∏ j : Fin m, (y j) ^ α j) (g (a + y)) := by
      simpa only [Pi.add_apply, add_sub_cancel_left] using hsum_mv
    -- Group HasSum over α by total degree N = ∑ j, α j!
    have hp_eval : ∀ N : ℕ, p N (fun _ => y) =
        ∑ α ∈ degSet N, polydiscCoeff g a s α * ∏ j : Fin m, (y j) ^ α j := by
      intro N
      dsimp [p]
      rw [ContinuousMultilinearMap.sum_apply]
      have h1 : ∑ α ∈ (degSet N).attach,
          ((polydiscCoeff g a s α.1) • multilinearCoordProd (idxOf N ⟨α.1, (hmem_degSet N α.1).mp α.2⟩))
            (fun _ => y) =
          ∑ α ∈ (degSet N).attach, polydiscCoeff g a s α.1 * ∏ j : Fin m, (y j) ^ α.1 j := by
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul, multilinearCoordProd,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiAlgebraFin_apply, ContinuousLinearMap.proj_apply,
          List.prod_ofFn]
        rw [hidx_eq N ⟨α.1, (hmem_degSet N α.1).mp α.2⟩ y]
      rw [h1, Finset.sum_attach (degSet N) (fun α => polydiscCoeff g a s α * ∏ j : Fin m, (y j) ^ α j)]
    have hfiber : ∀ N : ℕ, HasSum (fun α : {α : Fin m → ℕ // (∑ j : Fin m, α j) = N} =>
        polydiscCoeff g a s α.1 * ∏ j : Fin m, (y j) ^ α.1 j) (p N (fun _ => y)) := by
      intro N
      rw [hp_eval N]
      have hfin : HasSum (fun α : {α : Fin m → ℕ // α ∈ degSet N} =>
          polydiscCoeff g a s α.1 * ∏ j : Fin m, (y j) ^ α.1 j)
          (∑ α ∈ degSet N, polydiscCoeff g a s α * ∏ j : Fin m, (y j) ^ α j) := by
        rw [← Finset.sum_attach (degSet N) (fun α => polydiscCoeff g a s α * ∏ j : Fin m, (y j) ^ α j)]
        exact hasSum_fintype _
      let eqv : {α : Fin m → ℕ // (∑ j : Fin m, α j) = N} ≃ {α : Fin m → ℕ // α ∈ degSet N} :=
        Equiv.subtypeEquivRight (fun α => (hmem_degSet N α).symm)
      exact eqv.hasSum_iff.mpr hfin
    have hsig : HasSum (fun q : Σ N : ℕ, {α : Fin m → ℕ // (∑ j : Fin m, α j) = N} =>
        polydiscCoeff g a s q.2.1 * ∏ j : Fin m, (y j) ^ q.2.1 j) (g (a + y)) :=
      (Equiv.sigmaFiberEquiv (fun α : Fin m → ℕ => ∑ j : Fin m, α j)).hasSum_iff.mpr hsum_mv'
    exact hsig.sigma hfiber
  exact hball_ser.analyticAt

/-- **Theorem 1.1 (`thm:main`, Joint real analyticity in a magnetic field).** -/
theorem thm_1_1_joint_real_analyticity {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d) :
    ∀ u₀ ∈ nonzeroFieldDomain, ∀ s₀ ∈ unitSphere d,
      AnalyticAt ℝ (fun p : (ℝ × ℝ) × RVec d => tau d p.1 p.2) (u₀, s₀) := by
  intro u₀ hu₀ s₀ hs₀
  have hs₀_ne : s₀ ≠ 0 := unitSphere_ne_zero hs₀
  -- Step 0: Pick support point ξ₀ ∈ ∂W_{u₀} achieving ξ₀ · s₀ = τ_{u₀}(s₀)
  obtain ⟨ξ₀, hξ₀_W, hξ₀_dot, hξ₀_fr_fn⟩ := polarBody_support_exists ext hu₀ s₀
  have hξ₀_fr : ξ₀ ∈ frontier (polarBody d u₀) := hξ₀_fr_fn hs₀_ne
  -- Step 1: Apply Prop 3.5 and Prop 2.3 and Lemma 4.1 to get jointly analytic F near (u₀, ξ₀)
  obtain ⟨I, D, M_R1, F_real, hI_open, hu₀_I, hI_sub, hD_open, hD_conn, hseg_D, hM_R1_nn, hR1, hR2⟩ :=
    prop_3_5_analytic_continuation hd ext hu₀ hξ₀_fr
  obtain ⟨ρ_G, C_G, ν_G, G_ext, hρG_pos, hCG_pos, hνG_pos, hGext_diff, hGext_real, hGext_dec⟩ :=
    prop_2_3_complex_pair_decay hd ext hu₀
  have h0_D : (0 : CVec d) ∈ D := by
    have h0_eq : rToC (0 : RVec d) = 0 := by funext i; simp [rToC]
    rw [← h0_eq]
    simpa using hseg_D 0 le_rfl zero_le_one
  have hξ₀_D : rToC ξ₀ ∈ D := by
    have := hseg_D 1 zero_le_one le_rfl
    simpa [rToC] using this
  -- Define G_hat_ext(u, ξ) = ∑' x, G_ext x u * exp(ξ · x) on U_G × openPolydisc 0 r_G
  let r_G : ℝ := ν_G / (2 * Real.sqrt (d : ℝ))
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrG_pos : 0 < r_G := div_pos hνG_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos))
  let U_G : Set (CVec 2) := {u : CVec 2 | l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ_G}
  have hUG_open : IsOpen U_G := by
    have : Continuous (fun u : CVec 2 => l2NormC (u - rToC ![u₀.1, u₀.2])) := by unfold l2NormC; fun_prop
    exact isOpen_lt this continuous_const
  let G_hat_ext : CVec 2 → CVec d → ℂ := fun u ξ =>
    ∑' x : ZLat d, G_ext x u * Complex.exp (dotC ξ (zToC x))
  have hterm_bdd : ∀ x : ZLat d, ∀ p ∈ U_G ×ˢ openPolydisc (0 : CVec d) r_G,
      ‖G_ext x p.1 * Complex.exp (dotC p.2 (zToC x))‖ ≤ C_G * Real.exp (-(ν_G / 2) * l2NormR (zToR x)) := by
    rintro x ⟨u, ξ⟩ ⟨hu, hξ⟩
    rw [norm_mul, Complex.norm_exp]
    have hre_dot : (dotC ξ (zToC x)).re = dotR (reVec ξ) (zToR x) := by
      unfold dotC dotR reVec zToC zToR
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hre_dot]
    have hcs : dotR (reVec ξ) (zToR x) ≤ l2NormR (reVec ξ) * l2NormR (zToR x) := by
      unfold dotR l2NormR
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (reVec ξ) (zToR x)
      have h2 := Real.le_sqrt_of_sq_le h1
      rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
      exact h2
    have hreξ_le : l2NormR (reVec ξ) ≤ ν_G / 2 := by
      unfold l2NormR reVec
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc ∑ i : Fin d, (ξ i).re ^ 2
          ≤ ∑ _i : Fin d, r_G ^ 2 := Finset.sum_le_sum fun i _ => by
            have h1 : |(ξ i).re| ≤ ‖ξ i‖ := Complex.abs_re_le_norm _
            have h2 : ‖ξ i‖ < r_G := by simpa using hξ i
            rw [← sq_abs]; nlinarith [abs_nonneg (ξ i).re]
        _ = (d : ℝ) * r_G ^ 2 := by simp
        _ = (ν_G / 2) ^ 2 := by
            dsimp [r_G]; rw [div_pow, mul_pow, Real.sq_sqrt hd_pos.le]; field_simp [hd_pos.ne']
    have hexp_le : Real.exp (dotR (reVec ξ) (zToR x)) ≤ Real.exp ((ν_G / 2) * l2NormR (zToR x)) :=
      Real.exp_le_exp.mpr (hcs.trans (mul_le_mul_of_nonneg_right hreξ_le (Real.sqrt_nonneg _)))
    calc ‖G_ext x u‖ * Real.exp (dotR (reVec ξ) (zToR x))
        ≤ (C_G * Real.exp (-ν_G * l2NormR (zToR x))) * Real.exp ((ν_G / 2) * l2NormR (zToR x)) :=
          mul_le_mul (hGext_dec x u hu) hexp_le (Real.exp_pos _).le (by positivity)
      _ = C_G * Real.exp (-(ν_G / 2) * l2NormR (zToR x)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hGhat_diff : DifferentiableOn ℂ (Function.uncurry G_hat_ext) (U_G ×ˢ openPolydisc (0 : CVec d) r_G) := by
    refine differentiableOn_tsum_of_summable_norm_mv (hUG_open.prod (isOpen_openPolydisc 0 r_G))
      ((summable_exp_neg_l2NormZ (half_pos hνG_pos)).mul_left C_G) (fun x => ?_) hterm_bdd
    intro ⟨u, ξ⟩ ⟨hu, _⟩
    have h1 : DifferentiableAt ℂ (fun p : CVec 2 × CVec d => G_ext x p.1) (u, ξ) :=
      ((hGext_diff x).differentiableAt (hUG_open.mem_nhds hu)).comp (u, ξ) differentiableAt_fst
    have h2 : Differentiable ℂ (fun p : CVec 2 × CVec d => Complex.exp (dotC p.2 (zToC x))) := by
      refine Differentiable.cexp ?_
      unfold dotC
      exact Differentiable.fun_sum fun i _ => ((differentiable_apply i).comp differentiable_snd).mul (differentiable_const _)
    exact (h1.mul (h2 (u, ξ))).differentiableWithinAt
  -- At (u₀, 0): Re (G_hat_ext (rToC ![u₀.1, u₀.2]) 0) ≥ G_inf d u₀ 0 > 0
  have hGhat0_pos : 0 < (G_hat_ext (rToC ![u₀.1, u₀.2]) 0).re := by
    have hG0_pos : 0 < G_inf d u₀ 0 := G_inf_zero_pos ext hu₀
    have hu₀_UG : rToC ![u₀.1, u₀.2] ∈ U_G := by
      change l2NormC (rToC ![u₀.1, u₀.2] - rToC ![u₀.1, u₀.2]) < ρ_G
      simp [l2NormC, hρG_pos]
    have hGext0 : ∀ x : ZLat d, G_ext x (rToC ![u₀.1, u₀.2]) * Complex.exp (dotC (0 : CVec d) (zToC x)) =
        (G_inf d u₀ x : ℂ) := by
      intro x
      have hdot0 : dotC (0 : CVec d) (zToC x) = 0 := by simp [dotC]
      rw [hdot0, Complex.exp_zero, mul_one]
      exact hGext_real x u₀ (by simp [l2NormR, hρG_pos]) hu₀
    have hGinf_nn : ∀ x : ZLat d, 0 ≤ G_inf d u₀ x := by
      intro x
      obtain ⟨L, hL⟩ := ext.lml_tendsto_G u₀ hu₀ x
      rw [show G_inf d u₀ x = L from hL.limUnder_eq]
      refine ge_of_tendsto hL (Eventually.of_forall fun n => ?_)
      unfold G_box; split_ifs with hx
      · exact isingSpinCov_singleton_nonneg zero_le_one
          (fun a b _ => by simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]; split_ifs; simpa using hu₀.1.le; simp)
          (fun _ => u₀.2) _ _
      · exact le_refl 0
    have hsum_G : Summable (fun x : ZLat d => G_inf d u₀ x) := by
      refine Summable.of_nonneg_of_le hGinf_nn (fun x => ?_) ((summable_exp_neg_l2NormZ (half_pos hνG_pos)).mul_left C_G)
      have h := hterm_bdd x (rToC ![u₀.1, u₀.2], 0) ⟨hu₀_UG, fun i => by simpa using hrG_pos⟩
      rw [hGext0 x, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hGinf_nn x)] at h
      exact h
    have heq : G_hat_ext (rToC ![u₀.1, u₀.2]) 0 = ((∑' x : ZLat d, G_inf d u₀ x : ℝ) : ℂ) := by
      dsimp [G_hat_ext]; simp_rw [hGext0]
      exact (Complex.ofRealCLM.map_tsum hsum_G).symm
    rw [heq, Complex.ofReal_re]
    exact lt_of_lt_of_le hG0_pos (hsum_G.le_tsum 0 (fun x _ => hGinf_nn x))
  have hGhat0_ne : G_hat_ext (rToC ![u₀.1, u₀.2]) 0 ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hGhat0_pos; linarith
  -- By continuity of G_hat_ext, choose small ball U_0 × openPolydisc 0 r_0 where ‖G_hat_ext‖ ≥ (1/2) ‖G_hat_ext(u₀, 0)‖
  let val0 : ℝ := ‖G_hat_ext (rToC ![u₀.1, u₀.2]) 0‖
  have hval0_pos : 0 < val0 := norm_pos_iff.mpr hGhat0_ne
  have hcont_at : ContinuousAt (Function.uncurry G_hat_ext) (rToC ![u₀.1, u₀.2], 0) :=
    (hGhat_diff.differentiableAt ((hUG_open.prod (isOpen_openPolydisc 0 r_G)).mem_nhds
      ⟨by change l2NormC (rToC ![u₀.1, u₀.2] - rToC ![u₀.1, u₀.2]) < ρ_G; simp [l2NormC, hρG_pos],
       fun i => by simpa using hrG_pos⟩)).continuousAt
  -- Shrink ρ_0 ≤ ρ_G and r_0 ≤ r_G so U_0 × P(0, r_0) ⊆ U_G × (D ∩ P(0, r_G)), real points in I, ‖G_hat_ext‖ ≥ val0 / 2
  have hsmall : ∃ (ρ₀ r₀ : ℝ), 0 < ρ₀ ∧ ρ₀ ≤ ρ_G ∧ 0 < r₀ ∧ r₀ ≤ r_G ∧
      openPolydisc (0 : CVec d) r₀ ⊆ D ∧
      (∀ x : RVec 2, l2NormR (x - ![u₀.1, u₀.2]) < ρ₀ → (x 0, x 1) ∈ I) ∧
      (∀ u : CVec 2, l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ₀ →
        ∀ ξ ∈ openPolydisc (0 : CVec d) r₀, val0 / 2 ≤ ‖G_hat_ext u ξ‖) := by
    obtain ⟨δ_I, hδI_pos, hδI_sub⟩ := Metric.isOpen_iff.mp hI_open u₀ hu₀_I
    obtain ⟨δ_D, hδD_pos, hδD_sub⟩ := Metric.isOpen_iff.mp hD_open 0 h0_D
    have hnorm_cont : ContinuousAt (fun p => ‖Function.uncurry G_hat_ext p‖) (rToC ![u₀.1, u₀.2], 0) :=
      continuous_norm.continuousAt.comp hcont_at
    obtain ⟨δ_c, hδc_pos, hδc⟩ := Metric.continuousAt_iff.mp hnorm_cont (val0 / 2) (half_pos hval0_pos)
    let ρ₀ : ℝ := min ρ_G (min δ_I (δ_c / 2))
    let r₀ : ℝ := min r_G (min δ_D (δ_c / 2))
    refine ⟨ρ₀, r₀, by positivity, min_le_left _ _, by positivity, min_le_left _ _, ?_, ?_, ?_⟩
    · intro ξ hξ
      apply hδD_sub
      rw [Metric.mem_ball, dist_zero_right]
      rw [pi_norm_lt_iff (by positivity : 0 < δ_D)]
      intro i
      have hξi : ‖ξ i‖ < r₀ := by simpa using hξ i
      exact lt_of_lt_of_le hξi (le_trans (min_le_right _ _) (min_le_left _ _))
    · intro x hx
      apply hδI_sub
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h0 : |x 0 - u₀.1| ≤ l2NormR (x - ![u₀.1, u₀.2]) := by
        unfold l2NormR; rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
        rw [Fin.sum_univ_two]; simp [sq_nonneg]
      have h1 : |x 1 - u₀.2| ≤ l2NormR (x - ![u₀.1, u₀.2]) := by
        unfold l2NormR; rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
        rw [Fin.sum_univ_two]; simp [sq_nonneg]
      have hlt : l2NormR (x - ![u₀.1, u₀.2]) < δ_I :=
        lt_of_lt_of_le hx (le_trans (min_le_right _ _) (min_le_left _ _))
      exact max_lt (lt_of_le_of_lt h0 hlt) (lt_of_le_of_lt h1 hlt)
    · intro u hu ξ hξ
      have hdist_p : dist (u, ξ) (rToC ![u₀.1, u₀.2], (0 : CVec d)) < δ_c := by
        rw [Prod.dist_eq]
        refine max_lt ?_ ?_
        · rw [dist_pi_lt_iff hδc_pos]
          intro i
          have hle : ‖u i - rToC ![u₀.1, u₀.2] i‖ ≤ l2NormC (u - rToC ![u₀.1, u₀.2]) := by
            unfold l2NormC
            exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j : Fin 2 => ‖(u - rToC ![u₀.1, u₀.2]) j‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          have hlt : l2NormC (u - rToC ![u₀.1, u₀.2]) < δ_c / 2 :=
            lt_of_lt_of_le hu (le_trans (min_le_right _ _) (min_le_right _ _))
          rw [dist_eq_norm]; linarith
        · rw [dist_pi_lt_iff hδc_pos]
          intro i
          have hξi : ‖ξ i‖ < r₀ := by simpa using hξ i
          have h1 : ‖ξ i‖ < δ_c / 2 :=
            lt_of_lt_of_le hξi (le_trans (min_le_right _ _) (min_le_right _ _))
          change dist (ξ i) 0 < δ_c
          rw [dist_zero_right]; linarith
      have hdiff := hδc hdist_p
      rw [Real.dist_eq] at hdiff
      change |‖G_hat_ext u ξ‖ - val0| < val0 / 2 at hdiff
      linarith [(abs_lt.mp hdiff).1]
  rcases hsmall with ⟨ρ₀, r₀, hρ₀_pos, hρ₀_le, hr₀_pos, hr₀_le, hP0_sub_D, hreal_in_I, hGhat_ge⟩
  -- Define F_cross on the cross and apply Lemma 4.1 (`lemma_4_1_cross_lemma`)
  classical
  let M_cross : ℝ := max M_R1 (2 / val0)
  have hM_cross_nn : 0 ≤ M_cross := le_trans hM_R1_nn (le_max_left _ _)
  let F_cross : CVec 2 → CVec d → ℂ := fun u ξ =>
    if l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ₀ ∧ ξ ∈ openPolydisc (0 : CVec d) r₀ then
      (G_hat_ext u ξ)⁻¹
    else F_real ((u 0).re, (u 1).re) ξ
  have hFcross_real_eq : ∀ x : RVec 2, l2NormR (x - ![u₀.1, u₀.2]) < ρ₀ →
      ∀ ξ ∈ D, F_cross (rToC x) ξ = F_real (x 0, x 1) ξ := by
    intro x hx ξ hξD
    dsimp [F_cross]
    split_ifs with hcond
    · have hxI : (x 0, x 1) ∈ I := hreal_in_I x hx
      have hx_dom : (x 0, x 1) ∈ nonzeroFieldDomain := hI_sub hxI
      have hconv : G_hat_abs_conv d (x 0, x 1) ξ := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_)
          ((summable_exp_neg_l2NormZ (half_pos hνG_pos)).mul_left C_G)
        have hx_vec : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
        have hGeq : G_ext y (rToC x) = (G_inf d (x 0, x 1) y : ℂ) := by
          rw [hx_vec]; exact hGext_real y (x 0, x 1) (hx_vec ▸ lt_of_lt_of_le hx hρ₀_le) hx_dom
        rw [← hGeq]
        exact hterm_bdd y (rToC x, ξ) ⟨lt_of_lt_of_le hcond.1 hρ₀_le, fun j => lt_of_lt_of_le (hcond.2 j) hr₀_le⟩
      have hGhat_eq : G_hat_ext (rToC x) ξ = G_hat d (x 0, x 1) ξ := by
        dsimp [G_hat_ext, G_hat]
        refine tsum_congr fun y => ?_
        have hx_vec : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
        rw [hx_vec, hGext_real y (x 0, x 1) (hx_vec ▸ lt_of_lt_of_le hx hρ₀_le) hx_dom]
        rfl
      rw [hGhat_eq, (hR1.2.2 (x 0, x 1) hxI ξ hξD hconv).2]
    · simp [rToC]
  have hFcross_joint : DifferentiableOn ℂ (Function.uncurry F_cross)
      ({u : CVec 2 | l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ₀} ×ˢ openPolydisc (0 : CVec d) r₀) := by
    have hinv_diff : DifferentiableOn ℂ (fun p : CVec 2 × CVec d => (G_hat_ext p.1 p.2)⁻¹)
        ({u : CVec 2 | l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ₀} ×ˢ openPolydisc (0 : CVec d) r₀) := by
      intro ⟨u, ξ⟩ ⟨hu, hξ⟩
      have hne : G_hat_ext u ξ ≠ 0 := by
        intro h0; have := hGhat_ge u hu ξ hξ; rw [h0, norm_zero] at this; linarith
      have hsub : {v : CVec 2 | l2NormC (v - rToC ![u₀.1, u₀.2]) < ρ₀} ×ˢ openPolydisc (0 : CVec d) r₀ ⊆
          U_G ×ˢ openPolydisc (0 : CVec d) r_G :=
        Set.prod_mono (fun v hv => lt_of_lt_of_le hv hρ₀_le) (fun ζ hζ j => lt_of_lt_of_le (hζ j) hr₀_le)
      have hopen : IsOpen ({v : CVec 2 | l2NormC (v - rToC ![u₀.1, u₀.2]) < ρ₀} ×ˢ openPolydisc (0 : CVec d) r₀) :=
        (isOpen_lt (by unfold l2NormC; fun_prop) continuous_const).prod (isOpen_openPolydisc 0 r₀)
      have hd := (hGhat_diff.mono hsub).differentiableAt (hopen.mem_nhds ⟨hu, hξ⟩)
      exact (hd.inv hne).differentiableWithinAt
    refine hinv_diff.congr ?_
    rintro ⟨u, ξ⟩ ⟨hu, hξ⟩
    change l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ₀ at hu
    simp [Function.uncurry, F_cross, hu, hξ]
  have hFcross_bdd_joint : ∀ u : CVec 2, l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ₀ →
      ∀ ξ ∈ openPolydisc (0 : CVec d) r₀, ‖F_cross u ξ‖ ≤ M_cross := by
    intro u hu ξ hξ
    simp only [F_cross, hu, hξ, and_self, ↓reduceIte, norm_inv]
    have hge := hGhat_ge u hu ξ hξ
    have hle : ‖G_hat_ext u ξ‖⁻¹ ≤ 2 / val0 := by
      rw [inv_le_comm₀ (lt_of_lt_of_le (half_pos hval0_pos) hge) (by positivity)]
      have : (2 / val0)⁻¹ = val0 / 2 := by field_simp [hval0_pos.ne']
      rw [this]; exact hge
    exact hle.trans (le_max_right _ _)
  obtain ⟨ρ_ext, r_ext, F_ext, hρe_pos, hρe_le, hre_pos, hPe_sub, hFext_diff, hFext_real⟩ :=
    lemma_4_1_cross_lemma hρ₀_pos hD_open hD_conn hr₀_pos hP0_sub_D hM_cross_nn F_cross
      hFcross_joint hFcross_bdd_joint
      (fun x hx => (hR1.1 (x 0, x 1) (hreal_in_I x hx)).congr (hFcross_real_eq x hx))
      (fun x hx ξ hξ => by
        rw [hFcross_real_eq x hx ξ hξ]
        exact (hR1.2.1 (x 0, x 1) (hreal_in_I x hx) ξ hξ).trans (le_max_left _ _))
      hξ₀_D
  -- Step 2: Restrict F_ext to real (u, ξ) ∈ (ℝ × ℝ) × RVec d and apply real-analytic IFT!
  let embU : (ℝ × ℝ) → CVec 2 := fun u => ![(u.1 : ℂ), (u.2 : ℂ)]
  let f_R : (ℝ × ℝ) × RVec d → ℝ := fun p => (F_ext (embU p.1) (rToC p.2)).re
  -- Show f_R is AnalyticAt ℝ at (u₀, ξ₀) via analyticAt_of_differentiableOn_openPolydisc on CVec (2 + d)
  have hfR_anAt : AnalyticAt ℝ f_R (u₀, ξ₀) := by
    let splitVec : CVec (2 + d) → CVec 2 × CVec d := fun z =>
      (fun i => z (Fin.castAdd d i), fun j => z (Fin.natAdd 2 j))
    let joinVec : CVec 2 × CVec d → CVec (2 + d) := fun p => Fin.append p.1 p.2
    have hsplit_diff : Differentiable ℂ splitVec := by
      refine Differentiable.prodMk ?_ ?_
      · rw [differentiable_pi]; intro i; exact differentiable_apply (Fin.castAdd d i)
      · rw [differentiable_pi]; intro j; exact differentiable_apply (Fin.natAdd 2 j)
    let a_join : CVec (2 + d) := joinVec (rToC ![u₀.1, u₀.2], rToC ξ₀)
    let R_join : ℝ := min (ρ_ext / 2) r_ext
    have hRj_pos : 0 < R_join := lt_min (half_pos hρe_pos) hre_pos
    have hsplit_maps : ∀ z ∈ openPolydisc a_join R_join,
        splitVec z ∈ ({u : CVec 2 | l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ_ext} ×ˢ openPolydisc (rToC ξ₀) r_ext) := by
      intro z hz
      constructor
      · change l2NormC ((splitVec z).1 - rToC ![u₀.1, u₀.2]) < ρ_ext
        unfold l2NormC
        rw [Real.sqrt_lt' hρe_pos]
        rw [Fin.sum_univ_two]
        have h0 : ‖(splitVec z).1 0 - rToC ![u₀.1, u₀.2] 0‖ < ρ_ext / 2 := by
          have := lt_of_lt_of_le (hz (Fin.castAdd d 0)) (min_le_left _ _)
          simpa [splitVec, a_join, joinVec, Fin.append_left] using this
        have h1 : ‖(splitVec z).1 1 - rToC ![u₀.1, u₀.2] 1‖ < ρ_ext / 2 := by
          have := lt_of_lt_of_le (hz (Fin.castAdd d 1)) (min_le_left _ _)
          simpa [splitVec, a_join, joinVec, Fin.append_left] using this
        have hn0 : 0 ≤ ‖(splitVec z).1 0 - rToC ![u₀.1, u₀.2] 0‖ := norm_nonneg _
        have hn1 : 0 ≤ ‖(splitVec z).1 1 - rToC ![u₀.1, u₀.2] 1‖ := norm_nonneg _
        simp only [Pi.sub_apply]
        nlinarith
      · intro j
        have := lt_of_lt_of_le (hz (Fin.natAdd 2 j)) (min_le_right _ _)
        simpa [splitVec, a_join, joinVec, Fin.append_right] using this
    let g_join : CVec (2 + d) → ℂ := fun z => Function.uncurry F_ext (splitVec z)
    have hg_diff : DifferentiableOn ℂ g_join (openPolydisc a_join R_join) := by
      intro z hz
      have hopen : IsOpen ({u : CVec 2 | l2NormC (u - rToC ![u₀.1, u₀.2]) < ρ_ext} ×ˢ openPolydisc (rToC ξ₀) r_ext) :=
        (isOpen_lt (by unfold l2NormC; fun_prop) continuous_const).prod (isOpen_openPolydisc (rToC ξ₀) r_ext)
      have hfat := hFext_diff.differentiableAt (hopen.mem_nhds (hsplit_maps z hz))
      exact (hfat.comp z (hsplit_diff z)).differentiableWithinAt
    -- g_join is continuous on compact closed polydisc of radius R_join / 2, hence bounded there!
    have hcomp : IsCompact (Set.univ.pi fun i : Fin (2 + d) => Metric.closedBall (a_join i) (R_join / 2)) :=
      isCompact_univ_pi fun i => isCompact_closedBall _ _
    have hsub_open : (Set.univ.pi fun i : Fin (2 + d) => Metric.closedBall (a_join i) (R_join / 2)) ⊆
        openPolydisc a_join R_join := by
      intro z hz i
      have h1 : ‖z i - a_join i‖ ≤ R_join / 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz i (Set.mem_univ i)
      linarith
    obtain ⟨B_g, hB_g⟩ := hcomp.exists_bound_of_continuousOn (hg_diff.continuousOn.mono hsub_open)
    have hg_anC : AnalyticAt ℂ g_join a_join :=
      analyticAt_of_differentiableOn_openPolydisc (R := R_join / 2) (M := max B_g 0)
        (half_pos hRj_pos) (le_max_right _ _)
        (hg_diff.mono fun z hz i => lt_trans (hz i) (half_lt_self hRj_pos))
        (fun z hz => (hB_g z fun i _ => by simpa [Metric.mem_closedBall, dist_eq_norm] using (hz i).le).trans
          (le_max_left _ _))
    have hg_anR : AnalyticAt ℝ g_join a_join := hg_anC.restrictScalars
    let embReal : ((ℝ × ℝ) × RVec d) →L[ℝ] CVec (2 + d) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p => joinVec (embU p.1, rToC p.2)
          map_add' := fun p q => by
            funext k; refine Fin.addCases ?_ ?_ k
            · intro i; fin_cases i <;> simp [joinVec, embU, Fin.append_left]
            · intro j; simp [joinVec, rToC, Fin.append_right]
          map_smul' := fun c p => by
            funext k; refine Fin.addCases ?_ ?_ k
            · intro i; fin_cases i <;> simp [joinVec, embU, Fin.append_left, Complex.real_smul]
            · intro j; simp [joinVec, rToC, Fin.append_right, Complex.real_smul] }
    have hemb_at : embReal (u₀, ξ₀) = a_join := by
      funext k; refine Fin.addCases ?_ ?_ k
      · intro i; fin_cases i <;> simp [embReal, joinVec, a_join, embU, rToC, Fin.append_left]
      · intro j; simp [embReal, joinVec, a_join, rToC, Fin.append_right]
    have hcomp_eq : f_R = fun p => Complex.reCLM (g_join (embReal p)) := by
      funext ⟨u, ξ⟩
      change (F_ext (embU u) (rToC ξ)).re = (F_ext (splitVec (embReal (u, ξ))).1 (splitVec (embReal (u, ξ))).2).re
      have h1 : splitVec (embReal (u, ξ)) = (embU u, rToC ξ) := by
        ext i
        · simp [splitVec, embReal, joinVec, Fin.append_left]
        · simp [splitVec, embReal, joinVec, Fin.append_right]
      rw [h1]
    rw [hcomp_eq]
    have hg_at : AnalyticAt ℝ g_join (embReal (u₀, ξ₀)) := hemb_at.symm ▸ hg_anR
    exact (Complex.reCLM.analyticAt _).comp (hg_at.comp (embReal.analyticAt (u₀, ξ₀)))
  -- Unpack (R2)
  rcases hR2 with ⟨r', hr'_pos, hr'_subD, hR2_signs, hR2_grad_ne, c_curv, hc_curv_pos, hR2_curv⟩
  -- Show f_R (u, ξ) = (F_real u (rToC ξ)).re for real (u, ξ) near (u₀, ξ₀)
  have hfR_eq_Freal : ∀ (u : ℝ × ℝ) (ξ : RVec d),
      l2NormR (![u.1, u.2] - ![u₀.1, u₀.2]) < ρ_ext →
      rToC ξ ∈ openPolydisc (rToC ξ₀) r_ext →
      f_R (u, ξ) = (F_real u (rToC ξ)).re := by
    intro u ξ hu_lt hξ_poly
    have hemb : embU u = rToC ![u.1, u.2] := by funext i; fin_cases i <;> simp [embU, rToC]
    have h1 := hFext_real ![u.1, u.2] hu_lt (rToC ξ) hξ_poly
    have hu_lt0 : l2NormR (![u.1, u.2] - ![u₀.1, u₀.2]) < ρ₀ := lt_of_lt_of_le hu_lt hρe_le
    have h2 := hFcross_real_eq ![u.1, u.2] hu_lt0 (rToC ξ) (hPe_sub hξ_poly)
    dsimp [f_R]
    rw [hemb, h1, h2]
    have hu_eq : (![u.1, u.2] 0, ![u.1, u.2] 1) = u := by cases u; rfl
    rw [hu_eq]
  have hfR_slice_ev : (fun ξ : RVec d => f_R (u₀, ξ)) =ᶠ[𝓝 ξ₀] (fun ξ : RVec d => (F_real u₀ (rToC ξ)).re) := by
    have hopen : IsOpen {ξ : RVec d | rToC ξ ∈ openPolydisc (rToC ξ₀) r_ext} :=
      (isOpen_openPolydisc (rToC ξ₀) r_ext).preimage (by
        rw [continuous_pi_iff]; intro i; exact Complex.continuous_ofReal.comp (continuous_apply i))
    have hξ₀_mem : rToC ξ₀ ∈ openPolydisc (rToC ξ₀) r_ext := fun i => by simpa using hre_pos
    refine Filter.eventually_of_mem (hopen.mem_nhds hξ₀_mem) fun ξ hξ => ?_
    exact hfR_eq_Freal u₀ ξ (by simp [l2NormR, hρe_pos]) hξ
  -- Gradient vector w₀ = grad_ξ f_R (u₀, ξ₀) satisfies w₀ = -lam0 • s₀ for some lam0 > 0
  let w₀ : RVec d := fun i => fderiv ℝ f_R (u₀, ξ₀) (0, Pi.single i 1)
  have hfR_fderiv_ξ : ∀ (u : ℝ × ℝ) (ξ : RVec d),
      DifferentiableAt ℝ f_R (u, ξ) →
      ∀ η : RVec d, fderiv ℝ (fun ζ : RVec d => f_R (u, ζ)) ξ η = fderiv ℝ f_R (u, ξ) (0, η) := by
    intro u ξ hdiff η
    have hcomp : HasFDerivAt (fun ζ : RVec d => f_R (u, ζ))
        ((fderiv ℝ f_R (u, ξ)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (RVec d))) ξ :=
      hdiff.hasFDerivAt.comp ξ ((hasFDerivAt_const u ξ).prodMk (hasFDerivAt_id ξ))
    rw [hcomp.fderiv]; rfl
  have hdot_w₀ : ∀ η : RVec d, dotR w₀ η = fderiv ℝ (fun ζ : RVec d => (F_real u₀ (rToC ζ)).re) ξ₀ η := by
    intro η
    rw [← hfR_slice_ev.fderiv_eq, hfR_fderiv_ξ u₀ ξ₀ hfR_anAt.differentiableAt η]
    have hη : (0, η) = ∑ i : Fin d, η i • ((0 : ℝ × ℝ), Pi.single i (1 : ℝ)) := by
      ext
      · simp [Prod.fst_sum]
      · simp [Prod.fst_sum]
      · rename_i j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hη, map_sum]
    unfold dotR w₀
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    apply hR2_grad_ne
    ext η
    change fderiv ℝ (fun ξ : RVec d => (F_real u₀ (rToC ξ)).re) ξ₀ η = 0
    rw [← hdot_w₀ η, h0]
    simp [dotR]
  have hhalfspace : ∀ v : RVec d, 0 < dotR w₀ v → dotR s₀ v ≤ 0 := by
    intro v hv
    have hderiv_pos : 0 < deriv (fun t : ℝ => (F_real u₀ (rToC (ξ₀ + t • v))).re) 0 := by
      have hdiff0 : HasFDerivAt (fun ζ : RVec d => (F_real u₀ (rToC ζ)).re)
          (fderiv ℝ (fun ζ : RVec d => (F_real u₀ (rToC ζ)).re) ξ₀) (ξ₀ + (0 : ℝ) • v) := by
        simp only [zero_smul, add_zero]
        rw [← hfR_slice_ev.fderiv_eq]
        exact (hfR_slice_ev.hasFDerivAt_iff.mp
          ((hfR_anAt.differentiableAt.comp ξ₀ ((differentiableAt_const u₀).prodMk differentiableAt_id)).hasFDerivAt))
      have hlin : HasDerivAt (fun t : ℝ => ξ₀ + t • v) v (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ₀
      have hcomp := hdiff0.comp_hasDerivAt (0 : ℝ) hlin
      change 0 < deriv ((fun ζ : RVec d => (F_real u₀ (rToC ζ)).re) ∘ fun t : ℝ => ξ₀ + t • v) 0
      rw [hcomp.deriv, ← hdot_w₀ v]
      exact hv
    have hF0 : (F_real u₀ (rToC ξ₀)).re = 0 :=
      (hR2_signs u₀ hu₀_I ξ₀ (by simp [l2NormR, hr'_pos])).2.2.mpr hξ₀_fr
    -- For small t > 0, (F_real u₀ (rToC (ξ₀ + t • v))).re > 0, so ξ₀ + t • v ∈ interior (polarBody d u₀) ⊆ polarBody d u₀
    have hslope : Tendsto (fun t : ℝ => ((F_real u₀ (rToC (ξ₀ + t • v))).re - 0) / t) (𝓝[>] 0)
        (𝓝 (deriv (fun t : ℝ => (F_real u₀ (rToC (ξ₀ + t • v))).re) 0)) := by
      have hd : HasDerivAt (fun t : ℝ => (F_real u₀ (rToC (ξ₀ + t • v))).re)
          (deriv (fun t : ℝ => (F_real u₀ (rToC (ξ₀ + t • v))).re) 0) (0 : ℝ) := by
        have hdiff0 : DifferentiableAt ℝ (fun ζ : RVec d => (F_real u₀ (rToC ζ)).re) (ξ₀ + (0 : ℝ) • v) := by
          simp only [zero_smul, add_zero]
          exact hfR_slice_ev.differentiableAt_iff.mp
            (hfR_anAt.differentiableAt.comp ξ₀ ((differentiableAt_const u₀).prodMk differentiableAt_id))
        have hlin : DifferentiableAt ℝ (fun t : ℝ => ξ₀ + t • v) (0 : ℝ) := by fun_prop
        have hcomp : DifferentiableAt ℝ ((fun ζ : RVec d => (F_real u₀ (rToC ζ)).re) ∘ fun t : ℝ => ξ₀ + t • v) (0 : ℝ) :=
          hdiff0.comp (0 : ℝ) hlin
        exact hcomp.hasDerivAt
      refine hd.tendsto_slope_zero_right.congr fun t => ?_
      simp [hF0, div_eq_inv_mul]
    have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (F_real u₀ (rToC (ξ₀ + t • v))).re := by
      have h1 := hslope.eventually (Ioi_mem_nhds hderiv_pos)
      filter_upwards [h1, self_mem_nhdsWithin] with t ht htpos
      rw [sub_zero, div_pos_iff_of_pos_right htpos] at ht
      exact ht
    have hev_ball : ∀ᶠ t : ℝ in 𝓝[>] 0, l2NormR ((ξ₀ + t • v) - ξ₀) < r' := by
      have hcont : ContinuousAt (fun t : ℝ => l2NormR ((ξ₀ + t • v) - ξ₀)) 0 := by
        have : Continuous (fun t : ℝ => l2NormR ((ξ₀ + t • v) - ξ₀)) := by unfold l2NormR; fun_prop
        exact this.continuousAt
      exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by simpa [l2NormR] using hr'_pos))
    have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ 0 < (F_real u₀ (rToC (ξ₀ + t • v))).re ∧ l2NormR ((ξ₀ + t • v) - ξ₀) < r' := by
      filter_upwards [self_mem_nhdsWithin, hev_pos, hev_ball] with t ht1 ht2 ht3
      exact ⟨ht1, ht2, ht3⟩
    obtain ⟨t, ht_pos, htF, htball⟩ := hall.exists
    have hmem_W : ξ₀ + t • v ∈ polarBody d u₀ :=
      interior_subset ((hR2_signs u₀ hu₀_I (ξ₀ + t • v) htball).2.1.mp htF)
    have hle := hmem_W s₀
    rw [dotR_add_left, dotR_smul_left, hξ₀_dot] at hle
    have htv : t * dotR v s₀ ≤ 0 := by linarith
    rw [dotR_comm]
    exact nonpos_of_mul_nonpos_right htv ht_pos
  -- Deduce w₀ = -lam0 • s₀ with lam0 > 0
  have hs₀_dot_self : dotR s₀ s₀ = 1 := by
    unfold dotR
    have h1 : ∑ i : Fin d, s₀ i * s₀ i = ∑ i : Fin d, (s₀ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [h1]; exact hs₀
  let c_proj : ℝ := dotR w₀ s₀
  let w_perp : RVec d := w₀ - c_proj • s₀
  have hperp_dot : dotR w_perp s₀ = 0 := by
    dsimp [w_perp, c_proj]; rw [dotR_sub_left, dotR_smul_left, hs₀_dot_self]; ring
  have hw_perp_zero : w_perp = 0 := by
    by_contra hne
    have hwp_pos : 0 < dotR w_perp w_perp := by
      unfold dotR
      have hne_i : ∃ i : Fin d, w_perp i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      rcases hne_i with ⟨i, hi⟩
      have hpos_i : 0 < w_perp i * w_perp i := mul_self_pos.mpr hi
      have hge := Finset.single_le_sum (f := fun j : Fin d => w_perp j * w_perp j)
        (fun j _ => mul_self_nonneg (w_perp j)) (Finset.mem_univ i)
      linarith
    let ε_t : ℝ := dotR w_perp w_perp / (2 * (|c_proj| + 1))
    have hεt_pos : 0 < ε_t := div_pos hwp_pos (by positivity)
    let v : RVec d := w_perp + ε_t • s₀
    have hwv_pos : 0 < dotR w₀ v := by
      have hw_eq : w₀ = c_proj • s₀ + w_perp := by dsimp [w_perp]; abel
      rw [hw_eq, dotR_add_left, dotR_add_right, dotR_add_right, dotR_smul_left, dotR_smul_left,
        dotR_smul_right, dotR_smul_right, hs₀_dot_self, dotR_comm s₀ w_perp, hperp_dot]
      have h1 : |c_proj * ε_t| < dotR w_perp w_perp / 2 := by
        rw [abs_mul, abs_of_pos hεt_pos]
        dsimp [ε_t]
        have hlt : |c_proj| < |c_proj| + 1 := by linarith
        have hpos2 : 0 < 2 * (|c_proj| + 1) := by positivity
        rw [mul_div_assoc', div_lt_div_iff₀ hpos2 (by norm_num : (0 : ℝ) < 2)]
        nlinarith [hwp_pos]
      linarith [(abs_lt.mp h1).1]
    have hsv_pos : 0 < dotR s₀ v := by
      dsimp [v]; rw [dotR_add_right, dotR_smul_right, dotR_comm s₀ w_perp, hperp_dot, hs₀_dot_self]
      linarith
    linarith [hhalfspace v hwv_pos]
  have hw₀_eq_proj : w₀ = c_proj • s₀ := sub_eq_zero.mp hw_perp_zero
  let lam0 : ℝ := -c_proj
  have hlam0_pos : 0 < lam0 := by
    have hww : 0 < dotR w₀ w₀ := by
      unfold dotR
      have hne_i : ∃ i : Fin d, w₀ i ≠ 0 := by
        by_contra hall; push Not at hall; exact hw₀_ne (funext hall)
      rcases hne_i with ⟨i, hi⟩
      linarith [mul_self_pos.mpr hi, Finset.single_le_sum (f := fun j : Fin d => w₀ j * w₀ j)
        (fun j _ => mul_self_nonneg (w₀ j)) (Finset.mem_univ i)]
    have hle := hhalfspace w₀ hww
    rw [hw₀_eq_proj, dotR_smul_right, hs₀_dot_self, mul_one] at hle
    have hc_ne : c_proj ≠ 0 := by
      intro h0; rw [h0, zero_smul] at hw₀_eq_proj; exact hw₀_ne hw₀_eq_proj
    dsimp [lam0]
    have : c_proj < 0 := lt_of_le_of_ne hle hc_ne
    linarith
  -- Step 3: Lagrange-multiplier equations Φ ((u, s), (ξ, λ)) = (f_R (u, ξ), grad_ξ f_R (u, ξ) + λ • s)
  let Φ : ((ℝ × ℝ) × RVec d) × (RVec d × ℝ) → ℝ × RVec d := fun q =>
    (f_R (q.1.1, q.2.1), fun i => fderiv ℝ f_R (q.1.1, q.2.1) (0, Pi.single i 1) + q.2.2 * q.1.2 i)
  have hΦ_an : AnalyticAt ℝ Φ ((u₀, s₀), (ξ₀, lam0)) := by
    have hproj : AnalyticAt ℝ (fun q : ((ℝ × ℝ) × RVec d) × (RVec d × ℝ) => (q.1.1, q.2.1))
        ((u₀, s₀), (ξ₀, lam0)) :=
      (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd)
    have h1 : AnalyticAt ℝ (fun q : ((ℝ × ℝ) × RVec d) × (RVec d × ℝ) => f_R (q.1.1, q.2.1))
        ((u₀, s₀), (ξ₀, lam0)) :=
      hfR_anAt.comp_of_eq hproj rfl
    have hfd_an : AnalyticAt ℝ (fderiv ℝ f_R) (u₀, ξ₀) := hfR_anAt.fderiv
    have h2 : AnalyticAt ℝ (fun q : ((ℝ × ℝ) × RVec d) × (RVec d × ℝ) =>
        fun i : Fin d => fderiv ℝ f_R (q.1.1, q.2.1) (0, Pi.single i 1) + q.2.2 * q.1.2 i)
        ((u₀, s₀), (ξ₀, lam0)) := by
      have hsum_eq : (fun q : ((ℝ × ℝ) × RVec d) × (RVec d × ℝ) =>
          fun i : Fin d => fderiv ℝ f_R (q.1.1, q.2.1) (0, Pi.single i 1) + q.2.2 * q.1.2 i) =
          ∑ i : Fin d, fun q : ((ℝ × ℝ) × RVec d) × (RVec d × ℝ) =>
            (fderiv ℝ f_R (q.1.1, q.2.1) (0, Pi.single i 1) + q.2.2 * q.1.2 i) • Pi.single i (1 : ℝ) := by
        funext q j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum_eq]
      refine Finset.analyticAt_sum Finset.univ fun i _ => ?_
      let ev_i : ((ℝ × ℝ) × RVec d →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ × ℝ), Pi.single i (1 : ℝ))
      have ha : AnalyticAt ℝ (fun q : ((ℝ × ℝ) × RVec d) × (RVec d × ℝ) =>
          fderiv ℝ f_R (q.1.1, q.2.1) (0, Pi.single i 1)) ((u₀, s₀), (ξ₀, lam0)) :=
        (ev_i.analyticAt _).comp_of_eq (hfd_an.comp_of_eq hproj rfl) rfl
      have hb : AnalyticAt ℝ (fun q : ((ℝ × ℝ) × RVec d) × (RVec d × ℝ) => q.2.2 * q.1.2 i)
          ((u₀, s₀), (ξ₀, lam0)) := by
        have hq22 : AnalyticAt ℝ (fun q : ((ℝ × ℝ) × RVec d) × (RVec d × ℝ) => q.2.2) ((u₀, s₀), (ξ₀, lam0)) :=
          analyticAt_snd.comp_of_eq analyticAt_snd rfl
        let pr : RVec d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
        have hq12 : AnalyticAt ℝ (fun q : ((ℝ × ℝ) × RVec d) × (RVec d × ℝ) => q.1.2 i) ((u₀, s₀), (ξ₀, lam0)) :=
          (pr.analyticAt s₀).comp_of_eq (analyticAt_snd.comp_of_eq analyticAt_fst rfl) rfl
        exact hq22.mul hq12
      exact (ha.add hb).smul analyticAt_const
    exact h1.prod h2
  have hΦ_zero : Φ ((u₀, s₀), (ξ₀, lam0)) = (0, 0) := by
    ext
    · change f_R (u₀, ξ₀) = 0
      rw [hfR_eq_Freal u₀ ξ₀ (by simp [l2NormR, hρe_pos]) (fun i => by simpa using hre_pos)]
      exact (hR2_signs u₀ hu₀_I ξ₀ (by simp [l2NormR, hr'_pos])).2.2.mpr hξ₀_fr
    · rename_i i
      change w₀ i + lam0 * s₀ i = 0
      have hi : w₀ i = c_proj * s₀ i := congrFun hw₀_eq_proj i
      rw [hi]; dsimp [lam0]; ring
  -- Prove Jacobian L := fderiv ℝ Φ ((u₀, s₀), (ξ₀, lam0)) ∘L inr is invertible (injective on finite-dim space!)
  let L : (RVec d × ℝ) →L[ℝ] (ℝ × RVec d) :=
    (fderiv ℝ Φ ((u₀, s₀), (ξ₀, lam0))).comp (ContinuousLinearMap.inr ℝ ((ℝ × ℝ) × RVec d) (RVec d × ℝ))
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨η, μ⟩ hL0
    -- Compute L (η, μ) as fderiv of slice y ↦ Φ ((u₀, s₀), y) at (ξ₀, lam0) applied to (η, μ)
    let Φ_y : RVec d × ℝ → ℝ × RVec d := fun y => Φ ((u₀, s₀), y)
    have hL_eq : L (η, μ) = fderiv ℝ Φ_y (ξ₀, lam0) (η, μ) := by
      have hcomp : HasFDerivAt Φ_y L (ξ₀, lam0) :=
        hΦ_an.differentiableAt.hasFDerivAt.comp (ξ₀, lam0)
          ((hasFDerivAt_const (u₀, s₀) (ξ₀, lam0)).prodMk (hasFDerivAt_id (ξ₀, lam0)))
      rw [hcomp.fderiv]
    rw [hL_eq] at hL0
    -- Component 1: fderiv ℝ (fun ζ => f_R (u₀, ζ)) ξ₀ η = 0
    have hcomp1_eq : (fderiv ℝ Φ_y (ξ₀, lam0) (η, μ)).1 = fderiv ℝ (fun ζ : RVec d => f_R (u₀, ζ)) ξ₀ η := by
      have h1 : HasFDerivAt (fun y : RVec d × ℝ => (Φ_y y).1)
          ((fderiv ℝ (fun ζ : RVec d => f_R (u₀, ζ)) ξ₀).comp (ContinuousLinearMap.fst ℝ (RVec d) ℝ)) (ξ₀, lam0) := by
        have hd : DifferentiableAt ℝ (fun ζ : RVec d => f_R (u₀, ζ)) ξ₀ :=
          hfR_anAt.differentiableAt.comp ξ₀ ((differentiableAt_const u₀).prodMk differentiableAt_id)
        exact hd.hasFDerivAt.comp (ξ₀, lam0) hasFDerivAt_fst
      have h1' : HasFDerivAt (fun y : RVec d × ℝ => (Φ_y y).1)
          ((ContinuousLinearMap.fst ℝ ℝ (RVec d)).comp (fderiv ℝ Φ_y (ξ₀, lam0))) (ξ₀, lam0) :=
        hasFDerivAt_fst.comp (ξ₀, lam0)
          (hΦ_an.differentiableAt.comp (ξ₀, lam0) ((differentiableAt_const _).prodMk differentiableAt_id)).hasFDerivAt
      have heq := h1'.unique h1
      simpa using congrArg (fun f => f (η, μ)) heq
    have h1_zero : fderiv ℝ (fun ζ : RVec d => (F_real u₀ (rToC ζ)).re) ξ₀ η = 0 := by
      rw [← hfR_slice_ev.fderiv_eq, ← hcomp1_eq, hL0]; rfl
    have hdot_s0_η : dotR s₀ η = 0 := by
      have h1 : dotR w₀ η = 0 := (hdot_w₀ η).trans h1_zero
      rw [hw₀_eq_proj, dotR_smul_left] at h1
      have hc_ne : c_proj ≠ 0 := by dsimp [lam0] at hlam0_pos; linarith
      exact (mul_eq_zero.mp h1).resolve_left hc_ne
    -- Component 2: for each i : Fin d, fderiv_ξ (grad_i) ξ₀ η + μ * s₀ i = 0
    have hcomp2_zero : ∀ i : Fin d,
        fderiv ℝ (fun ζ : RVec d => fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1)) ξ₀ η + μ * s₀ i = 0 := by
      intro i
      have h_ev_i : HasFDerivAt (fun y : RVec d × ℝ => (Φ_y y).2 i)
          (((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ (RVec d))).comp
            (fderiv ℝ Φ_y (ξ₀, lam0))) (ξ₀, lam0) := by
        have hdΦ : HasFDerivAt Φ_y (fderiv ℝ Φ_y (ξ₀, lam0)) (ξ₀, lam0) :=
          (hΦ_an.differentiableAt.comp (ξ₀, lam0) ((differentiableAt_const _).prodMk differentiableAt_id)).hasFDerivAt
        exact ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ (RVec d))).hasFDerivAt.comp
          (ξ₀, lam0) hdΦ
      have h_direct : HasFDerivAt (fun y : RVec d × ℝ => (Φ_y y).2 i)
          (((fderiv ℝ (fun ζ : RVec d => fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1)) ξ₀).comp
              (ContinuousLinearMap.fst ℝ (RVec d) ℝ)) +
            s₀ i • (ContinuousLinearMap.snd ℝ (RVec d) ℝ)) (ξ₀, lam0) := by
        have hda : DifferentiableAt ℝ (fun ζ : RVec d => fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1)) ξ₀ := by
          let ev_i : ((ℝ × ℝ) × RVec d →L[ℝ] ℝ) →L[ℝ] ℝ :=
            ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ × ℝ), Pi.single i (1 : ℝ))
          exact (ev_i.differentiableAt.comp _ (hfR_anAt.fderiv.differentiableAt.comp ξ₀
            ((differentiableAt_const u₀).prodMk differentiableAt_id)))
        have ha : HasFDerivAt (fun y : RVec d × ℝ => fderiv ℝ f_R (u₀, y.1) (0, Pi.single i 1))
            ((fderiv ℝ (fun ζ : RVec d => fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1)) ξ₀).comp
              (ContinuousLinearMap.fst ℝ (RVec d) ℝ)) (ξ₀, lam0) := by
          change HasFDerivAt ((fun ζ : RVec d => fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1)) ∘ Prod.fst) _ (ξ₀, lam0)
          exact hda.hasFDerivAt.comp (ξ₀, lam0) hasFDerivAt_fst
        have hb : HasFDerivAt (fun y : RVec d × ℝ => y.2 * s₀ i)
            (s₀ i • ContinuousLinearMap.snd ℝ (RVec d) ℝ) (ξ₀, lam0) := by
          simpa [mul_comm] using (hasFDerivAt_snd (𝕜 := ℝ) (E := RVec d) (F := ℝ) (p := (ξ₀, lam0))).const_mul (s₀ i)
        exact ha.add hb
      have heq := h_ev_i.unique h_direct
      have hval := congrArg (fun f => f (η, μ)) heq
      have hzero : (fderiv ℝ Φ_y (ξ₀, lam0) (η, μ)).2 i = 0 := by rw [hL0]; rfl
      simpa [hzero, mul_comm] using hval.symm
    -- Sum η i * (hcomp2_zero i) to get D²_ξ (F_real u₀) ξ₀ (η, η) = 0!
    have hD2_zero : fderiv ℝ (fun ζ : RVec d => fderiv ℝ (fun ξ : RVec d => (F_real u₀ (rToC ξ)).re) ζ η) ξ₀ η = 0 := by
      have hslice_fd_ev : (fun ζ : RVec d => fderiv ℝ (fun ξ : RVec d => (F_real u₀ (rToC ξ)).re) ζ η) =ᶠ[𝓝 ξ₀]
          fun ζ : RVec d => ∑ i : Fin d, η i * fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1) := by
        have hev_an := hfR_anAt.eventually_analyticAt
        have hslice_an : ∀ᶠ ζ : RVec d in 𝓝 ξ₀, DifferentiableAt ℝ f_R (u₀, ζ) := by
          have hcont : ContinuousAt (fun ζ : RVec d => (u₀, ζ)) ξ₀ :=
            (continuous_const.prodMk continuous_id).continuousAt
          exact (hcont.eventually hev_an).mono fun ζ hζ => hζ.differentiableAt
        filter_upwards [hfR_slice_ev.eventually_nhds, hslice_an] with ζ hζ_eq hζ_diff
        have hζ_eq' : (fun ξ : RVec d => f_R (u₀, ξ)) =ᶠ[𝓝 ζ] (fun ξ : RVec d => (F_real u₀ (rToC ξ)).re) := hζ_eq
        rw [← hζ_eq'.fderiv_eq, hfR_fderiv_ξ u₀ ζ hζ_diff η]
        have hη : ((0 : ℝ × ℝ), η) = ∑ i : Fin d, η i • ((0 : ℝ × ℝ), Pi.single i (1 : ℝ)) := by
          apply Prod.ext
          · apply Prod.ext <;> simp [Prod.fst_sum]
          · funext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hη, map_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      rw [hslice_fd_ev.fderiv_eq]
      have hsum_fd : HasFDerivAt
          (fun ζ : RVec d => ∑ i : Fin d, η i * fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1))
          (∑ i : Fin d, η i • fderiv ℝ (fun ζ : RVec d => fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1)) ξ₀) ξ₀ := by
        refine HasFDerivAt.fun_sum fun i _ => ?_
        let ev_i : ((ℝ × ℝ) × RVec d →L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ × ℝ), Pi.single i (1 : ℝ))
        have hd : DifferentiableAt ℝ (fun ζ : RVec d => fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1)) ξ₀ :=
          ev_i.differentiableAt.comp _ (hfR_anAt.fderiv.differentiableAt.comp ξ₀
            ((differentiableAt_const u₀).prodMk differentiableAt_id))
        exact hd.hasFDerivAt.const_mul (η i)
      rw [hsum_fd.fderiv, sum_apply]
      have htot : ∑ i : Fin d, (η i • fderiv ℝ (fun ζ : RVec d => fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1)) ξ₀) η +
          μ * dotR s₀ η = 0 := by
        unfold dotR; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [smul_apply, smul_eq_mul]
        have hi := hcomp2_zero i
        calc η i * fderiv ℝ (fun ζ => fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1)) ξ₀ η + μ * (s₀ i * η i)
            = η i * (fderiv ℝ (fun ζ => fderiv ℝ f_R (u₀, ζ) (0, Pi.single i 1)) ξ₀ η + μ * s₀ i) := by ring
          _ = 0 := by rw [hi, mul_zero]
      rw [hdot_s0_η, mul_zero, add_zero] at htot
      exact htot
    -- Curvature bound in (R2) forces l2NormR η = 0, hence η = 0 and μ = 0!
    have hcurv := hR2_curv η h1_zero
    rw [hD2_zero] at hcurv
    have hη_norm0 : l2NormR η = 0 := by
      have hsq_le : (l2NormR η) ^ 2 ≤ 0 := by nlinarith [hc_curv_pos]
      have hsq_eq : (l2NormR η) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq_eq
    have hη0 : η = 0 := by
      have hsum : ∑ i : Fin d, (η i) ^ 2 = 0 := by
        have hsq : l2NormR η ^ 2 = 0 := by rw [hη_norm0]; ring
        rw [l2NormR, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (η i))] at hsq
        exact hsq
      funext i
      have hi : (η i) ^ 2 = 0 := by
        linarith [sq_nonneg (η i), Finset.single_le_sum (f := fun j : Fin d => (η j) ^ 2)
          (fun j _ => sq_nonneg (η j)) (Finset.mem_univ i)]
      exact sq_eq_zero_iff.mp hi
    have hμ0 : μ = 0 := by
      have hne_i : ∃ i : Fin d, s₀ i ≠ 0 := by
        by_contra hall; push Not at hall; exact hs₀_ne (funext hall)
      rcases hne_i with ⟨i, hi⟩
      have h2 := hcomp2_zero i
      rw [hη0, map_zero, zero_add] at h2
      exact (mul_eq_zero.mp h2).resolve_right hi
    ext <;> simp [hη0, hμ0]
  have hL_inv : L.IsInvertible := by
    have hfin : Module.finrank ℝ (RVec d × ℝ) = Module.finrank ℝ (ℝ × RVec d) := by
      simp [Module.finrank_prod, add_comm]
    have hbij : Function.Bijective L.toLinearMap :=
      ⟨hL_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin |>.mp hL_inj⟩
    let e : (RVec d × ℝ) ≃ₗ[ℝ] (ℝ × RVec d) := LinearEquiv.ofBijective L.toLinearMap hbij
    let eC : (RVec d × ℝ) ≃L[ℝ] (ℝ × RVec d) := e.toContinuousLinearEquiv
    exact ⟨eC, ContinuousLinearMap.ext fun _ => rfl⟩
  -- Apply the real-analytic Implicit Function Theorem (`AnalyticAt.exists_analyticOnNhd_implicit_of_isInvertible_inr`)!
  obtain ⟨U_ps, V_xl, ψ, hUps_open, hps0_mem, hVxl_open, hxl0_mem, hψ0, hψ_an, hψ_maps, hψ_iff⟩ :=
    hΦ_an.exists_analyticOnNhd_implicit_of_isInvertible_inr hΦ_zero hL_inv
  -- Step 4: Show tau d p.1 p.2 = dotR (ψ p).1 p.2 on an open neighborhood of (u₀, s₀)
  have htau_eq_ev : (fun p : (ℝ × ℝ) × RVec d => tau d p.1 p.2) =ᶠ[𝓝 (u₀, s₀)]
      fun p : (ℝ × ℝ) × RVec d => dotR (ψ p).1 p.2 := by
    have hψ_cont : ContinuousAt ψ (u₀, s₀) := (hψ_an (u₀, s₀) hps0_mem).continuousAt
    have hev_U : ∀ᶠ p : (ℝ × ℝ) × RVec d in 𝓝 (u₀, s₀), p ∈ U_ps := hUps_open.mem_nhds hps0_mem
    have hev_I : ∀ᶠ p : (ℝ × ℝ) × RVec d in 𝓝 (u₀, s₀), p.1 ∈ I :=
      (hI_open.preimage continuous_fst).mem_nhds hu₀_I
    have hev_ρ : ∀ᶠ p : (ℝ × ℝ) × RVec d in 𝓝 (u₀, s₀), l2NormR (![p.1.1, p.1.2] - ![u₀.1, u₀.2]) < ρ_ext := by
      have hc : Continuous (fun p : (ℝ × ℝ) × RVec d => l2NormR (![p.1.1, p.1.2] - ![u₀.1, u₀.2])) := by
        have hrew : (fun p : (ℝ × ℝ) × RVec d => l2NormR (![p.1.1, p.1.2] - ![u₀.1, u₀.2])) =
            fun p => Real.sqrt ((p.1.1 - u₀.1) ^ 2 + (p.1.2 - u₀.2) ^ 2) := by
          funext p; unfold l2NormR; rw [Fin.sum_univ_two]; simp
        rw [hrew]; fun_prop
      exact (isOpen_lt hc continuous_const).mem_nhds (by simp [l2NormR, hρe_pos])
    have hev_lam : ∀ᶠ p : (ℝ × ℝ) × RVec d in 𝓝 (u₀, s₀), 0 < (ψ p).2 := by
      have hc : ContinuousAt (fun p => (ψ p).2) (u₀, s₀) := continuous_snd.continuousAt.comp hψ_cont
      exact hc.eventually (Ioi_mem_nhds (by dsimp only; rw [hψ0]; exact hlam0_pos))
    have hev_r' : ∀ᶠ p : (ℝ × ℝ) × RVec d in 𝓝 (u₀, s₀), l2NormR ((ψ p).1 - ξ₀) < r' := by
      have hc : ContinuousAt (fun p => l2NormR ((ψ p).1 - ξ₀)) (u₀, s₀) :=
        ((by unfold l2NormR; fun_prop : Continuous fun ζ : RVec d => l2NormR (ζ - ξ₀)).continuousAt).comp
          (continuous_fst.continuousAt.comp hψ_cont)
      exact hc.eventually (Iio_mem_nhds (by dsimp only; rw [hψ0]; simp [l2NormR, hr'_pos]))
    have hev_rext : ∀ᶠ p : (ℝ × ℝ) × RVec d in 𝓝 (u₀, s₀), rToC (ψ p).1 ∈ openPolydisc (rToC ξ₀) r_ext := by
      have hopen : IsOpen {ζ : RVec d | rToC ζ ∈ openPolydisc (rToC ξ₀) r_ext} :=
        (isOpen_openPolydisc (rToC ξ₀) r_ext).preimage (by
          rw [continuous_pi_iff]; intro i; exact Complex.continuous_ofReal.comp (continuous_apply i))
      have hc : ContinuousAt (fun p => (ψ p).1) (u₀, s₀) := continuous_fst.continuousAt.comp hψ_cont
      exact hc.eventually (hopen.mem_nhds (by change rToC (ψ (u₀, s₀)).1 ∈ openPolydisc (rToC ξ₀) r_ext; rw [hψ0]; intro i; simpa using hre_pos))
    have hev_an_fR : ∀ᶠ p : (ℝ × ℝ) × RVec d in 𝓝 (u₀, s₀), DifferentiableAt ℝ f_R (p.1, (ψ p).1) := by
      have hc : ContinuousAt (fun p : (ℝ × ℝ) × RVec d => (p.1, (ψ p).1)) (u₀, s₀) :=
        continuous_fst.continuousAt.prodMk (continuous_fst.continuousAt.comp hψ_cont)
      have hev := hfR_anAt.eventually_analyticAt
      have hev' : ∀ᶠ p : (ℝ × ℝ) × RVec d in 𝓝 (u₀, s₀), AnalyticAt ℝ f_R (p.1, (ψ p).1) := by
        refine hc.eventually ?_
        change ∀ᶠ y in 𝓝 (u₀, (ψ (u₀, s₀)).1), AnalyticAt ℝ f_R y
        rw [hψ0]; exact hev
      exact hev'.mono fun p hp => hp.differentiableAt
    filter_upwards [hev_U, hev_I, hev_ρ, hev_lam, hev_r', hev_rext, hev_an_fR] with
      ⟨u, s⟩ hpU huI huρ hlampos hξr' hξrext hdiff_fR
    have hΦ_eq : Φ ((u, s), ψ (u, s)) = (0, 0) := (hψ_iff (u, s) hpU (ψ (u, s)) (hψ_maps (u, s) hpU)).mpr rfl
    set ξ := (ψ (u, s)).1
    set lam := (ψ (u, s)).2
    have hF_zero : (F_real u (rToC ξ)).re = 0 := by
      have h1 : f_R (u, ξ) = 0 := congrArg Prod.fst hΦ_eq
      rw [← hfR_eq_Freal u ξ huρ hξrext, h1]
    have hξ_W : ξ ∈ polarBody d u := by
      have hclosed : IsClosed (polarBody d u) := by
        have heq : polarBody d u = ⋂ y : RVec d, {ζ : RVec d | dotR ζ y ≤ tau d u y} := by
          ext ζ; simp [polarBody]
        rw [heq]; refine isClosed_iInter fun y => isClosed_le ?_ continuous_const
        unfold dotR; fun_prop
      have hcl : ξ ∈ closure (polarBody d u) := frontier_subset_closure ((hR2_signs u huI ξ hξr').2.2.mp hF_zero)
      rwa [hclosed.closure_eq] at hcl
    have hle_tau : dotR ξ s ≤ tau d u s := hξ_W s
    -- Prove tau d u s ≤ dotR ξ s via convexity of polarBody d u and inward normal = -lam • s!
    have hge_tau : tau d u s ≤ dotR ξ s := by
      obtain ⟨ζ₀, hζ₀_W, hζ₀_dot, _⟩ := polarBody_support_exists ext (hI_sub huI) s
      have h0_int : (0 : RVec d) ∈ interior (polarBody d u) :=
        zero_mem_interior_polarBody hd ext (hI_sub huI)
      have hconv_W : Convex ℝ (polarBody d u) := by
        intro x hx y hy a b ha hb hab z
        rw [dotR_add_left, dotR_smul_left, dotR_smul_left]
        calc a * dotR x z + b * dotR y z ≤ a * tau d u z + b * tau d u z :=
              add_le_add (mul_le_mul_of_nonneg_left (hx z) ha) (mul_le_mul_of_nonneg_left (hy z) hb)
          _ = tau d u z := by rw [← add_mul, hab, one_mul]
      have hcombo_int : ∀ {x y : RVec d} {a b : ℝ},
          x ∈ interior (polarBody d u) → y ∈ polarBody d u → 0 < a → 0 ≤ b → a + b = 1 →
          a • x + b • y ∈ interior (polarBody d u) := by
        intro x y a b hx hy ha hb hab
        obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
        rw [mem_interior]
        refine ⟨Metric.ball (a • x + b • y) (a * r), fun z hz => ?_, Metric.isOpen_ball,
          Metric.mem_ball_self (mul_pos ha hr0)⟩
        let x' : RVec d := x + a⁻¹ • (z - (a • x + b • y))
        have hx'_mem : x' ∈ polarBody d u := by
          apply interior_subset; apply hball
          rw [Metric.mem_ball, dist_eq_norm, show x' - x = a⁻¹ • (z - (a • x + b • y)) by dsimp [x']; abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
          have hz' : ‖z - (a • x + b • y)‖ < a * r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          calc a⁻¹ * ‖z - (a • x + b • y)‖ < a⁻¹ * (a * r) := mul_lt_mul_of_pos_left hz' (inv_pos.mpr ha)
            _ = r := by field_simp [ha.ne']
        have hz_eq : z = a • x' + b • y := by
          dsimp [x']; rw [smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]; abel
        rw [hz_eq]; exact hconv_W hx'_mem hy ha.le hb hab
      -- For every α ∈ (0, 1), (1 - α) • ζ₀ ∈ interior (polarBody d u), and so ξ + t ((1-α) ζ₀ - ξ) ∈ interior W_u for small t > 0
      suffices hα : ∀ α : ℝ, 0 < α → α < 1 → dotR ((1 - α) • ζ₀) s ≤ dotR ξ s by
        have htend : Tendsto (fun n : ℕ => dotR ((1 - 1 / ((n : ℝ) + 2)) • ζ₀) s) atTop (𝓝 (dotR ζ₀ s)) := by
          simp_rw [dotR_smul_left]
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            refine this.congr fun n => ?_; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
          have h1 : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / ((n : ℝ) + 2)) * dotR ζ₀ s) atTop
              (𝓝 ((1 - 0) * dotR ζ₀ s)) :=
            (tendsto_const_nhds.sub h0).mul_const (dotR ζ₀ s)
          simpa using h1
        rw [← hζ₀_dot]
        refine le_of_tendsto htend (Eventually.of_forall fun n => hα _ (by positivity) ?_)
        rw [div_lt_one (by positivity)]; linarith
      intro α hα0 hα1
      let ζ := (1 - α) • ζ₀
      have hζ_int : ζ ∈ interior (polarBody d u) := by
        have : ζ = α • (0 : RVec d) + (1 - α) • ζ₀ := by simp [ζ]
        rw [this]
        exact hcombo_int h0_int hζ₀_W hα0 (by linarith) (by ring)
      -- For every t ∈ (0, 1), ξ + t • (ζ - ξ) ∈ interior (polarBody d u)
      have hseg_int : ∀ t : ℝ, 0 < t → t < 1 → ξ + t • (ζ - ξ) ∈ interior (polarBody d u) := by
        intro t ht0 ht1
        have heq : ξ + t • (ζ - ξ) = t • ζ + (1 - t) • ξ := by
          ext i; simp; ring
        rw [heq]
        exact hcombo_int hζ_int hξ_W ht0 (by linarith) (by ring)
      -- For small t > 0, ξ + t • (ζ - ξ) is also in B_R(ξ₀, r') and openPolydisc (rToC ξ₀) r_ext, so f_R(u, ξ + t (ζ - ξ)) > 0!
      have hev_pos_fR : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < f_R (u, ξ + t • (ζ - ξ)) := by
        have hcont_r' : ContinuousAt (fun t : ℝ => l2NormR ((ξ + t • (ζ - ξ)) - ξ₀)) 0 :=
          (by unfold l2NormR; fun_prop : Continuous fun t : ℝ => l2NormR ((ξ + t • (ζ - ξ)) - ξ₀)).continuousAt
        have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, l2NormR ((ξ + t • (ζ - ξ)) - ξ₀) < r' :=
          (hcont_r'.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by simpa using hξr'))
        have hopen_rext : IsOpen {z : RVec d | rToC z ∈ openPolydisc (rToC ξ₀) r_ext} :=
          (isOpen_openPolydisc (rToC ξ₀) r_ext).preimage (by
            rw [continuous_pi_iff]; intro i; exact Complex.continuous_ofReal.comp (continuous_apply i))
        have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, rToC (ξ + t • (ζ - ξ)) ∈ openPolydisc (rToC ξ₀) r_ext := by
          have hcont : ContinuousAt (fun t : ℝ => ξ + t • (ζ - ξ)) 0 := by fun_prop
          exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (hopen_rext.mem_nhds (by simpa using hξrext))
        have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
          nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
        filter_upwards [self_mem_nhdsWithin, h1, h2, h3] with t ht0 htr' htrext ht1
        rw [hfR_eq_Freal u (ξ + t • (ζ - ξ)) huρ htrext]
        exact (hR2_signs u huI (ξ + t • (ζ - ξ)) htr').2.1.mpr (hseg_int t ht0 ht1)
      have hd_fR : HasDerivAt (fun t : ℝ => f_R (u, ξ + t • (ζ - ξ)))
          (fderiv ℝ f_R (u, ξ) (0, ζ - ξ)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => (u, ξ + t • (ζ - ξ))) ((0 : ℝ × ℝ), ζ - ξ) (0 : ℝ) := by
          have h2 : HasDerivAt (fun t : ℝ => ξ + t • (ζ - ξ)) (ζ - ξ) (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ζ - ξ)).const_add ξ
          simpa using ((hasDerivAt_const (0 : ℝ) u).hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
        have hfd0 : HasFDerivAt f_R (fderiv ℝ f_R (u, ξ)) (u, ξ + (0 : ℝ) • (ζ - ξ)) := by
          simpa only [zero_smul, add_zero] using hdiff_fR.hasFDerivAt
        exact hfd0.comp_hasDerivAt (0 : ℝ) hlin
      have hderiv_nn : 0 ≤ fderiv ℝ f_R (u, ξ) (0, ζ - ξ) := by
        have hf0 : f_R (u, ξ) = 0 := congrArg Prod.fst hΦ_eq
        have hslope := hd_fR.tendsto_slope_zero_right
        refine ge_of_tendsto hslope ?_
        filter_upwards [self_mem_nhdsWithin, hev_pos_fR] with t ht0 htf
        simp only [zero_add, zero_smul, add_zero, hf0, sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ht0.le) htf.le
      -- Express fderiv ℝ f_R (u, ξ) (0, ζ - ξ) = -lam * dotR s (ζ - ξ)
      have hgrad_eq : fderiv ℝ f_R (u, ξ) (0, ζ - ξ) = -lam * dotR s (ζ - ξ) := by
        have hvec : ((0 : ℝ × ℝ), ζ - ξ) = ∑ i : Fin d, (ζ - ξ) i • ((0 : ℝ × ℝ), Pi.single i (1 : ℝ)) := by
          apply Prod.ext
          · apply Prod.ext <;> simp [Prod.fst_sum]
          · funext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hvec, map_sum]
        unfold dotR; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul]
        have hi : fderiv ℝ f_R (u, ξ) (0, Pi.single i 1) + lam * s i = 0 :=
          congrFun (congrArg Prod.snd hΦ_eq) i
        have hi' : fderiv ℝ f_R (u, ξ) (0, Pi.single i 1) = -lam * s i := by linarith
        rw [hi']; ring
      rw [hgrad_eq, dotR_sub_right] at hderiv_nn
      rw [dotR_comm, dotR_comm ξ s]
      nlinarith [hlampos]
    exact le_antisymm hge_tau hle_tau
  -- Conclude AnalyticAt ℝ (fun p => tau d p.1 p.2) (u₀, s₀)
  have hdot_an : AnalyticAt ℝ (fun p : (ℝ × ℝ) × RVec d => dotR (ψ p).1 p.2) (u₀, s₀) := by
    have hfun : (fun p : (ℝ × ℝ) × RVec d => dotR (ψ p).1 p.2) =
        ∑ i : Fin d, fun p : (ℝ × ℝ) × RVec d => (ψ p).1 i * p.2 i := by
      funext p; unfold dotR; simp [Finset.sum_apply]
    rw [hfun]
    refine Finset.analyticAt_sum Finset.univ fun i _ => ?_
    let pr : RVec d →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
    have h1 : AnalyticAt ℝ (fun p : (ℝ × ℝ) × RVec d => (ψ p).1 i) (u₀, s₀) :=
      (pr.analyticAt (ψ (u₀, s₀)).1).comp_of_eq
        (analyticAt_fst.comp_of_eq (hψ_an (u₀, s₀) hps0_mem) rfl) rfl
    have h2 : AnalyticAt ℝ (fun p : (ℝ × ℝ) × RVec d => p.2 i) (u₀, s₀) :=
      (pr.analyticAt s₀).comp_of_eq analyticAt_snd rfl
    exact h1.mul h2
  exact hdot_an.congr htau_eq_ev.symm

/-- Helper: `l1NormZ (floorVec n s) / n → l1NormR s` as `n → ∞`. -/
private lemma tendsto_l1NormZ_floorVec_div {d : ℕ} (s : RVec d) :
    Tendsto (fun n : ℕ => (l1NormZ (floorVec n s) : ℝ) / (n : ℝ)) atTop (𝓝 (l1NormR s)) := by
  have hcoord : ∀ i : Fin d,
      Tendsto (fun n : ℕ => (((Int.floor ((n : ℝ) * s i)).natAbs : ℝ)) / (n : ℝ)) atTop (𝓝 |s i|) := by
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfl_le : (Int.floor ((n : ℝ) * s i) : ℝ) ≤ (n : ℝ) * s i := Int.floor_le _
    have hfl_gt : (n : ℝ) * s i - 1 < (Int.floor ((n : ℝ) * s i) : ℝ) := by
      have := Int.lt_floor_add_one ((n : ℝ) * s i); linarith
    have habs_diff : |(Int.floor ((n : ℝ) * s i) : ℝ) - (n : ℝ) * s i| ≤ 1 := by
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hrev : abs (|(Int.floor ((n : ℝ) * s i) : ℝ)| - |(n : ℝ) * s i|) ≤ 1 :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans habs_diff
    have hnatAbs : ((Int.floor ((n : ℝ) * s i)).natAbs : ℝ) = |(Int.floor ((n : ℝ) * s i) : ℝ)| := by
      have hz : ((Int.floor ((n : ℝ) * s i)).natAbs : ℤ) = |Int.floor ((n : ℝ) * s i)| := Int.natCast_natAbs _
      have hr : (((Int.floor ((n : ℝ) * s i)).natAbs : ℤ) : ℝ) = ((|Int.floor ((n : ℝ) * s i)| : ℤ) : ℝ) := by
        exact_mod_cast hz
      simpa only [Int.cast_natCast, Int.cast_abs] using hr
    rw [Real.dist_eq, hnatAbs]
    have hdiv : |(Int.floor ((n : ℝ) * s i) : ℝ)| / (n : ℝ) - |s i| =
        (|(Int.floor ((n : ℝ) * s i) : ℝ)| - |(n : ℝ) * s i|) / (n : ℝ) := by
      rw [abs_mul, abs_of_pos hn_pos, sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
    rw [hdiv, abs_div, abs_of_pos hn_pos]
    have hNlt : (1 / ε : ℝ) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hn)
    calc abs (|(Int.floor ((n : ℝ) * s i) : ℝ)| - |(n : ℝ) * s i|) / (n : ℝ)
        ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hrev hn_pos.le
      _ < ε := by
          rw [div_lt_iff₀ hn_pos]
          have := (div_lt_iff₀ hε).mp hNlt
          linarith
  have hsum : ∀ S : Finset (Fin d),
      Tendsto (fun n : ℕ => ∑ i ∈ S, (((Int.floor ((n : ℝ) * s i)).natAbs : ℝ)) / (n : ℝ))
        atTop (𝓝 (∑ i ∈ S, |s i|)) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp [tendsto_const_nhds]
    | @insert i S hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hcoord i).add ih
  refine (hsum Finset.univ).congr fun n => ?_
  unfold l1NormZ floorVec
  rw [Nat.cast_sum, Finset.sum_div]

/-- **Corollary 4.2(i) (`cr:mono`, Strict monotonicity in the magnetic field).** -/
theorem cor_4_2_i_strict_monotone_field {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {β : ℝ} (hβ : 0 < β) {s : RVec d} (hs : s ∈ unitSphere d) :
    StrictMonoOn (fun h : ℝ => tau d (β, h) s) (Set.Ioi 0) ∧
    StrictAntiOn (fun h : ℝ => tau d (β, h) s) (Set.Iio 0) := by
  have hs_ne : s ≠ 0 := unitSphere_ne_zero hs
  -- Spin-flip symmetry of tau: tau d (β, -h) x = tau d (β, h) x
  have htau_neg : ∀ h : ℝ, tau d (β, -h) s = tau d (β, h) s := by
    intro h; unfold tau; simp_rw [G_inf_neg_field]
  -- Nonnegativity of G_inf for u ∈ nonzeroFieldDomain
  have hG_nn : ∀ (h : ℝ), h ≠ 0 → ∀ x : ZLat d, 0 ≤ G_inf d (β, h) x := by
    intro h hh x
    obtain ⟨L, hL⟩ := ext.lml_tendsto_G (β, h) ⟨hβ, hh⟩ x
    rw [show G_inf d (β, h) x = L from hL.limUnder_eq]
    refine ge_of_tendsto hL (Eventually.of_forall fun n => ?_)
    unfold G_box; split_ifs with hx
    · exact isingSpinCov_singleton_nonneg zero_le_one
        (fun a b _ => by simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]; split_ifs <;> positivity)
        (fun _ => h) _ _
    · exact le_refl 0
  -- Eventual positivity of G_inf d (β, h) (floorVec n s) from tau > 0 and Real.log 0 = 0
  have hev_G_pos : ∀ (h : ℝ), h ≠ 0 → ∀ᶠ n : ℕ in atTop, 0 < G_inf d (β, h) (floorVec n s) := by
    intro h hh
    obtain ⟨T, hT⟩ := ext.ott_thm12_tau_exists (β, h) ⟨hβ, hh⟩ s
    have hT_eq : tau d (β, h) s = T := hT.limUnder_eq
    have ⟨hnn, hzero, _, _⟩ := ext.ott_thm12_tau_norm (β, h) ⟨hβ, hh⟩
    have hT_pos : 0 < T := by
      rw [← hT_eq]
      exact lt_of_le_of_ne (hnn s) (fun h0 => hs_ne ((hzero s).mp h0.symm))
    have hev_pos := hT.eventually (Ioi_mem_nhds hT_pos)
    filter_upwards [hev_pos] with n hn
    rcases lt_or_eq_of_le (hG_nn h hh (floorVec n s)) with hpos | heq
    · exact hpos
    · exfalso; rw [← heq, Real.log_zero, mul_zero] at hn; exact lt_irrefl 0 hn
  -- Monotonicity on (0, ∞) from GHS (`antitoneOn_isingSpinCov_line`)
  have hmono_pos : MonotoneOn (fun h : ℝ => tau d (β, h) s) (Set.Ioi 0) := by
    intro h₁ hh₁ h₂ hh₂ hle
    have hG_anti : ∀ x : ZLat d, G_inf d (β, h₂) x ≤ G_inf d (β, h₁) x := by
      intro x
      obtain ⟨L₁, hL₁⟩ := ext.lml_tendsto_G (β, h₁) ⟨hβ, hh₁.ne'⟩ x
      obtain ⟨L₂, hL₂⟩ := ext.lml_tendsto_G (β, h₂) ⟨hβ, hh₂.ne'⟩ x
      rw [show G_inf d (β, h₁) x = L₁ from hL₁.limUnder_eq,
          show G_inf d (β, h₂) x = L₂ from hL₂.limUnder_eq]
      refine le_of_tendsto_of_tendsto hL₂ hL₁ (Eventually.of_forall fun n => ?_)
      dsimp only [G_box]; split_ifs with hx
      · have hanti := antitoneOn_isingSpinCov_line (V := box d n) (β := 1) zero_le_one
          (J := β • nnAdj (box d n))
          (fun a b _ => by simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]; split_ifs <;> positivity)
          (h := fun _ => 0) (v := fun _ => 1) (fun _ => le_refl 0) (fun _ => zero_le_one)
          ⟨0, hx.1⟩ ⟨x, hx.2⟩
        have hstep := hanti (le_of_lt hh₁) (le_of_lt hh₂) hle
        have h1 : (fun _ : box d n => (0 : ℝ)) + h₁ • (fun _ : box d n => (1 : ℝ)) = fun _ => h₁ := by
          funext _; simp
        have h2 : (fun _ : box d n => (0 : ℝ)) + h₂ • (fun _ : box d n => (1 : ℝ)) = fun _ => h₂ := by
          funext _; simp
        simpa [h1, h2] using hstep
      · exact le_refl 0
    obtain ⟨T₁, hT₁⟩ := ext.ott_thm12_tau_exists (β, h₁) ⟨hβ, hh₁.ne'⟩ s
    obtain ⟨T₂, hT₂⟩ := ext.ott_thm12_tau_exists (β, h₂) ⟨hβ, hh₂.ne'⟩ s
    dsimp only
    rw [show tau d (β, h₁) s = T₁ from hT₁.limUnder_eq,
        show tau d (β, h₂) s = T₂ from hT₂.limUnder_eq]
    refine le_of_tendsto_of_tendsto hT₁ hT₂ ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hev_G_pos h₂ hh₂.ne'] with n hn hG2_pos
    have hlog : Real.log (G_inf d (β, h₂) (floorVec n s)) ≤ Real.log (G_inf d (β, h₁) (floorVec n s)) :=
      Real.log_le_log hG2_pos (hG_anti (floorVec n s))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [div_pos one_pos hn_pos]
  -- Lower bound tau d (β, h) s ≥ Real.log (Real.cosh h) * l1NormR s → +∞
  have hlower : ∀ h : ℝ, 0 < h → Real.log (Real.cosh h) ≤ tau d (β, h) s := by
    intro h hh
    have hl1_ge1 : 1 ≤ l1NormR s := (l2NormR_unitSphere hs).symm ▸ l1NormR_ge_l2NormR s
    have hcosh_gt1 : 1 < Real.cosh h := by
      rw [Real.cosh_eq, Real.exp_neg]
      have hp : 0 < Real.exp h := Real.exp_pos h
      have hgt : 1 < Real.exp h := Real.one_lt_exp_iff.mpr hh
      have hid : Real.exp h + (Real.exp h)⁻¹ - 2 = (Real.exp h - 1) ^ 2 / Real.exp h := by
        field_simp [hp.ne']; ring
      linarith [div_pos (sq_pos_of_pos (by linarith : 0 < Real.exp h - 1)) hp]
    have hlog_nn : 0 ≤ Real.log (Real.cosh h) := (Real.log_pos hcosh_gt1).le
    have hG_upper : ∀ x : ZLat d, G_inf d (β, h) x ≤ ((Real.cosh h) ^ (l1NormZ x))⁻¹ := by
      intro x
      obtain ⟨L, hL⟩ := ext.lml_tendsto_G (β, h) ⟨hβ, hh.ne'⟩ x
      rw [show G_inf d (β, h) x = L from hL.limUnder_eq]
      refine le_of_tendsto hL (Eventually.of_forall fun n => ?_)
      unfold G_box; split_ifs with hx
      · have hnn_coup : IsNNCoupling (box d n) (β • nnAdj (box d n)) := by
          refine ⟨fun i j => by
              simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]
              have hsym : isNearestNeighbor i.1 j.1 ↔ isNearestNeighbor j.1 i.1 :=
                ⟨isNearestNeighbor_symm, isNearestNeighbor_symm⟩
              by_cases h1 : isNearestNeighbor i.1 j.1
              · rw [if_pos h1, if_pos (hsym.mp h1)]
              · rw [if_neg h1, if_neg (fun h2 => h1 (hsym.mpr h2))],
            fun i j => by
              simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]; split_ifs; simpa using hβ.le; simp,
            fun i j hnot => by simp only [Matrix.smul_apply, nnAdj, smul_eq_mul, if_neg hnot, mul_zero]⟩
        have hlem := ext.ott_lem32_finite (box d n) (β • nnAdj (box d n)) hnn_coup h hh ⟨0, hx.1⟩ ⟨x, hx.2⟩
        have hl1_eq : l1NormZ ((0 : ZLat d) - x) = l1NormZ x := by
          unfold l1NormZ; refine Finset.sum_congr rfl fun i _ => by simp
        rwa [hl1_eq] at hlem
      · positivity
    have hbound : Real.log (Real.cosh h) * l1NormR s ≤ tau d (β, h) s := by
      obtain ⟨T, hT⟩ := ext.ott_thm12_tau_exists (β, h) ⟨hβ, hh.ne'⟩ s
      rw [show tau d (β, h) s = T from hT.limUnder_eq]
      have hlhs_tend : Tendsto (fun n : ℕ => Real.log (Real.cosh h) * ((l1NormZ (floorVec n s) : ℝ) / (n : ℝ)))
          atTop (𝓝 (Real.log (Real.cosh h) * l1NormR s)) :=
        (tendsto_l1NormZ_floorVec_div s).const_mul (Real.log (Real.cosh h))
      refine le_of_tendsto_of_tendsto hlhs_tend hT ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hev_G_pos h hh.ne'] with n hn hGpos
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_le : Real.log (G_inf d (β, h) (floorVec n s)) ≤
          -((l1NormZ (floorVec n s) : ℝ) * Real.log (Real.cosh h)) := by
        have h1 := Real.log_le_log hGpos (hG_upper (floorVec n s))
        rwa [Real.log_inv, Real.log_pow] at h1
      have h2 : Real.log (Real.cosh h) * ((l1NormZ (floorVec n s) : ℝ) / (n : ℝ)) =
          -(1 / (n : ℝ)) * (-((l1NormZ (floorVec n s) : ℝ) * Real.log (Real.cosh h))) := by ring
      rw [h2]
      nlinarith [div_pos one_pos hn_pos]
    nlinarith
  -- Real analyticity of h ↦ tau d (β, h) s on (0, ∞) from Theorem 1.1
  have han : AnalyticOnNhd ℝ (fun h : ℝ => tau d (β, h) s) (Set.Ioi 0) := by
    intro h hh
    let f_line : ℝ → (ℝ × ℝ) × RVec d := fun t => ((β, t), s)
    have hmain : AnalyticAt ℝ (fun p : (ℝ × ℝ) × RVec d => tau d p.1 p.2) (f_line h) :=
      thm_1_1_joint_real_analyticity hd ext (β, h) ⟨hβ, hh.ne'⟩ s hs
    have hlin : AnalyticAt ℝ f_line h :=
      (analyticAt_const.prod analyticAt_id).prod analyticAt_const
    exact hmain.comp hlin
  have hstrict_pos : StrictMonoOn (fun h : ℝ => tau d (β, h) s) (Set.Ioi 0) := by
    intro h₁ hh₁ h₂ hh₂ hlt
    have hle := hmono_pos hh₁ hh₂ hlt.le
    rcases lt_or_eq_of_le hle with hstrict | heq
    · exact hstrict
    · exfalso
      -- Constant on (h₁, h₂) => constant on all of (0, ∞) by AnalyticOnNhd identity theorem!
      let m : ℝ := (h₁ + h₂) / 2
      have hm_mem : m ∈ Set.Ioi (0 : ℝ) := by dsimp [m]; change 0 < (h₁ + h₂) / 2; linarith [hh₁.out, hh₂.out]
      have hev : (fun h : ℝ => tau d (β, h) s) =ᶠ[𝓝 m] (fun _ => tau d (β, h₁) s) := by
        have hopen : IsOpen (Set.Ioo h₁ h₂) := isOpen_Ioo
        have hm_ioo : m ∈ Set.Ioo h₁ h₂ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
        refine Filter.eventually_of_mem (hopen.mem_nhds hm_ioo) fun h hh => ?_
        have h1 : tau d (β, h₁) s ≤ tau d (β, h) s := hmono_pos hh₁ (lt_trans hh₁ hh.1) hh.1.le
        have h2 : tau d (β, h) s ≤ tau d (β, h₂) s := hmono_pos (lt_trans hh₁ hh.1) hh₂ hh.2.le
        linarith
      have hconst := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_Ioi (0 : ℝ)).isPreconnected hm_mem hev
      -- Pick h_big > 0 so log (cosh h_big) > tau d (β, h₁) s
      let h_big : ℝ := max 1 (tau d (β, h₁) s + 2)
      have hbig_pos : 0 < h_big := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hbig_eq := hconst hbig_pos
      have hbig_low := hlower h_big hbig_pos
      have hcosh_big : Real.exp (h_big - 1) < Real.cosh h_big := by
        rw [Real.cosh_eq]
        have h1 : Real.exp h_big / 2 < (Real.exp h_big + Real.exp (-h_big)) / 2 := by
          linarith [Real.exp_pos (-h_big)]
        have h2 : Real.exp (h_big - 1) < Real.exp h_big / 2 := by
          rw [Real.exp_sub]
          have he2 : (2 : ℝ) < Real.exp 1 := by
            have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
            linarith
          rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
          nlinarith [Real.exp_pos h_big]
        linarith
      have hlog_big : h_big - 1 < Real.log (Real.cosh h_big) := by
        rw [← Real.log_exp (h_big - 1)]
        exact Real.log_lt_log (Real.exp_pos _) hcosh_big
      have hbig_ge : tau d (β, h₁) s + 2 ≤ h_big := le_max_right _ _
      linarith
  refine ⟨hstrict_pos, ?_⟩
  intro h₁ hh₁ h₂ hh₂ hlt
  dsimp only
  rw [← htau_neg h₁, ← htau_neg h₂]
  have hn1 : -h₁ ∈ Set.Ioi (0 : ℝ) := by change 0 < -h₁; linarith [hh₁.out]
  have hn2 : -h₂ ∈ Set.Ioi (0 : ℝ) := by change 0 < -h₂; linarith [hh₂.out]
  exact hstrict_pos hn2 hn1 (by linarith)

/-! ### Part 3: Zero-field correlation bounds and Corollary 4.2(ii) -/

/-- Spin-flip symmetry at zero external field: `⟨σ_v⟩_{J, 0} = 0`. -/
private lemma isingExpect_spin_zero_field {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (v : V) :
    isingExpect 1 J (fun _ => 0) (isingSpinProd {v}) = 0 := by
  have hwt : ∀ ω : V → Bool,
      isingBoltzmannWeight 1 J (fun _ => 0) (flipConfig ω) =
      isingBoltzmannWeight 1 J (fun _ => 0) ω := by
    intro ω
    unfold isingBoltzmannWeight isingHamiltonian
    congr 2; simp only [zero_mul, Finset.sum_const_zero, sub_zero]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [flipConfig, isingSpin_not]; ring
  have hspin : ∀ ω : V → Bool, isingSpinProd {v} (flipConfig ω) = -isingSpinProd {v} ω := by
    intro ω; simp [isingSpinProd, flipConfig, isingSpin_not]
  let e : (V → Bool) ≃ (V → Bool) :=
    { toFun := flipConfig
      invFun := flipConfig
      left_inv := fun ω => by funext i; simp [flipConfig]
      right_inv := fun ω => by funext i; simp [flipConfig] }
  have hnum : (∑ ω : V → Bool, isingSpinProd {v} ω * isingBoltzmannWeight 1 J (fun _ => 0) ω) = 0 := by
    have h1 : (∑ ω : V → Bool, isingSpinProd {v} ω * isingBoltzmannWeight 1 J (fun _ => 0) ω) =
        ∑ ω : V → Bool, isingSpinProd {v} (e ω) * isingBoltzmannWeight 1 J (fun _ => 0) (e ω) :=
      (Equiv.sum_comp e _).symm
    have h2 : (∑ ω : V → Bool, isingSpinProd {v} (e ω) * isingBoltzmannWeight 1 J (fun _ => 0) (e ω)) =
        -(∑ ω : V → Bool, isingSpinProd {v} ω * isingBoltzmannWeight 1 J (fun _ => 0) ω) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      change isingSpinProd {v} (flipConfig ω) * isingBoltzmannWeight 1 J (fun _ => 0) (flipConfig ω) = _
      rw [hspin, hwt]; ring
    linarith
  rw [isingExpect_eq_sum, div_eq_zero_iff]
  left
  have hsub : @Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)) =
      @Finset.univ (V → Bool) Pi.instFintype :=
    congrArg (@Finset.univ (V → Bool)) (Subsingleton.elim _ _)
  rw [hsub]
  have hcomm : (∑ ω : V → Bool, isingBoltzmannWeight 1 J (fun _ => 0) ω * isingSpinProd {v} ω) =
      ∑ ω : V → Bool, isingSpinProd {v} ω * isingBoltzmannWeight 1 J (fun _ => 0) ω :=
    Finset.sum_congr rfl fun ω _ => mul_comm _ _
  rw [hcomm]; exact hnum

/-- At zero field, the covariance equals the two-spin expectation `⟨σ_u σ_v⟩`. -/
private lemma isingSpinCov_zero_field_eq {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (u v : V) :
    isingSpinCov 1 J (fun _ => 0) {u} {v} =
      isingExpect 1 J (fun _ => 0) (isingSpinProd (if u = v then ∅ else {u, v})) := by
  rw [isingSpinCov_def]
  have h1 : isingExpect 1 J (fun _ => 0) (isingSpinProd {u}) = 0 := isingExpect_spin_zero_field J u
  have h2 : isingExpect 1 J (fun _ => 0) (isingSpinProd {v}) = 0 := isingExpect_spin_zero_field J v
  rw [h1, h2, mul_zero, sub_zero]
  congr 1; funext ω
  split_ifs with huv
  · subst huv; simp [isingSpinProd, ← sq, isingSpin_sq]
  · simp [isingSpinProd, Finset.prod_pair huv]

/-- On a single-edge Ising model with coupling `β` and zero field, `⟨σ_u σ_v⟩ = tanh β`. -/
private lemma isingExpect_single_edge_eq_tanh {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) {u v : V} (huv : u ≠ v) :
    isingExpect 1
      (Matrix.of fun a b : V => if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then β else 0)
      (fun _ => 0) (isingSpinProd {u, v}) = Real.tanh β := by
  let J : Matrix V V ℝ := Matrix.of fun a b => if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then β else 0
  have hH : ∀ ω : V → Bool, isingHamiltonian J (fun _ => 0) ω = -β * (isingSpin (ω u) * isingSpin (ω v)) := by
    intro ω
    unfold isingHamiltonian
    simp only [zero_mul, Finset.sum_const_zero, sub_zero]
    have hsum : (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) =
        2 * (β * (isingSpin (ω u) * isingSpin (ω v))) := by
      have hinner : ∀ i : V, (∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) =
          (if i = u then β * isingSpin (ω u) * isingSpin (ω v) else 0) +
          (if i = v then β * isingSpin (ω v) * isingSpin (ω u) else 0) := by
        intro i
        by_cases hiu : i = u
        · subst hiu
          rw [if_pos rfl, if_neg huv, add_zero]
          rw [Finset.sum_eq_single v]
          · simp [J]
          · intro j _ hjv; simp [J, hjv, huv]
          · intro hv; exact absurd (Finset.mem_univ v) hv
        · by_cases hiv : i = v
          · subst hiv
            rw [if_neg huv.symm, if_pos rfl, zero_add]
            rw [Finset.sum_eq_single u]
            · simp [J]
            · intro j _ hju; simp [J, hju, huv.symm]
            · intro hu; exact absurd (Finset.mem_univ u) hu
          · rw [if_neg hiu, if_neg hiv, add_zero]
            refine Finset.sum_eq_zero fun j _ => by simp [J, hiu, hiv]
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    rw [hsum]; ring
  have hwt : ∀ ω : V → Bool, isingBoltzmannWeight 1 J (fun _ => 0) ω =
      Real.exp (β * (isingSpin (ω u) * isingSpin (ω v))) := by
    intro ω; unfold isingBoltzmannWeight; rw [hH]; ring_nf
  -- Split configs by ω u = ω v vs ω u ≠ ω v via the bijection flipping ω u
  let S_eq : Finset (V → Bool) := Finset.univ.filter (fun ω => ω u = ω v)
  let S_ne : Finset (V → Bool) := Finset.univ.filter (fun ω => ω u ≠ ω v)
  have hcard_eq : S_ne.card = S_eq.card := by
    refine Finset.card_bij (fun ω _ => Function.update ω u (!ω u)) ?_ ?_ ?_
    · intro ω hω
      simp only [S_ne, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      rw [Function.update_self, Function.update_of_ne huv.symm]
      cases h1 : ω u <;> cases h2 : ω v <;> simp_all
    · intro ω₁ _ ω₂ _ heq
      funext x
      by_cases hxu : x = u
      · have h1 := congrFun heq u
        simp only [Function.update_self] at h1
        rw [hxu]
        cases h2 : ω₁ u <;> cases h3 : ω₂ u <;> simp_all
      · have h1 := congrFun heq x
        simpa [Function.update_of_ne hxu] using h1
    · intro ω hω
      refine ⟨Function.update ω u (!ω u), ?_, ?_⟩
      · simp only [S_ne, S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        rw [Function.update_self, Function.update_of_ne huv.symm]
        cases h1 : ω u <;> cases h2 : ω v <;> simp_all
      · funext x
        by_cases hxu : x = u
        · subst hxu; simp
        · simp [Function.update_of_ne hxu]
  have hcard_pos : 0 < (S_eq.card : ℝ) := by
    have hmem : (fun _ : V => true) ∈ S_eq := by simp [S_eq]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
  have hdisj : Disjoint S_eq S_ne := by
    rw [Finset.disjoint_left]; intro ω h1 h2
    simp only [S_eq, S_ne, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2 h1
  have hunion : S_eq ∪ S_ne = Finset.univ := by
    ext ω; simp only [S_eq, S_ne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hprod_eq : ∀ ω ∈ S_eq, isingSpin (ω u) * isingSpin (ω v) = 1 := by
    intro ω hω
    simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [hω, ← sq, isingSpin_sq]
  have hprod_ne : ∀ ω ∈ S_ne, isingSpin (ω u) * isingSpin (ω v) = -1 := by
    intro ω hω
    simp only [S_ne, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    cases h1 : ω u <;> cases h2 : ω v <;> simp_all [isingSpin]
  have hsub : @Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)) =
      @Finset.univ (V → Bool) Pi.instFintype :=
    congrArg (@Finset.univ (V → Bool)) (Subsingleton.elim _ _)
  rw [isingExpect_eq_sum, isingPartition_def, hsub, ← hunion,
      Finset.sum_union hdisj, Finset.sum_union hdisj]
  have hnum_eq : ∑ ω ∈ S_eq, isingBoltzmannWeight 1 J (fun _ => 0) ω * isingSpinProd {u, v} ω =
      (S_eq.card : ℝ) * Real.exp β := by
    calc _ = ∑ _ω ∈ S_eq, Real.exp β := Finset.sum_congr rfl fun ω hω => by
            rw [hwt, isingSpinProd, Finset.prod_pair huv, hprod_eq ω hω]; simp
      _ = (S_eq.card : ℝ) * Real.exp β := by simp
  have hnum_ne : ∑ ω ∈ S_ne, isingBoltzmannWeight 1 J (fun _ => 0) ω * isingSpinProd {u, v} ω =
      -((S_eq.card : ℝ) * Real.exp (-β)) := by
    calc _ = ∑ _ω ∈ S_ne, -Real.exp (-β) := Finset.sum_congr rfl fun ω hω => by
            rw [hwt, isingSpinProd, Finset.prod_pair huv, hprod_ne ω hω]; simp
      _ = (S_ne.card : ℝ) * (-Real.exp (-β)) := by simp
      _ = -((S_eq.card : ℝ) * Real.exp (-β)) := by rw [hcard_eq]; ring
  have hden_eq : ∑ ω ∈ S_eq, isingBoltzmannWeight 1 J (fun _ => 0) ω = (S_eq.card : ℝ) * Real.exp β := by
    calc _ = ∑ _ω ∈ S_eq, Real.exp β := Finset.sum_congr rfl fun ω hω => by
            rw [hwt, hprod_eq ω hω]; simp
      _ = (S_eq.card : ℝ) * Real.exp β := by simp
  have hden_ne : ∑ ω ∈ S_ne, isingBoltzmannWeight 1 J (fun _ => 0) ω = (S_eq.card : ℝ) * Real.exp (-β) := by
    calc _ = ∑ _ω ∈ S_ne, Real.exp (-β) := Finset.sum_congr rfl fun ω hω => by
            rw [hwt, hprod_ne ω hω]; simp
      _ = (S_ne.card : ℝ) * Real.exp (-β) := by simp
      _ = (S_eq.card : ℝ) * Real.exp (-β) := by rw [hcard_eq]
  rw [hnum_eq, hnum_ne, hden_eq, hden_ne, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos_den : 0 < Real.exp β + Real.exp (-β) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  field_simp [hcard_pos.ne', hpos_den.ne']
  ring

/-- Lower bound `G_box d n (β, 0) x ≥ (Real.tanh β) ^ (l1NormZ x)` for `x ∈ box d n` and `β > 0`. -/
private lemma tanh_pow_le_G_box_zero_field {d : ℕ} {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {x : ZLat d} (hx : x ∈ box d n) :
    (Real.tanh β) ^ (l1NormZ x) ≤ G_box d n (β, 0) x := by
  have h0 : (0 : ZLat d) ∈ box d n := by simp [box]
  have hJ_ferro : IsFerromagnetic (β • nnAdj (box d n)) :=
    fun a b _ => by simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]; split_ifs <;> positivity
  have hsub_ge :
      G_box d n (β, 0) x = isingExpect 1 (β • nnAdj (box d n)) (fun _ => 0)
        (isingSpinProd (if (⟨0, h0⟩ : box d n) = ⟨x, hx⟩ then ∅ else {⟨0, h0⟩, ⟨x, hx⟩})) := by
    unfold G_box; rw [dif_pos ⟨h0, hx⟩]
    exact isingSpinCov_zero_field_eq (V := box d n) (β • nnAdj (box d n)) ⟨0, h0⟩ ⟨x, hx⟩
  -- Prove by induction on k = l1NormZ (u.1 - v.1) that for any u, v ∈ box d n,
  -- (Real.tanh β) ^ l1NormZ (u.1 - v.1) ≤ ⟨σ_u σ_v⟩
  have hmain : ∀ (k : ℕ) (u v : box d n), l1NormZ (u.1 - v.1) = k →
      (Real.tanh β) ^ k ≤
        isingExpect 1 (β • nnAdj (box d n)) (fun _ => 0)
          (isingSpinProd (if u = v then ∅ else {u, v})) := by
    intro k
    induction k with
    | zero =>
      intro u v hk
      have huv : u = v := by
        apply Subtype.ext; funext i
        have hi : (u.1 i - v.1 i).natAbs = 0 := by
          have hle : (u.1 i - v.1 i).natAbs ≤ l1NormZ (u.1 - v.1) :=
            Finset.single_le_sum (f := fun j : Fin d => ((u.1 - v.1) j).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        omega
      subst huv
      simp only [pow_zero, ↓reduceIte]
      have h1 : isingExpect 1 (β • nnAdj (box d n)) (fun _ => 0) (isingSpinProd ∅) = 1 := by
        have hsub : @Finset.univ (box d n → Bool) (Fintype.ofFinite (box d n → Bool)) =
            @Finset.univ (box d n → Bool) Pi.instFintype :=
          congrArg (@Finset.univ (box d n → Bool)) (Subsingleton.elim _ _)
        rw [isingExpect_eq_sum, isingPartition_def, hsub]
        have h2 : (∑ ω : box d n → Bool, isingBoltzmannWeight 1 (β • nnAdj (box d n)) (fun _ => 0) ω * isingSpinProd ∅ ω) =
            ∑ ω : box d n → Bool, isingBoltzmannWeight 1 (β • nnAdj (box d n)) (fun _ => 0) ω :=
          Finset.sum_congr rfl fun ω _ => by simp [isingSpinProd]
        rw [h2, ← hsub]
        exact div_self (isingPartition_pos 1 (β • nnAdj (box d n)) (fun _ => 0)).ne'
      rw [h1]
    | succ k ih =>
      intro u v hk
      -- Find a coordinate i₀ where u.1 i₀ ≠ v.1 i₀ and step u.1 one unit closer to v.1!
      have hex_i : ∃ i : Fin d, u.1 i ≠ v.1 i := by
        by_contra h
        push_neg at h
        have : l1NormZ (u.1 - v.1) = 0 := by
          unfold l1NormZ; exact Finset.sum_eq_zero fun i _ => by simp [h i]
        omega
      rcases hex_i with ⟨i₀, hi₀⟩
      let w_vec : ZLat d := fun j =>
        if j = i₀ then (if u.1 i₀ < v.1 i₀ then u.1 i₀ + 1 else u.1 i₀ - 1) else u.1 j
      have hw_mem : w_vec ∈ box d n := by
        simp only [box, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          Finset.mem_Icc] at *
        have hu_mem : ∀ j : Fin d, -(n : ℤ) ≤ u.1 j ∧ u.1 j ≤ (n : ℤ) := by
          intro j; have := u.2; simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at this; exact this j
        have hv_mem : ∀ j : Fin d, -(n : ℤ) ≤ v.1 j ∧ v.1 j ≤ (n : ℤ) := by
          intro j; have := v.2; simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at this; exact this j
        intro j
        by_cases hj : j = i₀
        · subst hj; dsimp [w_vec]; rw [if_pos rfl]
          have := hu_mem j; have := hv_mem j
          split_ifs <;> omega
        · dsimp [w_vec]; rw [if_neg hj]; exact hu_mem j
      let w : box d n := ⟨w_vec, hw_mem⟩
      have huw_nn : isNearestNeighbor u.1 w.1 := by
        unfold isNearestNeighbor l1NormZ
        rw [Finset.sum_eq_single i₀]
        · dsimp [w, w_vec]; simp only [Pi.sub_apply, if_pos rfl]; split_ifs <;> omega
        · intro j _ hj; dsimp [w, w_vec]; simp [hj]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have huw_ne : u ≠ w := by
        intro heq; have := congrArg (fun a : box d n => a.1 i₀) heq
        dsimp [w, w_vec] at this; simp only [if_pos rfl] at this; split_ifs at this <;> omega
      have hwk : l1NormZ (w.1 - v.1) = k := by
        have hdiff : l1NormZ (u.1 - v.1) = l1NormZ (w.1 - v.1) + 1 := by
          unfold l1NormZ
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have hrest : ∑ j ∈ Finset.univ.erase i₀, ((u.1 - v.1) j).natAbs =
              ∑ j ∈ Finset.univ.erase i₀, ((w.1 - v.1) j).natAbs :=
            Finset.sum_congr rfl fun j hj => by
              have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
              dsimp [w, w_vec]; simp [hne]
          rw [hrest]
          have hi_eq : ((u.1 - v.1) i₀).natAbs = ((w.1 - v.1) i₀).natAbs + 1 := by
            dsimp [w, w_vec]; simp only [Pi.sub_apply, if_pos rfl]
            split_ifs <;> omega
          omega
        omega
      -- Single edge lower bound: tanh β ≤ ⟨σ_u σ_w⟩
      have hedge : Real.tanh β ≤ isingExpect 1 (β • nnAdj (box d n)) (fun _ => 0) (isingSpinProd {u, w}) := by
        let J_single : Matrix (box d n) (box d n) ℝ :=
          Matrix.of fun a b => if (a = u ∧ b = w) ∨ (a = w ∧ b = u) then β else 0
        rw [← isingExpect_single_edge_eq_tanh β huw_ne]
        refine isingExpect_isingSpinProd_mono zero_le_one
          (fun a b _ => by dsimp [J_single]; split_ifs <;> positivity)
          (fun a b _ => ?_) (fun _ => le_refl 0) (fun _ => le_refl 0) {u, w}
        dsimp [J_single]
        simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]
        split_ifs with h1 h2
        · linarith
        · exfalso; apply h2
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huw_nn
          · exact isNearestNeighbor_symm huw_nn
        · positivity
        · simp
      -- Griffiths II: ⟨σ_u σ_v⟩ ≥ ⟨σ_u σ_w⟩ * ⟨σ_w σ_v⟩
      have hg2 := isingSpinCov_isingSpinProd_nonneg (V := box d n) zero_le_one hJ_ferro
        (fun _ => le_refl 0) ({u, w} : Finset (box d n)) (if w = v then ∅ else {w, v})
      -- Notice isingSpinProd {u, w} * isingSpinProd (if w = v then ∅ else {w, v}) = isingSpinProd (if u = v then ∅ else {u, v})
      have hprod_id : (fun ω : box d n → Bool =>
          isingSpinProd {u, w} ω * isingSpinProd (if w = v then ∅ else {w, v}) ω) =
          isingSpinProd (if u = v then ∅ else {u, v}) := by
        funext ω
        have huv_ne : u ≠ v := by intro h; subst h; exact hi₀ rfl
        rw [if_neg huv_ne]
        change (∏ i ∈ ({u, w} : Finset (box d n)), isingSpin (ω i)) *
            (∏ i ∈ (if w = v then ∅ else {w, v}), isingSpin (ω i)) =
            ∏ i ∈ ({u, v} : Finset (box d n)), isingSpin (ω i)
        rw [Finset.prod_pair huw_ne, Finset.prod_pair huv_ne]
        split_ifs with hwv
        · rw [hwv]; simp
        · rw [Finset.prod_pair hwv]
          have hsq : isingSpin (ω w) * isingSpin (ω w) = 1 := by rw [← sq, isingSpin_sq]
          calc (isingSpin (ω u) * isingSpin (ω w)) * (isingSpin (ω w) * isingSpin (ω v))
              = isingSpin (ω u) * (isingSpin (ω w) * isingSpin (ω w)) * isingSpin (ω v) := by ring
            _ = isingSpin (ω u) * isingSpin (ω v) := by rw [hsq, mul_one]
      have hmult : isingExpect 1 (β • nnAdj (box d n)) (fun _ => 0) (isingSpinProd {u, w}) *
          isingExpect 1 (β • nnAdj (box d n)) (fun _ => 0) (isingSpinProd (if w = v then ∅ else {w, v})) ≤
          isingExpect 1 (β • nnAdj (box d n)) (fun _ => 0) (isingSpinProd (if u = v then ∅ else {u, v})) := by
        rw [← hprod_id]; linarith
      have htanh_nn : 0 ≤ Real.tanh β := tanh_nonneg_of_nonneg hβ.le
      calc (Real.tanh β) ^ (k + 1)
          = Real.tanh β * (Real.tanh β) ^ k := by rw [pow_succ']
        _ ≤ isingExpect 1 (β • nnAdj (box d n)) (fun _ => 0) (isingSpinProd {u, w}) *
            isingExpect 1 (β • nnAdj (box d n)) (fun _ => 0) (isingSpinProd (if w = v then ∅ else {w, v})) :=
            mul_le_mul hedge (ih w v hwk) (pow_nonneg htanh_nn k)
              (le_trans htanh_nn hedge)
        _ ≤ _ := hmult
  rw [hsub_ge]
  have hl1 : l1NormZ ((0 : ZLat d) - x) = l1NormZ x := by
    unfold l1NormZ; refine Finset.sum_congr rfl fun i _ => by simp
  have hspec := hmain (l1NormZ ((0 : ZLat d) - x)) ⟨0, h0⟩ ⟨x, hx⟩ rfl
  rwa [hl1] at hspec

/-- Step helper for high-temperature walk counting on `ℤ^d`. -/
private def latticeStep {d : ℕ} (z : ZLat d) (st : Fin d × Bool) : ZLat d :=
  fun i => if i = st.1 then (if st.2 then z i + 1 else z i - 1) else z i

/-- Edge set traced by a walk of length `L` starting at `z : ZLat d`. -/
private def traceWalkEdges {d : ℕ} (z : ZLat d) : ∀ L : ℕ, (Fin L → Fin d × Bool) → Finset (Sym2 (ZLat d))
  | 0, _ => ∅
  | L + 1, w =>
    let z' := latticeStep z (w 0)
    insert s(z, z') (traceWalkEdges z' L (Fin.tail w))

/-- Every nearest-neighbor pair `(z₁, z₂)` is related by some `st : Fin d × Bool`. -/
private lemma exists_latticeStep_of_isNN {d : ℕ} {z₁ z₂ : ZLat d} (h : isNearestNeighbor z₁ z₂) :
    ∃ st : Fin d × Bool, z₂ = latticeStep z₁ st := by
  have h1 : ∑ i : Fin d, (z₁ i - z₂ i).natAbs = 1 := h
  have hex : ∃ i : Fin d, (z₁ i - z₂ i).natAbs = 1 := by
    by_contra hall; push_neg at hall
    have h0 : ∀ i : Fin d, (z₁ i - z₂ i).natAbs = 0 := by
      intro i
      have hle : (z₁ i - z₂ i).natAbs ≤ ∑ j : Fin d, (z₁ j - z₂ j).natAbs :=
        Finset.single_le_sum (f := fun j => (z₁ j - z₂ j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have := hall i; omega
    have : ∑ i : Fin d, (z₁ i - z₂ i).natAbs = 0 := Finset.sum_eq_zero fun i _ => h0 i
    omega
  rcases hex with ⟨i₀, hi₀⟩
  have hother : ∀ j : Fin d, j ≠ i₀ → z₂ j = z₁ j := by
    intro j hj
    have hsum := Finset.add_sum_erase (s := Finset.univ) (f := fun i => (z₁ i - z₂ i).natAbs) (Finset.mem_univ i₀)
    have hrest0 : ∑ i ∈ Finset.univ.erase i₀, (z₁ i - z₂ i).natAbs = 0 := by omega
    have hj0 : (z₁ j - z₂ j).natAbs = 0 :=
      (Finset.sum_eq_zero_iff.mp hrest0) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    omega
  refine ⟨(i₀, decide (z₁ i₀ < z₂ i₀)), ?_⟩
  funext j
  by_cases hj : j = i₀
  · subst hj
    by_cases hlt : z₁ j < z₂ j
    · simp only [latticeStep, if_pos rfl, decide_eq_true_eq.mpr hlt, ↓reduceIte]; omega
    · simp only [latticeStep, if_pos rfl, decide_eq_false_iff_not.mpr hlt, Bool.false_eq_true, ↓reduceIte]; omega
  · dsimp [latticeStep]; rw [if_neg hj]; exact hother j hj

/-- Parity helper for extending a trail by one edge `s(a, c)`. -/
private lemma odd_deg_insert_edge {α : Type*} [DecidableEq α] {a c b v : α} {k : ℕ}
    (hac : a ≠ c) (hk : Odd k ↔ (c ≠ b ∧ (v = c ∨ v = b))) :
    Odd (k + (if v = a then 1 else 0) + (if v = c then 1 else 0)) ↔ (a ≠ b ∧ (v = a ∨ v = b)) := by
  have hk_mod : (k % 2 = 1) ↔ (c ≠ b ∧ (v = c ∨ v = b)) := by
    simpa [Nat.odd_iff] using hk
  rw [Nat.odd_iff]
  by_cases hva : v = a
  · have hvc : v ≠ c := hva ▸ hac
    rw [if_pos hva, if_neg hvc, add_zero]
    by_cases hab : a = b
    · have hvb : v = b := hva.trans hab
      have hcb : c ≠ b := hab ▸ hac.symm
      have h1 : k % 2 = 1 := hk_mod.mpr ⟨hcb, Or.inr hvb⟩
      have h2 : ¬ (a ≠ b ∧ (v = a ∨ v = b)) := fun h => h.1 hab
      exact iff_of_false (by omega) h2
    · have hvb : v ≠ b := fun h => hab (hva.symm.trans h)
      have h1 : k % 2 ≠ 1 := fun h => by
        rcases (hk_mod.mp h).2 with h' | h'
        · exact hvc h'
        · exact hvb h'
      have h2 : a ≠ b ∧ (v = a ∨ v = b) := ⟨hab, Or.inl hva⟩
      exact iff_of_true (by omega) h2
  · by_cases hvc : v = c
    · rw [if_neg hva, add_zero, if_pos hvc]
      by_cases hcb : c = b
      · have hab : a ≠ b := hcb ▸ hac
        have hvb : v = b := hvc.trans hcb
        have h1 : k % 2 ≠ 1 := fun h => (hk_mod.mp h).1 hcb
        have h2 : a ≠ b ∧ (v = a ∨ v = b) := ⟨hab, Or.inr hvb⟩
        exact iff_of_true (by omega) h2
      · have h1 : k % 2 = 1 := hk_mod.mpr ⟨hcb, Or.inl hvc⟩
        have hvb : v ≠ b := fun h => hcb (hvc.symm.trans h)
        have h2 : ¬ (a ≠ b ∧ (v = a ∨ v = b)) := fun h => by
          rcases h.2 with h' | h'
          · exact hva h'
          · exact hvb h'
        exact iff_of_false (by omega) h2
    · rw [if_neg hva, if_neg hvc, add_zero, add_zero]
      by_cases hvb : v = b
      · have hab : a ≠ b := fun h => hva (hvb.trans h.symm)
        have hcb : c ≠ b := fun h => hvc (hvb.trans h.symm)
        have h1 : k % 2 = 1 := hk_mod.mpr ⟨hcb, Or.inr hvb⟩
        have h2 : a ≠ b ∧ (v = a ∨ v = b) := ⟨hab, Or.inr hvb⟩
        exact iff_of_true h1 h2
      · have h1 : k % 2 ≠ 1 := fun h => by
          rcases (hk_mod.mp h).2 with h' | h'
          · exact hvc h'
          · exact hvb h'
        have h2 : ¬ (a ≠ b ∧ (v = a ∨ v = b)) := fun h => by
          rcases h.2 with h' | h'
          · exact hva h'
          · exact hvb h'
        exact iff_of_false h1 h2

/-- High-temperature upper bound on `G_box d n (β, 0) x` via the `tanh` expansion:
when `0 < β` and `2 * d * Real.tanh β < 1`, for `x ≠ 0`,
`G_box d n (β, 0) x ≤ (2 * d * Real.tanh β) ^ (l1NormZ x) / (1 - 2 * d * Real.tanh β)`. -/
private lemma G_box_zero_field_high_temp_le {d n : ℕ} {β : ℝ} (hβ : 0 < β)
    (hsmall : 2 * (d : ℝ) * Real.tanh β < 1) {x : ZLat d} (hx_ne : x ≠ 0) :
    G_box d n (β, 0) x ≤ (2 * (d : ℝ) * Real.tanh β) ^ (l1NormZ x) / (1 - 2 * (d : ℝ) * Real.tanh β) := by
  classical
  have ht_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have hq_nn : 0 ≤ 2 * (d : ℝ) * Real.tanh β := by positivity
  unfold G_box
  split_ifs with hx
  swap
  · exact div_nonneg (pow_nonneg hq_nn _) (by linarith)
  let V := box d n
  let u0 : V := ⟨0, hx.1⟩
  let ux : V := ⟨x, hx.2⟩
  have hu_ne : u0 ≠ ux := fun h => hx_ne (congrArg Subtype.val h).symm
  rw [isingSpinCov_zero_field_eq, if_neg hu_ne]
  -- Nearest-neighbor edge set E ⊂ Sym2 V
  have hnn_symm : ∀ a b : V, isNearestNeighbor a.1 b.1 ↔ isNearestNeighbor b.1 a.1 :=
    fun _ _ => ⟨isNearestNeighbor_symm, isNearestNeighbor_symm⟩
  let isNNEdge : Sym2 V → Prop := Sym2.lift ⟨fun a b => isNearestNeighbor a.1 b.1, fun a b => propext (hnn_symm a b)⟩
  let E : Finset (Sym2 V) := Finset.univ.filter isNNEdge
  have hE_not_diag : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, isNNEdge, Sym2.lift_mk] at he
      rw [Sym2.mk_isDiag_iff]; intro hab; subst hab
      unfold isNearestNeighbor l1NormZ at he; simp at he
  -- Rewrite Hamiltonian as -∑ e ∈ E, β * edgeSpinProd ω e
  have hH_edges : ∀ ω : V → Bool,
      isingHamiltonian (β • nnAdj V) (fun _ => 0) ω = -∑ e ∈ E, β * edgeSpinProd ω e := by
    intro ω
    unfold isingHamiltonian
    simp only [zero_mul, Finset.sum_const_zero, sub_zero]
    have hsum : (∑ i : V, ∑ j : V, (β • nnAdj V) i j * isingSpin (ω i) * isingSpin (ω j)) =
        2 * ∑ e ∈ E, β * edgeSpinProd ω e := by
      rw [← Fintype.sum_prod_type']
      have hmaps : ∀ p ∈ (Finset.univ : Finset (V × V)).filter (fun p => isNearestNeighbor p.1.1 p.2.1),
          s(p.1, p.2) ∈ E := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, isNNEdge, Sym2.lift_mk]
        exact hp
      have hfilt : (∑ p : V × V, (β • nnAdj V) p.1 p.2 * isingSpin (ω p.1) * isingSpin (ω p.2)) =
          ∑ p ∈ Finset.univ.filter (fun p : V × V => isNearestNeighbor p.1.1 p.2.1),
            β * edgeSpinProd ω s(p.1, p.2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Matrix.smul_apply, nnAdj, smul_eq_mul, edgeSpinProd_mk]
        split_ifs <;> ring
      rw [hfilt, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hab_nn : isNearestNeighbor a.1 b.1 := by
          simpa [E, isNNEdge] using he
        have hab_ne : a ≠ b := by
          intro h; subst h; unfold isNearestNeighbor l1NormZ at hab_nn; simp at hab_nn
        have hfib : (Finset.univ.filter (fun p : V × V => isNearestNeighbor p.1.1 p.2.1)).filter
            (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨p1, p2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · rw [h1, h2]; exact ⟨hab_nn, Or.inl ⟨rfl, rfl⟩⟩
            · rw [h1, h2]; exact ⟨(hnn_symm a b).mp hab_nn, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfib, Finset.sum_pair (fun h => hab_ne (congrArg Prod.fst h))]
        simp only [edgeSpinProd_mk]; ring
    rw [hsum]; ring
  -- Tanh expansion of Boltzmann weight
  let t : ℝ := Real.tanh β
  have hexp_tanh : ∀ (s_val : ℝ), s_val = 1 ∨ s_val = -1 →
      Real.exp (β * s_val) = Real.cosh β * (1 + t * s_val) := by
    intro s_val hs
    dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh]
    have hcp : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
    rcases hs with rfl | rfl
    · rw [mul_one, mul_one, mul_add, mul_one, mul_div_cancel₀ _ hcp, Real.cosh_add_sinh]
    · rw [mul_neg_one, mul_neg_one, mul_add, mul_one, mul_neg, mul_div_cancel₀ _ hcp]
      rw [← sub_eq_add_neg, Real.cosh_sub_sinh]
  have hwt_expand : ∀ ω : V → Bool,
      isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => 0) ω =
      (Real.cosh β) ^ E.card * ∑ A ∈ E.powerset, t ^ A.card * ∏ e ∈ A, edgeSpinProd ω e := by
    intro ω
    unfold isingBoltzmannWeight
    rw [hH_edges, neg_one_mul, neg_neg, Real.exp_sum]
    have hprod1 : (∏ e ∈ E, Real.exp (β * edgeSpinProd ω e)) =
        ∏ e ∈ E, (Real.cosh β * (1 + t * edgeSpinProd ω e)) := by
      refine Finset.prod_congr rfl fun e _ => hexp_tanh (edgeSpinProd ω e) ?_
      induction e using Sym2.ind with
      | _ a b =>
        simp only [edgeSpinProd_mk]
        cases ω a <;> cases ω b <;> simp [isingSpin]
    rw [hprod1, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_one_add]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  -- Degree of vertex v in edge set A ⊆ E
  let deg (A : Finset (Sym2 V)) (v : V) : ℕ := (A.filter (fun e => v ∈ e)).card
  have hprod_deg : ∀ A ∈ E.powerset, ∀ ω : V → Bool,
      (∏ e ∈ A, edgeSpinProd ω e) = ∏ v : V, isingSpin (ω v) ^ deg A v := by
    intro A hA ω
    have hnd : ∀ e ∈ A, ¬ e.IsDiag := fun e he => hE_not_diag e (Finset.mem_powerset.mp hA he)
    induction A using Finset.induction_on with
    | empty => simp [deg]
    | @insert e A heA ih =>
      have hnd_e : ¬ e.IsDiag := hnd e (Finset.mem_insert_self e A)
      have hA_sub : A ∈ E.powerset := Finset.mem_powerset.mpr
        (fun x hx => Finset.mem_powerset.mp hA (Finset.mem_insert_of_mem hx))
      rw [Finset.prod_insert heA, ih hA_sub (fun x hx => hnd x (Finset.mem_insert_of_mem hx))]
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := by rwa [Sym2.mk_isDiag_iff] at hnd_e
        have hdeg_ins : ∀ v : V, deg (insert s(a, b) A) v =
            deg A v + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
          intro v
          dsimp [deg]
          rw [Finset.filter_insert]
          by_cases hva : v = a
          · subst hva
            rw [if_pos (Sym2.mem_mk_left v b), Finset.card_insert_of_notMem (fun h => heA (Finset.mem_filter.mp h).1)]
            rw [if_pos rfl, if_neg hab]
          · by_cases hvb : v = b
            · subst hvb
              rw [if_pos (Sym2.mem_mk_right a v), Finset.card_insert_of_notMem (fun h => heA (Finset.mem_filter.mp h).1)]
              rw [if_neg hva, if_pos rfl]
            · have hnot : v ∉ s(a, b) := by simp [Sym2.mem_iff, hva, hvb]
              rw [if_neg hnot, if_neg hva, if_neg hvb]; omega
        simp_rw [hdeg_ins, pow_add, Finset.prod_mul_distrib]
        have hpa : (∏ v : V, isingSpin (ω v) ^ (if v = a then 1 else 0)) = isingSpin (ω a) := by
          rw [Finset.prod_eq_single a]
          · simp
          · intro v _ hva; simp [hva]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        have hpb : (∏ v : V, isingSpin (ω v) ^ (if v = b then 1 else 0)) = isingSpin (ω b) := by
          rw [Finset.prod_eq_single b]
          · simp
          · intro v _ hvb; simp [hvb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        rw [hpa, hpb, edgeSpinProd_mk]; ring
  -- Spin sum orthogonality
  have hsum_spin : ∀ (S : Finset V) (A : Finset (Sym2 V)), A ∈ E.powerset →
      (∑ ω : V → Bool, isingSpinProd S ω * ∏ e ∈ A, edgeSpinProd ω e) =
      if ∀ v : V, Odd (deg A v) ↔ v ∈ S then (2 : ℝ) ^ Fintype.card V else 0 := by
    intro S A hA
    have hrew : ∀ ω : V → Bool, isingSpinProd S ω * ∏ e ∈ A, edgeSpinProd ω e =
        ∏ v : V, isingSpin (ω v) ^ (deg A v + if v ∈ S then 1 else 0) := by
      intro ω
      rw [hprod_deg A hA ω, isingSpinProd]
      have hS_prod : (∏ v ∈ S, isingSpin (ω v)) = ∏ v : V, isingSpin (ω v) ^ (if v ∈ S then 1 else 0) := by
        rw [← Finset.prod_subset (Finset.subset_univ S)]
        · refine Finset.prod_congr rfl fun v hv => by simp [hv]
        · intro v _ hv; simp [hv]
      rw [hS_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => by rw [pow_add]; ring
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun v b => isingSpin b ^ (deg A v + if v ∈ S then 1 else 0))]
    have hfac : ∀ k : ℕ, (∑ b : Bool, isingSpin b ^ k) = if Even k then (2 : ℝ) else 0 := by
      intro k
      rw [Fintype.sum_bool]
      simp only [isingSpin, if_true, Bool.false_eq_true, if_false, one_pow]
      by_cases hk : Even k
      · rw [if_pos hk, hk.neg_one_pow]; norm_num
      · rw [if_neg hk, (Nat.not_even_iff_odd.mp hk).neg_one_pow]; norm_num
    simp_rw [hfac]
    have hiff : (∀ v : V, Even (deg A v + if v ∈ S then 1 else 0)) ↔ (∀ v : V, Odd (deg A v) ↔ v ∈ S) := by
      refine forall_congr' fun v => ?_
      by_cases hv : v ∈ S
      · simp [hv, Nat.even_add_one, Nat.not_even_iff_odd]
      · simp [hv, Nat.not_odd_iff_even]
    by_cases hcond : ∀ v : V, Odd (deg A v) ↔ v ∈ S
    · rw [if_pos hcond]
      have hev := hiff.mpr hcond
      calc (∏ v : V, if Even (deg A v + if v ∈ S then 1 else 0) then (2 : ℝ) else 0)
          = ∏ _v : V, (2 : ℝ) := Finset.prod_congr rfl fun v _ => if_pos (hev v)
        _ = (2 : ℝ) ^ Fintype.card V := by simp
    · rw [if_neg hcond]
      have hnot := mt hiff.mp hcond
      push_neg at hnot
      rcases hnot with ⟨v₀, hv₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ v₀) (if_neg (Nat.not_even_iff_odd.mpr hv₀))
  -- Express G_box as ratio of powerset sums
  let N_set : Finset (Finset (Sym2 V)) := E.powerset.filter (fun A => ∀ v : V, Odd (deg A v) ↔ v ∈ ({u0, ux} : Finset V))
  let D_set : Finset (Finset (Sym2 V)) := E.powerset.filter (fun B => ∀ v : V, Even (deg B v))
  have hD_pos : 0 < ∑ B ∈ D_set, t ^ B.card := by
    have h0_mem : (∅ : Finset (Sym2 V)) ∈ D_set := by
      simp only [D_set, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and, deg]
      intro v; simp
    have h1 : (1 : ℝ) ≤ ∑ B ∈ D_set, t ^ B.card := by
      simpa using Finset.single_le_sum (f := fun B : Finset (Sym2 V) => t ^ B.card)
        (fun B _ => pow_nonneg ht_pos.le _) h0_mem
    linarith
  have hratio : isingExpect 1 (β • nnAdj V) (fun _ => 0) (isingSpinProd {u0, ux}) =
      (∑ A ∈ N_set, t ^ A.card) / (∑ B ∈ D_set, t ^ B.card) := by
    have hsub : @Finset.univ (V → Bool) (Fintype.ofFinite (V → Bool)) =
        @Finset.univ (V → Bool) Pi.instFintype :=
      congrArg (@Finset.univ (V → Bool)) (Subsingleton.elim _ _)
    rw [isingExpect_eq_sum, isingPartition_def, hsub]
    have hnum_eq : (∑ ω : V → Bool, isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => 0) ω * isingSpinProd {u0, ux} ω) =
        ((Real.cosh β) ^ E.card * (2 : ℝ) ^ Fintype.card V) * ∑ A ∈ N_set, t ^ A.card := by
      have hcomm : (∑ ω : V → Bool, isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => 0) ω * isingSpinProd {u0, ux} ω) =
          ∑ ω : V → Bool, isingSpinProd {u0, ux} ω * isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => 0) ω :=
        Finset.sum_congr rfl fun ω _ => mul_comm _ _
      rw [hcomm]
      have hfactor : (∑ ω : V → Bool, isingSpinProd {u0, ux} ω * isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => 0) ω) =
          (Real.cosh β) ^ E.card * ∑ A ∈ E.powerset,
            ∑ ω : V → Bool, isingSpinProd {u0, ux} ω * (t ^ A.card * ∏ e ∈ A, edgeSpinProd ω e) := by
        calc (∑ ω : V → Bool, isingSpinProd {u0, ux} ω * isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => 0) ω)
            = ∑ ω : V → Bool, (Real.cosh β) ^ E.card *
                ∑ A ∈ E.powerset, isingSpinProd {u0, ux} ω * (t ^ A.card * ∏ e ∈ A, edgeSpinProd ω e) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [hwt_expand, ← mul_assoc, mul_comm (isingSpinProd {u0, ux} ω), mul_assoc, Finset.mul_sum]
          _ = (Real.cosh β) ^ E.card * ∑ ω : V → Bool,
                ∑ A ∈ E.powerset, isingSpinProd {u0, ux} ω * (t ^ A.card * ∏ e ∈ A, edgeSpinProd ω e) :=
              (Finset.mul_sum _ _ _).symm
          _ = (Real.cosh β) ^ E.card * ∑ A ∈ E.powerset,
                ∑ ω : V → Bool, isingSpinProd {u0, ux} ω * (t ^ A.card * ∏ e ∈ A, edgeSpinProd ω e) := by
              rw [Finset.sum_comm]
      rw [hfactor]
      have hinner : ∀ A ∈ E.powerset,
          (∑ ω : V → Bool, isingSpinProd {u0, ux} ω * (t ^ A.card * ∏ e ∈ A, edgeSpinProd ω e)) =
          if ∀ v : V, Odd (deg A v) ↔ v ∈ ({u0, ux} : Finset V) then
            (2 : ℝ) ^ Fintype.card V * t ^ A.card else 0 := by
        intro A hA
        have hpull : (∑ ω : V → Bool, isingSpinProd {u0, ux} ω * (t ^ A.card * ∏ e ∈ A, edgeSpinProd ω e)) =
            t ^ A.card * ∑ ω : V → Bool, isingSpinProd {u0, ux} ω * ∏ e ∈ A, edgeSpinProd ω e := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hpull, hsum_spin {u0, ux} A hA]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum, mul_assoc]
    have hden_eq : (∑ ω : V → Bool, isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => 0) ω) =
        ((Real.cosh β) ^ E.card * (2 : ℝ) ^ Fintype.card V) * ∑ B ∈ D_set, t ^ B.card := by
      have hfactor : (∑ ω : V → Bool, isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => 0) ω) =
          (Real.cosh β) ^ E.card * ∑ B ∈ E.powerset,
            ∑ ω : V → Bool, t ^ B.card * ∏ e ∈ B, edgeSpinProd ω e := by
        calc (∑ ω : V → Bool, isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => 0) ω)
            = ∑ ω : V → Bool, (Real.cosh β) ^ E.card *
                ∑ B ∈ E.powerset, t ^ B.card * ∏ e ∈ B, edgeSpinProd ω e :=
              Finset.sum_congr rfl fun ω _ => hwt_expand ω
          _ = (Real.cosh β) ^ E.card * ∑ ω : V → Bool,
                ∑ B ∈ E.powerset, t ^ B.card * ∏ e ∈ B, edgeSpinProd ω e :=
              (Finset.mul_sum _ _ _).symm
          _ = (Real.cosh β) ^ E.card * ∑ B ∈ E.powerset,
                ∑ ω : V → Bool, t ^ B.card * ∏ e ∈ B, edgeSpinProd ω e := by
              rw [Finset.sum_comm]
      rw [hfactor]
      have hinner : ∀ B ∈ E.powerset,
          (∑ ω : V → Bool, t ^ B.card * ∏ e ∈ B, edgeSpinProd ω e) =
          if ∀ v : V, Even (deg B v) then (2 : ℝ) ^ Fintype.card V * t ^ B.card else 0 := by
        intro B hB
        have hpull : (∑ ω : V → Bool, t ^ B.card * ∏ e ∈ B, edgeSpinProd ω e) =
            t ^ B.card * ∑ ω : V → Bool, isingSpinProd ∅ ω * ∏ e ∈ B, edgeSpinProd ω e := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by simp [isingSpinProd]
        rw [hpull, hsum_spin ∅ B hB]
        have hiff : (∀ v : V, Odd (deg B v) ↔ v ∈ (∅ : Finset V)) ↔ (∀ v : V, Even (deg B v)) := by
          simp [Nat.not_odd_iff_even]
        by_cases hcond : ∀ v : V, Even (deg B v)
        · rw [if_pos (hiff.mpr hcond), if_pos hcond]; ring
        · rw [if_neg (mt hiff.mp hcond), if_neg hcond, mul_zero]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum, mul_assoc]
    rw [hnum_eq, hden_eq]
    have hc_pos : 0 < (Real.cosh β) ^ E.card * (2 : ℝ) ^ Fintype.card V := by
      exact mul_pos (pow_pos (Real.cosh_pos β) _) (by positivity)
    exact mul_div_mul_left _ _ hc_pos.ne'
  rw [hratio]
  -- For every A ∈ N_set, extract a simple path γ ⊆ A from u0 to ux, encoded by (L, word, B = A \ γ)
  have hex_decomp : ∀ A ∈ N_set,
      ∃ (L : ℕ) (w : Fin L → Fin d × Bool) (B : Finset (Sym2 V)),
        l1NormZ x ≤ L ∧ L ≤ E.card ∧ B ∈ D_set ∧ A.card = L + B.card ∧
        A.image (Sym2.map Subtype.val) = traceWalkEdges (0 : ZLat d) L w ∪ B.image (Sym2.map Subtype.val) := by
    intro A hA
    have hA_sub : A ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hA_deg : ∀ v : V, Odd (deg A v) ↔ v ∈ ({u0, ux} : Finset V) := (Finset.mem_filter.mp hA).2
    -- Build SimpleGraph H_A with edge set A
    let H : SimpleGraph V :=
      { Adj := fun a b => s(a, b) ∈ A
        symm := ⟨fun a b hab => by rwa [Sym2.eq_swap]⟩
        loopless := ⟨fun a ha => hE_not_diag s(a, a) (hA_sub ha) (Sym2.mk_isDiag_iff.mpr rfl)⟩ }
    -- Prove H.Reachable u0 ux by component degree sum parity
    have hreach : H.Reachable u0 ux := by
      by_contra hnot
      let K : Finset V := Finset.univ.filter (fun v : V => H.Reachable u0 v)
      have hu0_K : u0 ∈ K := by simp [K, SimpleGraph.Reachable.refl]
      have hux_K : ux ∉ K := by simpa [K] using hnot
      have hsum_even : Even (∑ v ∈ K, deg A v) := by
        have hswap : (∑ v ∈ K, deg A v) = ∑ e ∈ A, (K.filter (fun v => v ∈ e)).card := by
          dsimp [deg]
          simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
        rw [hswap]
        refine Finset.even_sum _ fun e he => ?_
        induction e using Sym2.ind with
        | _ a b =>
          have hab_adj : H.Adj a b := he
          have hab_ne : a ≠ b := H.ne_of_adj hab_adj
          have hab_K : a ∈ K ↔ b ∈ K := by
            simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.trans hab_adj.reachable, fun h => h.trans hab_adj.symm.reachable⟩
          by_cases haK : a ∈ K
          · have hbK : b ∈ K := hab_K.mp haK
            have hset : K.filter (fun v => v ∈ s(a, b)) = {a, b} := by
              ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
            rw [hset, Finset.card_pair hab_ne]; exact even_two
          · have hbK : b ∉ K := mt hab_K.mpr haK
            have hset : K.filter (fun v => v ∈ s(a, b)) = ∅ := by
              ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.notMem_empty, iff_false, not_and]
              intro hvK h; rcases h with rfl | rfl <;> contradiction
            rw [hset, Finset.card_empty]; exact ⟨0, rfl⟩
      have hsum_odd : Odd (∑ v ∈ K, deg A v) := by
        rw [← Finset.add_sum_erase _ _ hu0_K]
        have h0_odd : Odd (deg A u0) := (hA_deg u0).mpr (by simp)
        have hrest_even : Even (∑ v ∈ K.erase u0, deg A v) := by
          refine Finset.even_sum _ fun v hv => ?_
          have hv_ne0 : v ≠ u0 := Finset.ne_of_mem_erase hv
          have hv_nex : v ≠ ux := fun h => hux_K (h ▸ Finset.mem_of_mem_erase hv)
          exact Nat.not_odd_iff_even.mp (mt (hA_deg v).mp (by simp [hv_ne0, hv_nex]))
        exact h0_odd.add_even hrest_even
      exact (Nat.not_even_iff_odd.mpr hsum_odd) hsum_even
    -- Extract a simple path from u0 to ux
    obtain ⟨p⟩ := hreach
    let γ := p.toPath
    have hγ_trail : γ.1.IsTrail := γ.2.isTrail
    -- Properties of any trail in H
    have htrail_props : ∀ {a b : V} (tr : H.Walk a b), tr.IsTrail →
        tr.edges.toFinset ⊆ A ∧
        tr.edges.toFinset.card = tr.length ∧
        l1NormZ (a.1 - b.1) ≤ tr.length ∧
        (∀ v : V, Odd (deg tr.edges.toFinset v) ↔ (a ≠ b ∧ (v = a ∨ v = b))) ∧
        (∃ word : Fin tr.length → Fin d × Bool,
          tr.edges.toFinset.image (Sym2.map Subtype.val) = traceWalkEdges a.1 tr.length word) := by
      intro a b tr
      induction tr with
      | nil =>
        intro _
        refine ⟨by simp, by simp, by unfold l1NormZ; simp, fun v => by simp [deg], ⟨Fin.elim0, by simp [traceWalkEdges]⟩⟩
      | @cons a c b hac tr' ih =>
        intro htr
        have htr'_trail : tr'.IsTrail := SimpleGraph.Walk.IsTrail.of_cons htr
        have hnotmem : s(a, c) ∉ tr'.edges := by
          have hnd := htr.edges_nodup
          rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hnotmem_fs : s(a, c) ∉ tr'.edges.toFinset := by simpa using hnotmem
        obtain ⟨hsub', hcard', hl1', hdeg', ⟨word', hword'⟩⟩ := ih htr'_trail
        have hac_A : s(a, c) ∈ A := hac
        have hac_ne : a ≠ c := H.ne_of_adj hac
        have hac_nn : isNearestNeighbor a.1 c.1 := by simpa [E, isNNEdge] using hA_sub hac_A
        have hfs_eq : (SimpleGraph.Walk.cons hac tr').edges.toFinset = insert s(a, c) tr'.edges.toFinset := by
          simp
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [hfs_eq]; exact Finset.insert_subset hac_A hsub'
        · rw [hfs_eq, Finset.card_insert_of_notMem hnotmem_fs, hcard']; simp
        · rw [SimpleGraph.Walk.length_cons]
          have htri : l1NormZ (a.1 - b.1) ≤ l1NormZ (a.1 - c.1) + l1NormZ (c.1 - b.1) := by
            unfold l1NormZ; rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ => ?_
            have : (a.1 - b.1) i = (a.1 - c.1) i + (c.1 - b.1) i := by simp
            rw [this]; exact Int.natAbs_add_le _ _
          have hl1_ac : l1NormZ (a.1 - c.1) = 1 := hac_nn
          omega
        · intro v
          rw [hfs_eq]
          have hdeg_step : deg (insert s(a, c) tr'.edges.toFinset) v =
              deg tr'.edges.toFinset v + (if v = a then 1 else 0) + (if v = c then 1 else 0) := by
            dsimp [deg]; rw [Finset.filter_insert]
            by_cases hva : v = a
            · subst hva
              rw [if_pos (Sym2.mem_mk_left v c),
                  Finset.card_insert_of_notMem (fun h => hnotmem_fs (Finset.mem_filter.mp h).1),
                  if_pos rfl, if_neg hac_ne]
            · by_cases hvc : v = c
              · subst hvc
                rw [if_pos (Sym2.mem_mk_right a v),
                    Finset.card_insert_of_notMem (fun h => hnotmem_fs (Finset.mem_filter.mp h).1),
                    if_neg hva, if_pos rfl]
              · rw [if_neg (by simp [Sym2.mem_iff, hva, hvc]), if_neg hva, if_neg hvc]; omega
          rw [hdeg_step]
          exact odd_deg_insert_edge hac_ne (hdeg' v)
        · obtain ⟨st, hst⟩ := exists_latticeStep_of_isNN hac_nn
          refine ⟨Fin.cons st word', ?_⟩
          rw [hfs_eq, Finset.image_insert]
          change insert s(a.1, c.1) (Finset.image (Sym2.map Subtype.val) tr'.edges.toFinset) =
            traceWalkEdges a.1 (tr'.length + 1) (Fin.cons st word')
          simp only [traceWalkEdges, Fin.cons_zero, Fin.tail_cons, ← hst, hword']
    obtain ⟨hγ_sub, hγ_card, hγ_l1, hγ_deg, ⟨word, hword⟩⟩ := htrail_props γ.1 hγ_trail
    let γE : Finset (Sym2 V) := γ.1.edges.toFinset
    let B : Finset (Sym2 V) := A \ γE
    have hl1_eq : l1NormZ x = l1NormZ (u0.1 - ux.1) := by
      unfold l1NormZ; refine Finset.sum_congr rfl fun i _ => by simp [u0, ux]
    refine ⟨γ.1.length, word, B, hl1_eq ▸ hγ_l1, ?_, ?_, ?_, ?_⟩
    · calc γ.1.length = γE.card := hγ_card.symm
        _ ≤ A.card := Finset.card_le_card hγ_sub
        _ ≤ E.card := Finset.card_le_card hA_sub
    · simp only [D_set, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.sdiff_subset.trans hA_sub, fun v => ?_⟩
      have hdeg_add : deg B v + deg γE v = deg A v := by
        dsimp [deg, B]
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          by_cases he : e ∈ γE
          · constructor
            · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨_, h2⟩)
              · exact ⟨h1, h2⟩
              · exact ⟨hγ_sub he, h2⟩
            · exact fun h => Or.inr ⟨he, h.2⟩
          · constructor
            · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, _⟩)
              · exact ⟨h1, h2⟩
              · exact absurd h1 he
            · exact fun h => Or.inl ⟨⟨h.1, he⟩, h.2⟩
        · rw [Finset.disjoint_left]; intro e h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      have hiff_same : Odd (deg A v) ↔ Odd (deg γE v) := by
        rw [hA_deg v, hγ_deg v]; simp [hu_ne]
      by_cases ho : Odd (deg γE v)
      · have hoA := hiff_same.mpr ho
        rcases ho with ⟨k1, hk1⟩; rcases hoA with ⟨k2, hk2⟩
        exact ⟨k2 - k1, by omega⟩
      · have he1 := Nat.not_odd_iff_even.mp ho
        have he2 := Nat.not_odd_iff_even.mp (mt hiff_same.mp ho)
        rcases he1 with ⟨k1, hk1⟩; rcases he2 with ⟨k2, hk2⟩
        exact ⟨k2 - k1, by omega⟩
    · have hcard_union : (B ∪ γE).card = B.card + γE.card :=
        Finset.card_union_of_disjoint Finset.sdiff_disjoint
      have hunion_eq : B ∪ γE = A := Finset.sdiff_union_of_subset hγ_sub
      rw [← hunion_eq, hcard_union, hγ_card]; ring
    · have hunion_eq : γE ∪ B = A := by rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset hγ_sub
      rw [← hunion_eq, Finset.image_union, hword]
  -- Sum bound using the injection A ↦ (L, word, B)
  have hnum_le : ∑ A ∈ N_set, t ^ A.card ≤
      (∑ L ∈ Finset.Icc (l1NormZ x) E.card, (2 * (d : ℝ) * t) ^ L) * ∑ B ∈ D_set, t ^ B.card := by
    let T_type := Σ L : Finset.Icc (l1NormZ x) E.card, (Fin L.1 → Fin d × Bool) × {B : Finset (Sym2 V) // B ∈ D_set}
    let decode : T_type → Finset (Sym2 (ZLat d)) := fun y =>
      traceWalkEdges (0 : ZLat d) y.1.1 y.2.1 ∪ y.2.2.1.image (Sym2.map Subtype.val)
    choose Lf wf Bf hL1 hL2 hBf hcard_f himg_f using hex_decomp
    let enc : {A : Finset (Sym2 V) // A ∈ N_set} → T_type := fun ⟨A, hA⟩ =>
      ⟨⟨Lf A hA, Finset.mem_Icc.mpr ⟨hL1 A hA, hL2 A hA⟩⟩, (wf A hA, ⟨Bf A hA, hBf A hA⟩)⟩
    have hdec_enc : ∀ a : {A : Finset (Sym2 V) // A ∈ N_set},
        decode (enc a) = a.1.image (Sym2.map Subtype.val) := fun ⟨A, hA⟩ => (himg_f A hA).symm
    have henc_inj : Function.Injective enc := by
      intro a₁ a₂ heq
      apply Subtype.ext
      have himg : a₁.1.image (Sym2.map Subtype.val) = a₂.1.image (Sym2.map Subtype.val) := by
        rw [← hdec_enc a₁, ← hdec_enc a₂, heq]
      have hmap_inj : Function.Injective (Sym2.map (Subtype.val : V → ZLat d)) :=
        Sym2.map.injective Subtype.val_injective
      exact Finset.image_injective hmap_inj himg
    have hval_eq : ∀ a : {A : Finset (Sym2 V) // A ∈ N_set},
        t ^ a.1.card = t ^ (enc a).1.1 * t ^ (enc a).2.2.1.card := by
      intro ⟨A, hA⟩
      dsimp [enc]; rw [hcard_f A hA, pow_add]
    calc ∑ A ∈ N_set, t ^ A.card
        = ∑ a : {A : Finset (Sym2 V) // A ∈ N_set}, t ^ a.1.card := (Finset.sum_coe_sort N_set _).symm
      _ = ∑ a : {A : Finset (Sym2 V) // A ∈ N_set}, t ^ (enc a).1.1 * t ^ (enc a).2.2.1.card :=
          Finset.sum_congr rfl fun a _ => hval_eq a
      _ ≤ ∑ y : T_type, t ^ y.1.1 * t ^ y.2.2.1.card := by
          rw [← Finset.sum_image (f := fun y : T_type => t ^ y.1.1 * t ^ y.2.2.1.card)
            (fun a₁ _ a₂ _ h => henc_inj h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => mul_nonneg (pow_nonneg ht_pos.le _) (pow_nonneg ht_pos.le _))
      _ = ∑ L : Finset.Icc (l1NormZ x) E.card,
            ∑ p : (Fin L.1 → Fin d × Bool) × {B : Finset (Sym2 V) // B ∈ D_set},
              t ^ L.1 * t ^ p.2.1.card := Fintype.sum_sigma _
      _ = (∑ L ∈ Finset.Icc (l1NormZ x) E.card, (2 * (d : ℝ) * t) ^ L) * ∑ B ∈ D_set, t ^ B.card := by
          rw [Finset.sum_mul, ← Finset.sum_coe_sort (Finset.Icc (l1NormZ x) E.card)]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          rw [← Finset.mul_sum, Finset.sum_coe_sort D_set (fun B => t ^ B.card)]
          rw [← mul_assoc]
          congr 1
          simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow]; ring
  -- Bound the finite geometric sum by q^{l1NormZ x} / (1 - q)
  have hgeom : ∑ L ∈ Finset.Icc (l1NormZ x) E.card, (2 * (d : ℝ) * t) ^ L ≤
      (2 * (d : ℝ) * t) ^ (l1NormZ x) / (1 - 2 * (d : ℝ) * t) := by
    let q : ℝ := 2 * (d : ℝ) * t
    by_cases hle : l1NormZ x ≤ E.card
    · have hsub : ∑ L ∈ Finset.Icc (l1NormZ x) E.card, q ^ L =
          q ^ (l1NormZ x) * ∑ k ∈ Finset.range (E.card - l1NormZ x + 1), q ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun L _ => L - l1NormZ x) ?_ ?_ ?_ ?_
        · intro L hL; rw [Finset.mem_Icc] at hL; rw [Finset.mem_range]; omega
        · intro L₁ hL₁ L₂ hL₂ heq; rw [Finset.mem_Icc] at hL₁ hL₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + l1NormZ x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro L hL; rw [Finset.mem_Icc] at hL; rw [← pow_add, Nat.add_sub_of_le hL.1]
      rw [hsub, geom_sum_eq (ne_of_lt hsmall)]
      have h1 : (q ^ (E.card - l1NormZ x + 1) - 1) / (q - 1) = (1 - q ^ (E.card - l1NormZ x + 1)) / (1 - q) := by
        have hne : 1 - q ≠ 0 := by linarith
        have hne' : q - 1 ≠ 0 := by linarith
        field_simp [hne, hne']; ring
      rw [h1, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have hqp : 0 ≤ q ^ (E.card - l1NormZ x + 1) := pow_nonneg hq_nn _
      nlinarith [pow_nonneg hq_nn (l1NormZ x)]
    · have hemp : Finset.Icc (l1NormZ x) E.card = ∅ := Finset.Icc_eq_empty hle
      rw [hemp, Finset.sum_empty]
      exact div_nonneg (pow_nonneg hq_nn _) (by linarith)
  rw [div_le_iff₀ hD_pos]
  exact hnum_le.trans (mul_le_mul_of_nonneg_right hgeom hD_pos.le)

/-- **Corollary 4.2(ii) (`cr:mono`, Strict monotonicity in `β` at zero field).** -/
theorem cor_4_2_ii_strict_monotone_beta {d : ℕ} (hd : 2 ≤ d) (zf : ZeroFieldExternalInputs d)
    {s : RVec d} (hs : s ∈ unitSphere d) :
    StrictAntiOn (fun β : ℝ => tau d (β, 0) s) (Set.Ioo 0 zf.beta_c) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Lower bound G_inf d (β, 0) x ≥ (tanh β)^|x|₁ > 0
  have hG_pos : ∀ {β : ℝ}, 0 < β → β < zf.beta_c → ∀ x : ZLat d, 0 < G_inf d (β, 0) x := by
    intro β hβ hβc x
    obtain ⟨L, hL⟩ := zf.zero_field_tendsto_G β hβ hβc x
    rw [show G_inf d (β, 0) x = L from hL.limUnder_eq]
    have ht_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
    let N : ℕ := Finset.univ.sup (fun i : Fin d => (x i).natAbs)
    have hle : (Real.tanh β) ^ (l1NormZ x) ≤ L := by
      refine ge_of_tendsto hL (Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      have hx_box : x ∈ box d n := by
        simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
        intro i
        have hi : (x i).natAbs ≤ n := le_trans (Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)) hn
        omega
      exact tanh_pow_le_G_box_zero_field hβ hx_box
    exact lt_of_lt_of_le (pow_pos ht_pos _) hle
  -- Antitonicity on (0, β_c) via Griffiths II
  have hanti : AntitoneOn (fun β : ℝ => tau d (β, 0) s) (Set.Ioo 0 zf.beta_c) := by
    intro β₁ hβ₁ β₂ hβ₂ hle
    have hG_mono : ∀ x : ZLat d, G_inf d (β₁, 0) x ≤ G_inf d (β₂, 0) x := by
      intro x
      obtain ⟨L₁, hL₁⟩ := zf.zero_field_tendsto_G β₁ hβ₁.1 hβ₁.2 x
      obtain ⟨L₂, hL₂⟩ := zf.zero_field_tendsto_G β₂ hβ₂.1 hβ₂.2 x
      rw [show G_inf d (β₁, 0) x = L₁ from hL₁.limUnder_eq,
          show G_inf d (β₂, 0) x = L₂ from hL₂.limUnder_eq]
      refine le_of_tendsto_of_tendsto hL₁ hL₂ (Eventually.of_forall fun n => ?_)
      dsimp only [G_box]; split_ifs with hx
      · rw [isingSpinCov_zero_field_eq, isingSpinCov_zero_field_eq]
        refine isingExpect_isingSpinProd_mono zero_le_one
          (fun a b _ => by simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]; split_ifs; simpa using hβ₁.1.le; simp)
          (fun a b _ => by simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]; split_ifs <;> linarith)
          (fun _ => le_refl 0) (fun _ => le_refl 0) _
      · exact le_refl 0
    obtain ⟨T₁, hT₁⟩ := zf.zero_field_tau_exists β₁ hβ₁.1 hβ₁.2 s
    obtain ⟨T₂, hT₂⟩ := zf.zero_field_tau_exists β₂ hβ₂.1 hβ₂.2 s
    dsimp only
    rw [show tau d (β₁, 0) s = T₁ from hT₁.limUnder_eq,
        show tau d (β₂, 0) s = T₂ from hT₂.limUnder_eq]
    refine le_of_tendsto_of_tendsto hT₂ hT₁ (Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hlog := Real.log_le_log (hG_pos hβ₁.1 hβ₁.2 (floorVec n s)) (hG_mono (floorVec n s))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [div_pos one_pos hn_pos]
  -- High-temperature divergence: for 0 < β < β_c with 2d tanh β < 1, -log(2d tanh β) ≤ tau d (β, 0) s
  have hlower : ∀ β : ℝ, 0 < β → β < zf.beta_c → 2 * (d : ℝ) * Real.tanh β < 1 →
      -Real.log (2 * (d : ℝ) * Real.tanh β) ≤ tau d (β, 0) s := by
    intro β hβ hβc hsmall
    let q : ℝ := 2 * (d : ℝ) * Real.tanh β
    have ht_pos : 0 < Real.tanh β := tanh_pos_of_pos hβ
    have hq_pos : 0 < q := mul_pos (mul_pos (by norm_num) hd_pos) ht_pos
    have hG_upper : ∀ x : ZLat d, x ≠ 0 → G_inf d (β, 0) x ≤ q ^ (l1NormZ x) / (1 - q) := by
      intro x hx
      obtain ⟨L, hL⟩ := zf.zero_field_tendsto_G β hβ hβc x
      rw [show G_inf d (β, 0) x = L from hL.limUnder_eq]
      exact le_of_tendsto hL (Eventually.of_forall fun n => G_box_zero_field_high_temp_le hβ hsmall hx)
    have hl1_ge1 : 1 ≤ l1NormR s := (l2NormR_unitSphere hs).symm ▸ l1NormR_ge_l2NormR s
    have hneglog_pos : 0 < -Real.log q := by linarith [Real.log_neg hq_pos hsmall]
    -- floorVec n s ≠ 0 for large n (since l1NormZ (floorVec n s) / n → l1NormR s ≥ 1)
    have hev_ne : ∀ᶠ n : ℕ in atTop, floorVec n s ≠ 0 := by
      have htend := tendsto_l1NormZ_floorVec_div s
      have hev_gt : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < (l1NormZ (floorVec n s) : ℝ) / (n : ℝ) :=
        htend.eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [Filter.eventually_ge_atTop 1, hev_gt] with n hn hgt
      intro h0; rw [h0] at hgt; unfold l1NormZ at hgt; simp at hgt; linarith
    obtain ⟨T, hT⟩ := zf.zero_field_tau_exists β hβ hβc s
    rw [show tau d (β, 0) s = T from hT.limUnder_eq]
    have hlhs_tend : Tendsto (fun n : ℕ =>
        (-Real.log q) * ((l1NormZ (floorVec n s) : ℝ) / (n : ℝ)) + Real.log (1 - q) / (n : ℝ))
        atTop (𝓝 ((-Real.log q) * l1NormR s)) := by
      have h1 := (tendsto_l1NormZ_floorVec_div s).const_mul (-Real.log q)
      have h2 : Tendsto (fun n : ℕ => Real.log (1 - q) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      simpa using h1.add h2
    have hbound : (-Real.log q) * l1NormR s ≤ T := by
      refine le_of_tendsto_of_tendsto hlhs_tend hT ?_
      filter_upwards [Filter.eventually_ge_atTop 1, hev_ne] with n hn hne
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog := Real.log_le_log (hG_pos hβ hβc (floorVec n s)) (hG_upper (floorVec n s) hne)
      rw [Real.log_div (pow_pos hq_pos _).ne' (by linarith : 1 - q ≠ 0), Real.log_pow] at hlog
      have hrew : (-Real.log q) * ((l1NormZ (floorVec n s) : ℝ) / (n : ℝ)) + Real.log (1 - q) / (n : ℝ) =
          -(1 / (n : ℝ)) * ((l1NormZ (floorVec n s) : ℝ) * Real.log q - Real.log (1 - q)) := by ring
      rw [hrew]
      nlinarith [div_pos one_pos hn_pos]
    nlinarith
  -- Conclude StrictAntiOn via analyticity (`zf.dAG_cor14_analytic`) + identity theorem
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hle := hanti hβ₁ hβ₂ hlt.le
  rcases lt_or_eq_of_le hle with hstrict | heq
  · exact hstrict
  · exfalso
    let m : ℝ := (β₁ + β₂) / 2
    have hm_mem : m ∈ Set.Ioo 0 zf.beta_c :=
      ⟨by dsimp [m]; linarith [hβ₁.1, hβ₂.1], by dsimp [m]; linarith [hβ₁.2, hβ₂.2]⟩
    have hev : (fun β : ℝ => tau d (β, 0) s) =ᶠ[𝓝 m] (fun _ => tau d (β₁, 0) s) := by
      have hopen : IsOpen (Set.Ioo β₁ β₂) := isOpen_Ioo
      have hm_ioo : m ∈ Set.Ioo β₁ β₂ := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      refine Filter.eventually_of_mem (hopen.mem_nhds hm_ioo) fun β hβ => ?_
      have hβ_in : β ∈ Set.Ioo 0 zf.beta_c := ⟨lt_trans hβ₁.1 hβ.1, lt_trans hβ.2 hβ₂.2⟩
      have h1 := hanti hβ₁ hβ_in hβ.1.le
      have h2 := hanti hβ_in hβ₂ hβ.2.le
      linarith
    have hconst := (zf.dAG_cor14_analytic s hs).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_Ioo 0 zf.beta_c).isPreconnected hm_mem hev
    -- Pick β_small ∈ (0, β_c) so 2d tanh(β_small) ≤ 2d β_small < exp(-(tau(β₁, 0, s) + 1)) < 1
    let M : ℝ := max 1 (tau d (β₁, 0) s + 1)
    let β_s : ℝ := min (zf.beta_c / 2) (Real.exp (-M) / (4 * (d : ℝ)))
    have hβs_pos : 0 < β_s := lt_min (half_pos zf.beta_c_pos) (div_pos (Real.exp_pos _) (by positivity))
    have hβs_lt : β_s < zf.beta_c := lt_of_le_of_lt (min_le_left _ _) (half_lt_self zf.beta_c_pos)
    have htanh_le : Real.tanh β_s ≤ β_s := by
      -- g(t) = t * (exp t + exp (-t)) - (exp t - exp (-t)) has g(0) = 0 and g'(t) = t * (exp t - exp (-t)) ≥ 0 on [0, ∞)
      let g : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
      have hderiv : ∀ x : ℝ, HasDerivAt g (x * (Real.exp x - Real.exp (-x))) x := by
        intro x
        have he1 : HasDerivAt (fun t : ℝ => Real.exp t) (Real.exp x) x := Real.hasDerivAt_exp x
        have he2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
          simpa only [Function.comp_def, mul_neg_one] using h
        have hsum : HasDerivAt (fun t : ℝ => Real.exp t + Real.exp (-t)) (Real.exp x + -Real.exp (-x)) x :=
          he1.add he2
        have hdiff : HasDerivAt (fun t : ℝ => Real.exp t - Real.exp (-t)) (Real.exp x - -Real.exp (-x)) x :=
          he1.sub he2
        have hmul : HasDerivAt (fun t : ℝ => t * (Real.exp t + Real.exp (-t)))
            (1 * (Real.exp x + Real.exp (-x)) + x * (Real.exp x + -Real.exp (-x))) x :=
          (hasDerivAt_id x).mul hsum
        have hsub := hmul.sub hdiff
        convert hsub using 1; ring
      have hmono : MonotoneOn g (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact (Differentiable.continuous (fun x => (hderiv x).differentiableAt)).continuousOn
        · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [(hderiv x).deriv]
          have hx0 : 0 ≤ x := by rw [interior_Ici] at hx; exact le_of_lt hx
          have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
          have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact mul_nonneg hx0 (by linarith)
      have h0 := hmono (le_refl (0 : ℝ)) hβs_pos.le hβs_pos.le
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0] at h0
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_le_iff₀ (by positivity)]
      dsimp [g] at h0
      linarith
    have hq_lt_exp : 2 * (d : ℝ) * Real.tanh β_s < Real.exp (-M) := by
      have hle1 : β_s ≤ Real.exp (-M) / (4 * (d : ℝ)) := min_le_right _ _
      calc 2 * (d : ℝ) * Real.tanh β_s
          ≤ 2 * (d : ℝ) * β_s := mul_le_mul_of_nonneg_left htanh_le (by positivity)
        _ ≤ 2 * (d : ℝ) * (Real.exp (-M) / (4 * (d : ℝ))) := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = Real.exp (-M) / 2 := by field_simp [hd_pos.ne']; ring
        _ < Real.exp (-M) := half_lt_self (Real.exp_pos _)
    have hexp_lt1 : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (by
      have : (1 : ℝ) ≤ M := le_max_left _ _; linarith)
    have hsmall : 2 * (d : ℝ) * Real.tanh β_s < 1 := lt_trans hq_lt_exp hexp_lt1
    have hlow := hlower β_s hβs_pos hβs_lt hsmall
    have hlog_lt : Real.log (2 * (d : ℝ) * Real.tanh β_s) < -M := by
      rw [← Real.log_exp (-M)]
      exact Real.log_lt_log (by
        have ht_pos : 0 < Real.tanh β_s := tanh_pos_of_pos hβs_pos
        positivity) hq_lt_exp
    have heq_s := hconst ⟨hβs_pos, hβs_lt⟩
    have hM_ge : tau d (β₁, 0) s + 1 ≤ M := le_max_right _ _
    linarith

end IsingAnalyticMass
