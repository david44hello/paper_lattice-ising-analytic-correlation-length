-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core
public import IsingAnalyticMass.Proofs.TwoConstants

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-!
# Lemma 4.1 (`cr:cross`): Elementary Polydisc-Chain Cross Lemma

A bounded function `F` on the cross `(U × D₀) ∪ (I × D)` that is jointly analytic on `U × D₀`
and analytic in `ξ ∈ D` for each real `u ∈ I = U ∩ ℝ^k` extends to a jointly analytic function
on a complex neighborhood `U' × D'` of `(u₀, ξ₀)` for any `ξ₀ ∈ D`.
-/

namespace IsingAnalyticMass

open Complex Set Filter Topology MeasureTheory
open scoped BigOperators Real

/-! ### Part 1: Multivariable holomorphic series and Cauchy derivative bounds -/

/-- Cauchy bound for the Fréchet derivative of a bounded holomorphic function on an open ball
in any complex normed space `E`. -/
lemma norm_fderiv_le_of_differentiableOn_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z : E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball z r))
    (hbdd : ∀ w ∈ Metric.ball z r, ‖f w‖ ≤ M) :
    ‖fderiv ℂ f z‖ ≤ M / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hr.le) fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  suffices h : ∀ s : ℝ, 0 < s → s < r / ‖v‖ → ‖fderiv ℂ f z v‖ ≤ M / s by
    have hlt : ∀ ε : ℝ, 0 < ε → ‖fderiv ℂ f z v‖ ≤ M / r * ‖v‖ + ε := by
      intro ε hε
      by_cases hM0 : M = 0
      · have hs := h (r / (2 * ‖v‖)) (by positivity) (by
          rw [div_lt_div_iff₀ (by positivity) hvpos]; nlinarith)
        rw [hM0, zero_div] at hs
        have : ‖fderiv ℂ f z v‖ = 0 := le_antisymm hs (norm_nonneg _)
        rw [this, hM0, zero_div, zero_mul, zero_add]; exact hε.le
      have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      let a := M / r * ‖v‖
      have ha_pos : 0 < a := by positivity
      let θ : ℝ := a / (a + ε)
      have hθ0 : 0 < θ := div_pos ha_pos (by linarith)
      have hθ1 : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let s := θ * (r / ‖v‖)
      have hs0 : 0 < s := mul_pos hθ0 (div_pos hr hvpos)
      have hs1 : s < r / ‖v‖ := by nlinarith [div_pos hr hvpos]
      have hbd := h s hs0 hs1
      have heq : M / s = a + ε := by
        dsimp [s, θ, a]
        field_simp [hr.ne', hvpos.ne', hMpos.ne', (show a + ε ≠ 0 by linarith)]
      linarith
    by_contra hgt
    push Not at hgt
    have := hlt ((‖fderiv ℂ f z v‖ - M / r * ‖v‖) / 2) (by linarith)
    linarith
  intro s hs0 hs1
  let g : ℂ → ℂ := fun ζ => f (z + ζ • v)
  have hmem : ∀ ζ ∈ Metric.closedBall (0 : ℂ) s, z + ζ • v ∈ Metric.ball z r := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    have hs1' : s * ‖v‖ < r := (lt_div_iff₀ hvpos).mp hs1
    nlinarith
  have hg_deriv : deriv g 0 = fderiv ℂ f z v := by
    have hfat : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by
      simpa using (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).hasFDerivAt
    have hlin : HasDerivAt (fun w : ℂ => z + w • v) v (0 : ℂ) := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
    have hcomp : HasDerivAt g (fderiv ℂ f z v) (0 : ℂ) := hfat.comp_hasDerivAt (0 : ℂ) hlin
    exact hcomp.deriv
  rw [← hg_deriv]
  have hcderiv := Complex.cderiv_eq_deriv (U := Metric.ball (0 : ℂ) (r / ‖v‖))
    Metric.isOpen_ball
    (fun ζ hζ => by
      have hζ' : ‖ζ‖ < r / ‖v‖ := by simpa [Metric.mem_ball] using hζ
      have hmem' : z + ζ • v ∈ Metric.ball z r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
        exact (lt_div_iff₀ hvpos).mp hζ'
      exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hmem')).comp ζ (by fun_prop)).differentiableWithinAt)
    hs0 (Metric.closedBall_subset_ball hs1)
  change ‖deriv (f ∘ fun ζ : ℂ => z + ζ • v) 0‖ ≤ M / s
  rw [← hcderiv]
  exact Complex.norm_cderiv_le hs0 fun w hw => hbdd (z + w • v) (hmem w (Metric.sphere_subset_closedBall hw))

/-- Local continuity of `fderiv ℂ f` for any bounded holomorphic function on an open ball. -/
lemma continuousOn_fderiv_of_differentiableOn_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {z₀ : E} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ r))
    (hbdd : ∀ w ∈ Metric.ball z₀ r, ‖f w‖ ≤ M) :
    ContinuousAt (fderiv ℂ f) z₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let r4 : ℝ := r / 4
  have hr4 : 0 < r4 := by positivity
  -- On ball z₀ (3 * r4), ‖fderiv ℂ f‖ ≤ M / r4, so f is (M / r4)-Lipschitz on ball z₀ (3 * r4)
  have hf_lip : ∀ x ∈ Metric.ball z₀ (3 * r4), ∀ y ∈ Metric.ball z₀ (3 * r4),
      ‖f x - f y‖ ≤ (M / r4) * ‖x - y‖ := by
    intro x hx y hy
    have hconv : Convex ℝ (Metric.ball z₀ (3 * r4)) := convex_ball z₀ (3 * r4)
    have hdiff : ∀ w ∈ Metric.ball z₀ (3 * r4), DifferentiableAt ℝ f w := by
      intro w hw
      have hw_r : w ∈ Metric.ball z₀ r := Metric.ball_subset_ball (by dsimp [r4]; linarith) hw
      exact (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hw_r)).restrictScalars ℝ
    have hfd_bdd : ∀ w ∈ Metric.ball z₀ (3 * r4), ‖fderiv ℝ f w‖ ≤ M / r4 := by
      intro w hw
      have hsub : Metric.ball w r4 ⊆ Metric.ball z₀ r := by
        intro p hp
        rw [Metric.mem_ball] at hw hp ⊢
        calc dist p z₀ ≤ dist p w + dist w z₀ := dist_triangle p w z₀
          _ < r4 + 3 * r4 := add_lt_add hp hw
          _ = r := by dsimp [r4]; ring
      have hC := norm_fderiv_le_of_differentiableOn_ball hr4 hM (hf.mono hsub) (fun p hp => hbdd p (hsub hp))
      have hfat := hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by dsimp [r4]; linarith) hw))
      have heq : fderiv ℝ f w = (fderiv ℂ f w).restrictScalars ℝ := (hfat.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [heq]
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM hr4.le) fun v => ?_
      simpa using (fderiv ℂ f w).le_opNorm v |>.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg v))
    exact hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hfd_bdd hy hx
  -- For z in ball z₀ r4, apply Cauchy bound to w ↦ f (w + (z - z₀)) - f w on ball z₀ r4
  let C_lip : ℝ := (M / r4) / r4
  have hC_nn : 0 ≤ C_lip := by positivity
  refine ⟨min r4 (ε / (C_lip + 1)), lt_min hr4 (div_pos hε (by linarith)), ?_⟩
  intro z hz
  have hz_r4 : dist z z₀ < r4 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_eps : dist z z₀ < ε / (C_lip + 1) := lt_of_lt_of_le hz (min_le_right _ _)
  let g : E → ℂ := fun w => f (w + (z - z₀)) - f w
  have hg_diff : DifferentiableOn ℂ g (Metric.ball z₀ r4) := by
    intro w hw
    have hw_r : w ∈ Metric.ball z₀ r := Metric.ball_subset_ball (by dsimp [r4]; linarith) hw
    have hwz_r : w + (z - z₀) ∈ Metric.ball z₀ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      rw [dist_eq_norm] at hz_r4
      have heq : w + (z - z₀) - z₀ = (w - z₀) + (z - z₀) := by abel
      rw [heq]
      calc ‖(w - z₀) + (z - z₀)‖ ≤ ‖w - z₀‖ + ‖z - z₀‖ := norm_add_le _ _
        _ < r4 + r4 := add_lt_add hw hz_r4
        _ < r := by dsimp [r4]; linarith
    have hshift : DifferentiableAt ℂ (fun p : E => p + (z - z₀)) w :=
      differentiableAt_id.add (differentiableAt_const (z - z₀))
    have h1 := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hwz_r)).comp w hshift
    have h2 := hf.differentiableAt (Metric.isOpen_ball.mem_nhds hw_r)
    exact (h1.sub h2).differentiableWithinAt
  have hg_bdd : ∀ w ∈ Metric.ball z₀ r4, ‖g w‖ ≤ (M / r4) * ‖z - z₀‖ := by
    intro w hw
    have hw3 : w ∈ Metric.ball z₀ (3 * r4) := Metric.ball_subset_ball (by dsimp [r4]; linarith) hw
    have hwz3 : w + (z - z₀) ∈ Metric.ball z₀ (3 * r4) := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      rw [dist_eq_norm] at hz_r4
      have heq : w + (z - z₀) - z₀ = (w - z₀) + (z - z₀) := by abel
      rw [heq]
      calc ‖(w - z₀) + (z - z₀)‖ ≤ ‖w - z₀‖ + ‖z - z₀‖ := norm_add_le _ _
        _ < r4 + r4 := add_lt_add hw hz_r4
        _ < 3 * r4 := by linarith
    have h := hf_lip (w + (z - z₀)) hwz3 w hw3
    simpa [g] using h
  have hfd_g : fderiv ℂ g z₀ = fderiv ℂ f z - fderiv ℂ f z₀ := by
    have hz_r : z ∈ Metric.ball z₀ r := Metric.ball_subset_ball (by dsimp [r4]; linarith) hz_r4
    have h1 : HasFDerivAt (fun w => f (w + (z - z₀))) (fderiv ℂ f z) z₀ := by
      have hfat := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz_r)).hasFDerivAt
      have hshift : HasFDerivAt (fun w : E => w + (z - z₀)) (ContinuousLinearMap.id ℂ E) z₀ :=
        (hasFDerivAt_id z₀).add_const (z - z₀)
      have heq : z₀ + (z - z₀) = z := by abel
      have hfat' : HasFDerivAt f (fderiv ℂ f z) (z₀ + (z - z₀)) := by rwa [heq]
      have hcomp : HasFDerivAt (fun w => f (w + (z - z₀))) ((fderiv ℂ f z).comp (ContinuousLinearMap.id ℂ E)) z₀ :=
        hfat'.comp z₀ hshift
      simpa using hcomp
    have h2 : HasFDerivAt f (fderiv ℂ f z₀) z₀ :=
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).hasFDerivAt
    exact (h1.sub h2).fderiv
  have hnorm_le := norm_fderiv_le_of_differentiableOn_ball hr4
    (mul_nonneg (div_nonneg hM hr4.le) (norm_nonneg _)) hg_diff hg_bdd
  rw [hfd_g, ← dist_eq_norm] at hnorm_le
  have hdist : dist (fderiv ℂ f z) (fderiv ℂ f z₀) ≤ C_lip * dist z z₀ := by
    rw [dist_eq_norm z z₀]
    calc dist (fderiv ℂ f z) (fderiv ℂ f z₀)
        ≤ M / r4 * ‖z - z₀‖ / r4 := hnorm_le
      _ = C_lip * ‖z - z₀‖ := by dsimp [C_lip]; ring
  have hlt : C_lip * dist z z₀ < ε := by
    have h1 : dist z z₀ * (C_lip + 1) < ε := (lt_div_iff₀ (by linarith)).mp hz_eps
    nlinarith [dist_nonneg (x := z) (y := z₀)]
  exact lt_of_le_of_lt hdist hlt

/-- Weierstrass M-test for `TendstoUniformlyOn` of finite partial sums. -/
private lemma tendstoUniformlyOn_tsum_bound {X F ι : Type*}
    [NormedAddCommGroup F] [CompleteSpace F]
    {s : Set X} {f : ι → X → F} {u : ι → ℝ} (hu : Summable u)
    (hbdd : ∀ i, ∀ x ∈ s, ‖f i x‖ ≤ u i) :
    TendstoUniformlyOn (fun (A : Finset ι) (x : X) => ∑ i ∈ A, f i x)
      (fun x : X => ∑' i, f i x) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hu_has : HasSum u (∑' i, u i) := hu.hasSum
  have hev : ∀ᶠ A : Finset ι in atTop, dist (∑ i ∈ A, u i) (∑' i, u i) < ε :=
    hu_has.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hev] with A hA x hx
  have hfx : Summable (fun i => f i x) := Summable.of_norm_bounded hu (fun i => hbdd i x hx)
  have hdiff : (∑' i, f i x) - ∑ i ∈ A, f i x = ∑' i : {i // i ∉ A}, f i.1 x := by
    have h1 := hfx.sum_add_tsum_subtype_compl A
    exact (eq_sub_of_add_eq' h1).symm
  have hdiff_u : (∑' i, u i) - ∑ i ∈ A, u i = ∑' i : {i // i ∉ A}, u i.1 := by
    have h1 := hu.sum_add_tsum_subtype_compl A
    exact (eq_sub_of_add_eq' h1).symm
  have hle_tail : ‖∑' i : {i // i ∉ A}, f i.1 x‖ ≤ ∑' i : {i // i ∉ A}, u i.1 := by
    have hsub_u : Summable (fun i : {i // i ∉ A} => u i.1) := hu.subtype _
    have hsub_n : Summable (fun i : {i // i ∉ A} => ‖f i.1 x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hbdd i.1 x hx) hsub_u
    exact (norm_tsum_le_tsum_norm hsub_n).trans (hsub_n.tsum_le_tsum (fun i => hbdd i.1 x hx) hsub_u)
  have hu_nn : ∀ i, 0 ≤ u i := fun i => (norm_nonneg (f i x)).trans (hbdd i x hx)
  have hdist_u : dist (∑ i ∈ A, u i) (∑' i, u i) = ∑' i : {i // i ∉ A}, u i.1 := by
    rw [Real.dist_eq, abs_sub_comm, hdiff_u]
    exact abs_of_nonneg (tsum_nonneg (fun i : {i // i ∉ A} => hu_nn i.1))
  rw [dist_eq_norm, hdiff]
  calc ‖∑' i : {i // i ∉ A}, f i.1 x‖
      ≤ ∑' i : {i // i ∉ A}, u i.1 := hle_tail
    _ = dist (∑ i ∈ A, u i) (∑' i, u i) := hdist_u.symm
    _ < ε := hA

/-- Uniformly dominated series of holomorphic functions on an open set `U ⊂ E` (any complex
normed space `E`) is holomorphic on `U`. -/
lemma differentiableOn_tsum_of_summable_norm_mv {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ} {u : ι → ℝ} (hu : Summable u)
    (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hbdd : ∀ i, ∀ z ∈ U, ‖f i z‖ ≤ u i) :
    DifferentiableOn ℂ (fun z => ∑' i, f i z) U := by
  intro z₀ hz₀
  obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r2 : ℝ := r / 2
  have hr2 : 0 < r2 := half_pos hr0
  have hr2_le : r2 ≤ r := by dsimp [r2]; linarith
  have hball_sub : ∀ z ∈ Metric.ball z₀ r2, Metric.ball z r2 ⊆ U := by
    intro z hz w hw
    apply hrsub
    rw [Metric.mem_ball] at hz hw ⊢
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
      _ < r2 + r2 := add_lt_add hw hz
      _ = r := add_halves r
  have hderiv_bdd : ∀ i, ∀ z ∈ Metric.ball z₀ r2, ‖fderiv ℂ (f i) z‖ ≤ u i / r2 := by
    intro i z hz
    have hu_nn : 0 ≤ u i := (norm_nonneg (f i z₀)).trans (hbdd i z₀ hz₀)
    exact norm_fderiv_le_of_differentiableOn_ball hr2 hu_nn
      ((hf i).mono (hball_sub z hz)) (fun w hw => hbdd i w (hball_sub z hz hw))
  have hsum_deriv : Summable (fun i => u i / r2) := hu.div_const r2
  have htend_deriv : TendstoUniformlyOn
      (fun (s : Finset ι) (z : E) => ∑ i ∈ s, fderiv ℂ (f i) z)
      (fun z : E => ∑' i, fderiv ℂ (f i) z) atTop (Metric.ball z₀ r2) :=
    tendstoUniformlyOn_tsum_bound hsum_deriv (fun i z hz => hderiv_bdd i z hz)
  have hhas : ∀ (s : Finset ι), ∀ z ∈ Metric.ball z₀ r2,
      HasFDerivAt (fun w => ∑ i ∈ s, f i w) (∑ i ∈ s, fderiv ℂ (f i) z) z := by
    intro s z hz
    have hmem : z ∈ U := hrsub (Metric.ball_subset_ball hr2_le hz)
    exact HasFDerivAt.fun_sum fun i _ => ((hf i).differentiableAt (hU.mem_nhds hmem)).hasFDerivAt
  have hfd := hasFDerivAt_of_tendstoUniformlyOn (s := Metric.ball z₀ r2) Metric.isOpen_ball
    htend_deriv hhas
    (fun z hz => (Summable.of_norm_bounded hu (fun i => hbdd i z
      (hrsub (Metric.ball_subset_ball hr2_le hz)))).hasSum)
    (Metric.mem_ball_self hr2)
  exact hfd.differentiableAt.differentiableWithinAt

/-- Summability of multivariable geometric series `∏ j : Fin d, q ^ α j` for `0 ≤ q < 1`. -/
lemma summable_mv_geom {d : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun α : Fin d → ℕ => ∏ j : Fin d, q ^ α j) ∧
    (∑' α : Fin d → ℕ, ∏ j : Fin d, q ^ α j) = ((1 - q)⁻¹) ^ d := by
  induction d with
  | zero =>
    constructor
    · exact (hasSum_fintype _).summable
    · simp [tsum_fintype]
  | succ d ih =>
    have h1 : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
    have h1_sum : ∑' n : ℕ, q ^ n = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun α => (α 0, Fin.tail α)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun α => by funext j; refine Fin.cases (by simp) (fun i => by simp [Fin.tail]) j
        right_inv := fun ⟨n, β⟩ => by ext <;> simp }
    have hprod_eq : ∀ α : Fin (d + 1) → ℕ,
        ∏ j : Fin (d + 1), q ^ α j = q ^ (e α).1 * ∏ j : Fin d, q ^ (e α).2 j := fun α => by
      rw [Fin.prod_univ_succ]; rfl
    have hsum_prod : Summable (fun p : ℕ × (Fin d → ℕ) => q ^ p.1 * ∏ j : Fin d, q ^ p.2 j) :=
      h1.mul_of_nonneg ih.1 (fun _ => pow_nonneg hq0 _)
        (fun _ => Finset.prod_nonneg fun _ _ => pow_nonneg hq0 _)
    constructor
    · exact (e.summable_iff.mpr hsum_prod).congr (fun α => (hprod_eq α).symm)
    · calc ∑' α : Fin (d + 1) → ℕ, ∏ j : Fin (d + 1), q ^ α j
          = ∑' α : Fin (d + 1) → ℕ, q ^ (e α).1 * ∏ j : Fin d, q ^ (e α).2 j :=
            tsum_congr hprod_eq
        _ = ∑' p : ℕ × (Fin d → ℕ), q ^ p.1 * ∏ j : Fin d, q ^ p.2 j :=
            e.tsum_eq (fun p : ℕ × (Fin d → ℕ) => q ^ p.1 * ∏ j : Fin d, q ^ p.2 j)
        _ = (∑' n : ℕ, q ^ n) * (∑' β : Fin d → ℕ, ∏ j : Fin d, q ^ β j) :=
            (tsum_mul_tsum_of_summable_norm
              (h1.congr fun n => by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq0 n)])
              (ih.1.congr fun β => by
                rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => pow_nonneg hq0 _)])).symm
        _ = (1 - q)⁻¹ * ((1 - q)⁻¹) ^ d := by rw [h1_sum, ih.2]
        _ = ((1 - q)⁻¹) ^ (d + 1) := by rw [pow_succ']

/-! ### Part 2: Multivariable Cauchy coefficients on polydiscs -/

/-- Recursive multivariable Cauchy coefficient on a polydisc `P(a, s)` of uniform radius `s > 0`. -/
noncomputable def polydiscCoeff : ∀ {d : ℕ}, (CVec d → ℂ) → CVec d → ℝ → (Fin d → ℕ) → ℂ
  | 0, f, _, _, _ => f ![]
  | d + 1, f, a, s, α =>
    (2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C(a 0, s),
        (z - a 0)⁻¹ ^ (α 0) * (z - a 0)⁻¹ *
          polydiscCoeff (fun ξ : CVec d => f (Fin.cons z ξ))
            (Fin.tail a) s (Fin.tail α)

lemma isOpen_openPolydisc {d : ℕ} (a : CVec d) (r : ℝ) : IsOpen (openPolydisc a r) := by
  have heq : openPolydisc a r = ⋂ i : Fin d, {ξ : CVec d | ‖ξ i - a i‖ < r} := by
    ext ξ; simp [openPolydisc]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_norm.comp ((continuous_apply i).sub continuous_const)) continuous_const

private lemma convex_openPolydisc {d : ℕ} (a : CVec d) (r : ℝ) : Convex ℝ (openPolydisc a r) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum i
  have h1 : (c₁ • x + c₂ • y) i - a i = (c₁ : ℂ) * (x i - a i) + (c₂ : ℂ) * (y i - a i) := by
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have hsumC : (c₁ : ℂ) + (c₂ : ℂ) = 1 := by exact_mod_cast hsum
    calc (c₁ : ℂ) * x i + (c₂ : ℂ) * y i - a i
        = (c₁ : ℂ) * x i + (c₂ : ℂ) * y i - ((c₁ : ℂ) + (c₂ : ℂ)) * a i := by rw [hsumC, one_mul]
      _ = (c₁ : ℂ) * (x i - a i) + (c₂ : ℂ) * (y i - a i) := by ring
  rw [h1]
  calc ‖(c₁ : ℂ) * (x i - a i) + (c₂ : ℂ) * (y i - a i)‖
      ≤ ‖(c₁ : ℂ) * (x i - a i)‖ + ‖(c₂ : ℂ) * (y i - a i)‖ := norm_add_le _ _
    _ = c₁ * ‖x i - a i‖ + c₂ * ‖y i - a i‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc₁, abs_of_nonneg hc₂]
    _ < c₁ * r + c₂ * r := by
        rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
        · have hc₂1 : c₂ = 1 := by linarith
          subst hc₂1; simpa using hy i
        · rcases eq_or_lt_of_le hc₂ with rfl | hc₂'
          · have hc₁1 : c₁ = 1 := by linarith
            subst hc₁1; simpa using hx i
          · exact add_lt_add (mul_lt_mul_of_pos_left (hx i) hc₁') (mul_lt_mul_of_pos_left (hy i) hc₂')
    _ = r := by rw [← add_mul, hsum, one_mul]

private lemma norm_two_pi_I : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one]
  have h1 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

private lemma cons_mem_openPolydisc {d : ℕ} {a : CVec (d + 1)} {R : ℝ} {z : ℂ} {ξ : CVec d}
    (hz : ‖z - a 0‖ < R) (hξ : ξ ∈ openPolydisc (Fin.tail a) R) :
    Fin.cons z ξ ∈ openPolydisc a R := by
  intro j
  refine Fin.cases ?_ ?_ j
  · simpa using hz
  · intro i; simpa [Fin.cons_succ, Fin.tail] using hξ i

private lemma diff_finCons {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {g : E → CVec d} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun x : E => Fin.cons (α := fun _ => ℂ) (f x) (g x)) := by
  rw [differentiable_pi]
  intro j
  refine Fin.cases ?_ ?_ j
  · exact hf
  · intro i; exact (differentiable_apply i).comp hg

private lemma continuousOn_finset_sum_aux {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℂ} {t : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma circleIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    ∮ z in C(c, R), ∑ i ∈ s, f i z = ∑ i ∈ s, ∮ z in C(c, R), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a s ha ih =>
    have hfun : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    have hsum_int : CircleIntegrable (fun z => ∑ i ∈ s, f i z) c R := by
      unfold CircleIntegrable
      have hfun' : (fun θ => (fun z => ∑ i ∈ s, f i z) (circleMap c R θ)) =
          ∑ i ∈ s, (fun θ => f i (circleMap c R θ)) := by
        funext θ; simp [Finset.sum_apply]
      rw [hfun']
      exact IntervalIntegrable.sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [circleIntegral.integral_add (hf a (Finset.mem_insert_self a s)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    have hprod_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hprod_nn (le_trans hfa hfga)

lemma polydiscCoeff_norm_le : ∀ {d : ℕ} {f : CVec d → ℂ} {a : CVec d} {s R M₀ : ℝ},
    0 < s → s < R → 0 ≤ M₀ →
    (∀ ξ ∈ openPolydisc a R, ‖f ξ‖ ≤ M₀) →
    ∀ α : Fin d → ℕ,
      ‖polydiscCoeff f a s α‖ ≤ M₀ / s ^ (∑ j : Fin d, α j)
  | 0, f, a, s, R, M₀, _, hsR, _, hbdd, α => by
    simp only [polydiscCoeff, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, div_one]
    exact hbdd ![] (fun i => Fin.elim0 i)
  | d + 1, f, a, s, R, M₀, hs0, hsR, hM₀, hbdd, α => by
    simp only [polydiscCoeff]
    rw [norm_mul, norm_inv, norm_two_pi_I]
    have hint_bdd : ∀ z ∈ Metric.sphere (a 0) s,
        ‖(z - a 0)⁻¹ ^ (α 0) * (z - a 0)⁻¹ *
          polydiscCoeff (fun ξ : CVec d => f (Fin.cons z ξ)) (Fin.tail a) s (Fin.tail α)‖ ≤
        (s ^ (α 0 + 1))⁻¹ * (M₀ / s ^ (∑ j : Fin d, α j.succ)) := by
      intro z hz
      have hzs : ‖z - a 0‖ = s := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [norm_mul, norm_mul, norm_pow, norm_inv, hzs]
      have hpow : (s⁻¹) ^ (α 0) * s⁻¹ = (s ^ (α 0 + 1))⁻¹ := by
        rw [inv_pow, ← mul_inv, pow_succ]
      rw [hpow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply polydiscCoeff_norm_le hs0 hsR hM₀
      intro ξ hξ
      exact hbdd (Fin.cons z ξ) (cons_mem_openPolydisc (hzs.symm ▸ hsR) hξ)
    have hci := circleIntegral.norm_integral_le_of_norm_le_const (c := a 0) (R := s) hs0.le hint_bdd
    have h2pi : 0 < 2 * Real.pi := by positivity
    calc (2 * Real.pi)⁻¹ * ‖∮ z in C(a 0, s), _‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * s * ((s ^ (α 0 + 1))⁻¹ * (M₀ / s ^ (∑ j : Fin d, α j.succ)))) :=
          mul_le_mul_of_nonneg_left hci (inv_nonneg.mpr h2pi.le)
      _ = M₀ / s ^ (∑ j : Fin (d + 1), α j) := by
          rw [Fin.sum_univ_succ, pow_add, pow_succ]
          field_simp [h2pi.ne', hs0.ne', (pow_pos hs0 _).ne']
          ring

/-- Joint holomorphy of `polydiscCoeff` with respect to an external parameter `u ∈ U ⊂ E`. -/
private lemma polydiscCoeff_differentiableOn_param :
    ∀ {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {U : Set E} (hU : IsOpen U) {a : CVec d} {s R M₀ : ℝ}
      (hs0 : 0 < s) (hsR : s < R) (hM₀ : 0 ≤ M₀)
      {F : E → CVec d → ℂ}
      (hF : DifferentiableOn ℂ (Function.uncurry F) (U ×ˢ openPolydisc a R))
      (hbdd : ∀ u ∈ U, ∀ ξ ∈ openPolydisc a R, ‖F u ξ‖ ≤ M₀)
      (α : Fin d → ℕ),
      DifferentiableOn ℂ (fun u : E => polydiscCoeff (F u) a s α) U
  | 0, E, _, _, U, hU, a, s, R, M₀, _, _, _, F, hF, _, _ => by
    intro u hu
    have hmem : (u, ![]) ∈ U ×ˢ openPolydisc a R := ⟨hu, fun i => Fin.elim0 i⟩
    have hfat := hF.differentiableAt ((hU.prod (isOpen_openPolydisc a R)).mem_nhds hmem)
    exact (hfat.comp u (differentiableAt_id.prodMk (differentiableAt_const ![]))).differentiableWithinAt
  | d + 1, E, _, _, U, hU, a, s, R, M₀, hs0, hsR, hM₀, F, hF, hbdd, α => by
    let G : (E × ℂ) → CVec d → ℂ := fun p ξ => F p.1 (Fin.cons p.2 ξ)
    let U' : Set (E × ℂ) := U ×ˢ Metric.ball (a 0) R
    have hU' : IsOpen U' := hU.prod Metric.isOpen_ball
    have hG_diff : DifferentiableOn ℂ (Function.uncurry G) (U' ×ˢ openPolydisc (Fin.tail a) R) := by
      intro ⟨⟨u, z⟩, ξ⟩ ⟨⟨hu, hz⟩, hξ⟩
      have hzR : ‖z - a 0‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hcons_mem : Fin.cons z ξ ∈ openPolydisc a R := cons_mem_openPolydisc hzR hξ
      have hp : (u, Fin.cons (α := fun _ => ℂ) z ξ) ∈ U ×ˢ openPolydisc a R := ⟨hu, hcons_mem⟩
      have hfat := hF.differentiableAt ((hU.prod (isOpen_openPolydisc a R)).mem_nhds hp)
      have hmap : Differentiable ℂ (fun q : (E × ℂ) × CVec d => (q.1.1, Fin.cons (α := fun _ => ℂ) q.1.2 q.2)) :=
        (differentiable_fst.comp differentiable_fst).prodMk
          (diff_finCons (f := fun q : (E × ℂ) × CVec d => q.1.2)
            (g := fun q : (E × ℂ) × CVec d => q.2)
            (differentiable_snd.comp differentiable_fst) differentiable_snd)
      exact (hfat.comp ((u, z), ξ) (hmap ((u, z), ξ))).differentiableWithinAt
    have hG_bdd : ∀ p ∈ U', ∀ ξ ∈ openPolydisc (Fin.tail a) R, ‖G p ξ‖ ≤ M₀ := by
      rintro ⟨u, z⟩ ⟨hu, hz⟩ ξ hξ
      have hzR : ‖z - a 0‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact hbdd u hu (Fin.cons z ξ) (cons_mem_openPolydisc hzR hξ)
    let g : E × ℂ → ℂ := fun p => polydiscCoeff (G p) (Fin.tail a) s (Fin.tail α)
    have hg_diff : DifferentiableOn ℂ g U' :=
      polydiscCoeff_differentiableOn_param hU' hs0 hsR hM₀ hG_diff hG_bdd (Fin.tail α)
    have hg_bdd : ∀ p ∈ U', ‖g p‖ ≤ M₀ / s ^ (∑ j : Fin d, α j.succ) := by
      rintro ⟨u, z⟩ hp
      exact polydiscCoeff_norm_le hs0 hsR hM₀ (hG_bdd (u, z) hp) (Fin.tail α)
    intro u₀ hu₀
    obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
    let r_u : ℝ := δ / 2
    have hr_u : 0 < r_u := half_pos hδ0
    let w_fac : ℝ → ℂ := fun θ =>
      deriv (circleMap (a 0) s) θ * ((circleMap (a 0) s θ - a 0)⁻¹ ^ (α 0) * (circleMap (a 0) s θ - a 0)⁻¹)
    have hw_cont : Continuous w_fac := by
      have hderiv_eq : ∀ θ : ℝ, deriv (circleMap (a 0) s) θ = circleMap 0 s θ * Complex.I :=
        fun θ => deriv_circleMap (a 0) s θ
      have hsub_eq : ∀ θ : ℝ, circleMap (a 0) s θ - a 0 = circleMap 0 s θ := by
        intro θ; simp [circleMap]
      have hne : ∀ θ : ℝ, circleMap 0 s θ ≠ 0 := fun θ => by
        intro h0
        have : ‖circleMap 0 s θ‖ = |s| := norm_circleMap_zero s θ
        rw [h0, norm_zero, abs_of_pos hs0] at this
        linarith
      have heq : w_fac = fun θ => (circleMap 0 s θ * Complex.I) *
          ((circleMap 0 s θ)⁻¹ ^ (α 0) * (circleMap 0 s θ)⁻¹) := by
        funext θ; dsimp [w_fac]; rw [hderiv_eq, hsub_eq]
      rw [heq]
      have hinv_cont : Continuous (fun θ : ℝ => (circleMap 0 s θ)⁻¹) :=
        (continuous_circleMap 0 s).inv₀ hne
      exact (Continuous.mul (continuous_circleMap 0 s) continuous_const).mul
        ((hinv_cont.pow _).mul hinv_cont)
    let K : E → ℝ → ℂ := fun u θ => w_fac θ * g (u, circleMap (a 0) s θ)
    let K' : E → ℝ → E →L[ℂ] ℂ := fun u θ =>
      w_fac θ • ((fderiv ℂ g (u, circleMap (a 0) s θ)).comp (ContinuousLinearMap.inl ℂ E ℂ))
    have hcirc_mem : ∀ θ : ℝ, circleMap (a 0) s θ ∈ Metric.ball (a 0) R := by
      intro θ
      rw [Metric.mem_ball, dist_eq_norm]
      have : circleMap (a 0) s θ - a 0 = circleMap 0 s θ := by simp [circleMap]
      rw [this, norm_circleMap_zero, abs_of_pos hs0]
      exact hsR
    have hK_diff : ∀ θ : ℝ, ∀ u ∈ Metric.ball u₀ r_u, HasFDerivAt (fun x => K x θ) (K' u θ) u := by
      intro θ u hu
      have hr_u_le : r_u ≤ δ := by dsimp [r_u]; linarith
      have huU : u ∈ U := hδsub (Metric.ball_subset_ball hr_u_le hu)
      have hp : (u, circleMap (a 0) s θ) ∈ U' := ⟨huU, hcirc_mem θ⟩
      have hgat := (hg_diff.differentiableAt (hU'.mem_nhds hp)).hasFDerivAt
      have hpair : HasFDerivAt (fun x : E => (x, circleMap (a 0) s θ))
          (ContinuousLinearMap.inl ℂ E ℂ) u :=
        (hasFDerivAt_id u).prodMk (hasFDerivAt_const _ u)
      have hcomp := hgat.comp u hpair
      simpa [K, K', smul_eq_mul] using hcomp.const_mul (w_fac θ)
    obtain ⟨B_w, hB_w⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      hw_cont.continuousOn
    let B_g : ℝ := M₀ / s ^ (∑ j : Fin d, α j.succ)
    have hB_g_nn : 0 ≤ B_g := div_nonneg hM₀ (pow_nonneg hs0.le _)
    let rad_min : ℝ := min r_u (R - s)
    have hrad_pos : 0 < rad_min := lt_min hr_u (sub_pos.mpr hsR)
    have hball_U' : ∀ u ∈ Metric.ball u₀ r_u, ∀ θ : ℝ,
        Metric.ball (u, circleMap (a 0) s θ) rad_min ⊆ U' := by
      intro u hu θ
      rintro ⟨v, z⟩ hvz
      rw [Metric.mem_ball, Prod.dist_eq] at hvz
      have hv : dist v u < r_u := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hvz (min_le_left _ _))
      have hz : dist z (circleMap (a 0) s θ) < R - s :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hvz (min_le_right _ _))
      constructor
      · apply hδsub
        rw [Metric.mem_ball] at hu ⊢
        calc dist v u₀ ≤ dist v u + dist u u₀ := dist_triangle v u u₀
          _ < r_u + r_u := add_lt_add hv hu
          _ = δ := add_halves δ
      · rw [Metric.mem_ball]
        have hcs : dist (circleMap (a 0) s θ) (a 0) = s := by
          rw [dist_eq_norm, show circleMap (a 0) s θ - a 0 = circleMap 0 s θ by simp [circleMap],
            norm_circleMap_zero, abs_of_pos hs0]
        calc dist z (a 0) ≤ dist z (circleMap (a 0) s θ) + dist (circleMap (a 0) s θ) (a 0) :=
              dist_triangle _ _ _
          _ < (R - s) + s := add_lt_add_of_lt_of_le hz hcs.le
          _ = R := sub_add_cancel R s
    have hK'_bdd : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ∀ u ∈ Metric.ball u₀ r_u,
        ‖K' u θ‖ ≤ max B_w 0 * (B_g / rad_min) := by
      intro θ hθ u hu
      have hθ_icc : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
        exact ⟨hθ.1.le, hθ.2⟩
      have hw_le : ‖w_fac θ‖ ≤ max B_w 0 := (hB_w θ hθ_icc).trans (le_max_left _ _)
      have hfd_le : ‖fderiv ℂ g (u, circleMap (a 0) s θ)‖ ≤ B_g / rad_min :=
        norm_fderiv_le_of_differentiableOn_ball hrad_pos hB_g_nn
          (hg_diff.mono (hball_U' u hu θ)) (fun p hp => hg_bdd p (hball_U' u hu θ hp))
      have hinl_le : ‖ContinuousLinearMap.inl ℂ E ℂ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
      dsimp [K']
      calc ‖w_fac θ • ((fderiv ℂ g (u, circleMap (a 0) s θ)).comp (ContinuousLinearMap.inl ℂ E ℂ))‖
          = ‖w_fac θ‖ * ‖(fderiv ℂ g (u, circleMap (a 0) s θ)).comp (ContinuousLinearMap.inl ℂ E ℂ)‖ :=
            norm_smul _ _
        _ ≤ ‖w_fac θ‖ * (‖fderiv ℂ g (u, circleMap (a 0) s θ)‖ * ‖ContinuousLinearMap.inl ℂ E ℂ‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ max B_w 0 * ((B_g / rad_min) * 1) :=
            mul_le_mul hw_le (mul_le_mul hfd_le hinl_le (norm_nonneg _) (div_nonneg hB_g_nn hrad_pos.le))
              (by positivity) (le_max_right _ _)
        _ = max B_w 0 * (B_g / rad_min) := by rw [mul_one]
    have hK_cont : ∀ u ∈ U, Continuous (K u) := by
      intro u hu
      refine hw_cont.mul ?_
      exact hg_diff.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_circleMap (a 0) s))
        (fun θ => ⟨hu, hcirc_mem θ⟩)
    have hK'_cont : Continuous (K' u₀) := by
      rw [continuous_iff_continuousAt]
      intro θ₀
      have hfd_cont : ContinuousAt (fderiv ℂ g) (u₀, circleMap (a 0) s θ₀) :=
        continuousOn_fderiv_of_differentiableOn_ball hrad_pos hB_g_nn
          (hg_diff.mono (hball_U' u₀ (Metric.mem_ball_self hr_u) θ₀))
          (fun p hp => hg_bdd p (hball_U' u₀ (Metric.mem_ball_self hr_u) θ₀ hp))
      have hpair_cont : ContinuousAt (fun θ : ℝ => (u₀, circleMap (a 0) s θ)) θ₀ :=
        (continuous_const.prodMk (continuous_circleMap (a 0) s)).continuousAt
      have hcomp1 : ContinuousAt (fun θ : ℝ => fderiv ℂ g (u₀, circleMap (a 0) s θ)) θ₀ :=
        hfd_cont.comp (f := fun θ : ℝ => (u₀, circleMap (a 0) s θ)) hpair_cont
      have hcomp2 : ContinuousAt (fun θ : ℝ =>
          (fderiv ℂ g (u₀, circleMap (a 0) s θ)).comp (ContinuousLinearMap.inl ℂ E ℂ)) θ₀ :=
        ((ContinuousLinearMap.compL ℂ E (E × ℂ) ℂ).flip (ContinuousLinearMap.inl ℂ E ℂ)).continuous.continuousAt.comp hcomp1
      exact hw_cont.continuousAt.smul hcomp2
    have hfd_int := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (F := K) (F' := K') (x₀ := u₀) (s := Metric.ball u₀ r_u)
      (bound := fun _ => max B_w 0 * (B_g / rad_min))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u))
      (Filter.eventually_of_mem (hU.mem_nhds hu₀) fun u hu => (hK_cont u hu).aestronglyMeasurable)
      ((hK_cont u₀ hu₀).intervalIntegrable _ _)
      hK'_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hK'_bdd)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ u hu => hK_diff θ u hu)
    have hfun_eq : (fun u : E => polydiscCoeff (F u) a s α) =
        fun u : E => (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, K u θ := by
      funext u
      simp only [polydiscCoeff, circleIntegral, K, w_fac, G, g, smul_eq_mul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => by ring
    rw [hfun_eq]
    exact (hfd_int.const_mul _).differentiableAt.differentiableWithinAt

/-- Radius independence of `polydiscCoeff f a s α` for `0 < s₁, s₂ < R`. -/
lemma polydiscCoeff_eq_of_radii :
    ∀ {d : ℕ} {f : CVec d → ℂ} {a : CVec d} {s₁ s₂ R M₀ : ℝ},
      0 < s₁ → 0 < s₂ → s₁ < R → s₂ < R → 0 ≤ M₀ →
      DifferentiableOn ℂ f (openPolydisc a R) →
      (∀ ξ ∈ openPolydisc a R, ‖f ξ‖ ≤ M₀) →
      ∀ α : Fin d → ℕ,
        polydiscCoeff f a s₁ α = polydiscCoeff f a s₂ α
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | d + 1, f, a, s₁, s₂, R, M₀, hs₁0, hs₂0, hs₁R, hs₂R, hM₀, hf, hbdd, α => by
    -- First replace s₁ by s₂ in the inner polydiscCoeff using IH
    have hinner_eq : ∀ z ∈ Metric.ball (a 0) R,
        polydiscCoeff (fun ξ : CVec d => f (Fin.cons z ξ)) (Fin.tail a) s₁ (Fin.tail α) =
        polydiscCoeff (fun ξ : CVec d => f (Fin.cons z ξ)) (Fin.tail a) s₂ (Fin.tail α) := by
      intro z hz
      have hfz_diff : DifferentiableOn ℂ (fun ξ : CVec d => f (Fin.cons z ξ)) (openPolydisc (Fin.tail a) R) := by
        intro ξ hξ
        have hzR : ‖z - a 0‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hmem : Fin.cons z ξ ∈ openPolydisc a R := cons_mem_openPolydisc hzR hξ
        have hfat := hf.differentiableAt ((isOpen_openPolydisc a R).mem_nhds hmem)
        have hmap : Differentiable ℂ (fun ζ : CVec d => Fin.cons (α := fun _ => ℂ) z ζ) :=
          diff_finCons (differentiable_const z) differentiable_id
        exact (hfat.comp ξ (hmap ξ)).differentiableWithinAt
      have hfz_bdd : ∀ ξ ∈ openPolydisc (Fin.tail a) R, ‖f (Fin.cons z ξ)‖ ≤ M₀ := by
        intro ξ hξ
        have hzR : ‖z - a 0‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        exact hbdd (Fin.cons z ξ) (cons_mem_openPolydisc hzR hξ)
      exact polydiscCoeff_eq_of_radii hs₁0 hs₂0 hs₁R hs₂R hM₀ hfz_diff hfz_bdd (Fin.tail α)
    let g : ℂ → ℂ := fun z => polydiscCoeff (fun ξ : CVec d => f (Fin.cons z ξ)) (Fin.tail a) s₂ (Fin.tail α)
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (a 0) R) := by
      have hF : DifferentiableOn ℂ (Function.uncurry fun (z : ℂ) (ξ : CVec d) => f (Fin.cons z ξ))
          (Metric.ball (a 0) R ×ˢ openPolydisc (Fin.tail a) R) := by
        intro ⟨z, ξ⟩ ⟨hz, hξ⟩
        have hzR : ‖z - a 0‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hmem : Fin.cons z ξ ∈ openPolydisc a R := cons_mem_openPolydisc hzR hξ
        have hfat := hf.differentiableAt ((isOpen_openPolydisc a R).mem_nhds hmem)
        have hmap : Differentiable ℂ (fun p : ℂ × CVec d => Fin.cons (α := fun _ => ℂ) p.1 p.2) :=
          diff_finCons differentiable_fst differentiable_snd
        exact (hfat.comp (z, ξ) (hmap (z, ξ))).differentiableWithinAt
      have hFbdd : ∀ z ∈ Metric.ball (a 0) R, ∀ ξ ∈ openPolydisc (Fin.tail a) R, ‖f (Fin.cons z ξ)‖ ≤ M₀ := by
        intro z hz ξ hξ
        have hzR : ‖z - a 0‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        exact hbdd (Fin.cons z ξ) (cons_mem_openPolydisc hzR hξ)
      exact polydiscCoeff_differentiableOn_param Metric.isOpen_ball hs₂0 hs₂R hM₀ hF hFbdd (Fin.tail α)
    simp only [polydiscCoeff]
    congr 1
    have hcongr1 : ∮ z in C(a 0, s₁), (z - a 0)⁻¹ ^ (α 0) * (z - a 0)⁻¹ *
        polydiscCoeff (fun ξ : CVec d => f (Fin.cons z ξ)) (Fin.tail a) s₁ (Fin.tail α) =
        ∮ z in C(a 0, s₁), (z - a 0)⁻¹ ^ (α 0) * (z - a 0)⁻¹ * g z := by
      refine circleIntegral.integral_congr hs₁0.le fun z hz => ?_
      have hzb : z ∈ Metric.ball (a 0) R := by
        rw [Metric.mem_sphere] at hz; rw [Metric.mem_ball, hz]; exact hs₁R
      rw [hinner_eq z hzb]
    rw [hcongr1]
    have hann : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ ≤ r₂ → r₂ < R →
        ∮ z in C(a 0, r₁), (z - a 0)⁻¹ ^ (α 0) * (z - a 0)⁻¹ * g z =
        ∮ z in C(a 0, r₂), (z - a 0)⁻¹ ^ (α 0) * (z - a 0)⁻¹ * g z := by
      intro r₁ r₂ hr₁ hle hr₂
      have hdiff_ann : DifferentiableOn ℂ (fun z => (z - a 0)⁻¹ ^ (α 0) * (z - a 0)⁻¹ * g z)
          (Metric.closedBall (a 0) r₂ \ Metric.ball (a 0) r₁) := by
        intro z hz
        have hz_ne : z - a 0 ≠ 0 := by
          intro h0
          have hza : z = a 0 := sub_eq_zero.mp h0
          exact hz.2 (by rw [hza]; exact Metric.mem_ball_self hr₁)
        have hz_ball : z ∈ Metric.ball (a 0) R :=
          Metric.closedBall_subset_ball hr₂ hz.1
        have hinv : DifferentiableAt ℂ (fun w : ℂ => (w - a 0)⁻¹) z :=
          (differentiableAt_id.sub (differentiableAt_const (a 0))).inv hz_ne
        have hpow : DifferentiableAt ℂ (fun w : ℂ => (w - a 0)⁻¹ ^ (α 0)) z := by
          have : DifferentiableAt ℂ (fun u : ℂ => u ^ (α 0)) ((z - a 0)⁻¹) := by fun_prop
          exact this.comp z hinv
        have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - a 0)⁻¹ ^ (α 0) * (w - a 0)⁻¹) z :=
          hpow.mul hinv
        have h2 : DifferentiableAt ℂ g z := hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)
        exact (h1.mul h2).differentiableWithinAt
      exact (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
        hr₁ hle countable_empty hdiff_ann.continuousOn
        (fun z hz => hdiff_ann.differentiableAt (by
          have hopen : IsOpen (Metric.ball (a 0) r₂ \ Metric.closedBall (a 0) r₁) :=
            Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
          exact Filter.mem_of_superset (hopen.mem_nhds ⟨hz.1.1, hz.1.2⟩)
            (fun w hw => ⟨Metric.ball_subset_closedBall hw.1, fun hb => hw.2 (Metric.ball_subset_closedBall hb)⟩)))).symm
    rcases le_total s₁ s₂ with h | h
    · exact hann s₁ s₂ hs₁0 h hs₂R
    · exact (hann s₂ s₁ hs₂0 h hs₁R).symm

/-- Multivariable Cauchy bound at the full radius `R` (passing `s ↑ R`). -/
lemma polydiscCoeff_norm_le_full {d : ℕ} {f : CVec d → ℂ} {a : CVec d} {s R M₀ : ℝ}
    (hs0 : 0 < s) (hsR : s < R) (hM₀ : 0 ≤ M₀)
    (hf : DifferentiableOn ℂ f (openPolydisc a R))
    (hbdd : ∀ ξ ∈ openPolydisc a R, ‖f ξ‖ ≤ M₀)
    (α : Fin d → ℕ) :
    ‖polydiscCoeff f a s α‖ ≤ M₀ / R ^ (∑ j : Fin d, α j) := by
  have hle_all : ∀ s' : ℝ, 0 < s' → s' < R → ‖polydiscCoeff f a s α‖ ≤ M₀ / s' ^ (∑ j : Fin d, α j) := by
    intro s' hs'0 hs'R
    rw [polydiscCoeff_eq_of_radii hs0 hs'0 hsR hs'R hM₀ hf hbdd α]
    exact polydiscCoeff_norm_le hs'0 hs'R hM₀ hbdd α
  have htend : Tendsto (fun n : ℕ => M₀ / (R * (1 - (1 : ℝ) / ((n : ℝ) + 2))) ^ (∑ j : Fin d, α j))
      atTop (𝓝 (M₀ / R ^ (∑ j : Fin d, α j))) := by
    have hRpos : 0 < R := lt_trans hs0 hsR
    have h1 : Tendsto (fun n : ℕ => R * (1 - (1 : ℝ) / ((n : ℝ) + 2))) atTop (𝓝 (R * (1 - 0))) := by
      refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := h0.comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    rw [sub_zero, mul_one] at h1
    exact tendsto_const_nhds.div (h1.pow _) (pow_pos hRpos _).ne'
  refine ge_of_tendsto htend (Eventually.of_forall fun n => ?_)
  have hRpos : 0 < R := lt_trans hs0 hsR
  have hfac0 : 0 < 1 - (1 : ℝ) / ((n : ℝ) + 2) := by
    have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hfac1 : 1 - (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
    have : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
    linarith
  exact hle_all (R * (1 - (1 : ℝ) / ((n : ℝ) + 2))) (mul_pos hRpos hfac0) (by nlinarith)

/-- Multivariable Taylor series representation on `openPolydisc a R`. -/
lemma polydiscCoeff_hasSum :
    ∀ {d : ℕ} {f : CVec d → ℂ} {a : CVec d} {s R M₀ : ℝ},
      0 < s → s < R → 0 ≤ M₀ →
      DifferentiableOn ℂ f (openPolydisc a R) →
      (∀ ξ ∈ openPolydisc a R, ‖f ξ‖ ≤ M₀) →
      ∀ ξ ∈ openPolydisc a s,
        HasSum (fun α : Fin d → ℕ => polydiscCoeff f a s α * ∏ j : Fin d, (ξ j - a j) ^ α j) (f ξ)
  | 0, f, a, s, R, M₀, _, _, _, _, _, ξ, _ => by
    have hξ : ξ = ![] := Subsingleton.elim ξ ![]
    subst hξ
    simpa [polydiscCoeff] using hasSum_fintype (fun α : Fin 0 → ℕ => f ![] * 1)
  | d + 1, f, a, s, R, M₀, hs0, hsR, hM₀, hf, hbdd, ξ, hξ => by
    -- 1D power series in z = ξ 0 on ball (a 0) s
    let g : ℂ → ℂ := fun z => f (Fin.cons z (Fin.tail ξ))
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall (a 0) s) := by
      intro z hz
      have hzR : ‖z - a 0‖ < R := lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz) hsR
      have hmem : Fin.cons z (Fin.tail ξ) ∈ openPolydisc a R := by
        intro j; refine Fin.cases ?_ ?_ j
        · exact hzR
        · intro i; exact lt_trans (hξ i.succ) hsR
      have hfat := hf.differentiableAt ((isOpen_openPolydisc a R).mem_nhds hmem)
      have hmap : Differentiable ℂ (fun w : ℂ => Fin.cons w (Fin.tail ξ)) := by
        rw [differentiable_pi]; intro j
        refine Fin.cases ?_ ?_ j
        · change Differentiable ℂ (fun w : ℂ => w); fun_prop
        · intro i; change Differentiable ℂ (fun _ : ℂ => ξ i.succ); fun_prop
      exact (hfat.comp z (hmap z)).differentiableWithinAt
    let sNN : NNReal := ⟨s, hs0.le⟩
    have hsNN_pos : (0 : NNReal) < sNN := hs0
    have h1D := hg_diff.hasFPowerSeriesOnBall hsNN_pos
    have hξ0_mem : ξ 0 - a 0 ∈ Metric.eball (0 : ℂ) sNN := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      have hlt : ‖ξ 0 - a 0‖ < s := hξ 0
      exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hlt)
    have hsum1D := h1D.hasSum hξ0_mem
    have hcons_eq : Fin.cons (a 0 + (ξ 0 - a 0)) (Fin.tail ξ) = ξ := by
      funext j; refine Fin.cases (by simp) (fun i => by simp [Fin.cons_succ, Fin.tail]) j
    rw [show g (a 0 + (ξ 0 - a 0)) = f ξ from congrArg f hcons_eq] at hsum1D
    -- Identify each 1D Cauchy coefficient with ∑' β, polydiscCoeff f a s (Fin.cons n β) * ∏ j, (ξ j.succ - a j.succ)^β j
    have hq_lt : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ j : Fin (d + 1), ‖ξ j - a j‖ ≤ q * s := by
      let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (d + 1) => ‖ξ j - a j‖)
      have hm_nn : 0 ≤ m := le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖ξ j - a j‖) (Finset.mem_univ 0))
      have hm_lt : m < s := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ => hξ j
      refine ⟨m / s, div_nonneg hm_nn hs0.le, (div_lt_one hs0).mpr hm_lt, fun j => ?_⟩
      rw [div_mul_cancel₀ _ hs0.ne']
      exact Finset.le_sup' (fun j => ‖ξ j - a j‖) (Finset.mem_univ j)
    rcases hq_lt with ⟨q, hq0, hq1, hq_le⟩
    have hterm_bdd : ∀ (n : ℕ) (β : Fin d → ℕ), ∀ z ∈ Metric.sphere (a 0) s,
        ‖(z - a 0)⁻¹ ^ n * (z - a 0)⁻¹ *
          (polydiscCoeff (fun ζ : CVec d => f (Fin.cons z ζ)) (Fin.tail a) s β *
            ∏ j : Fin d, (ξ j.succ - a j.succ) ^ β j)‖ ≤
        (s ^ (n + 1))⁻¹ * M₀ * ∏ j : Fin d, q ^ β j := by
      intro n β z hz
      have hzs : ‖z - a 0‖ = s := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, hzs, norm_prod]
      have hpow : (s⁻¹) ^ n * s⁻¹ = (s ^ (n + 1))⁻¹ := by
        rw [inv_pow, ← mul_inv, pow_succ]
      rw [hpow]
      have hc_le : ‖polydiscCoeff (fun ζ : CVec d => f (Fin.cons z ζ)) (Fin.tail a) s β‖ ≤
          M₀ / s ^ (∑ j : Fin d, β j) := by
        apply polydiscCoeff_norm_le hs0 hsR hM₀
        intro ζ hζ; exact hbdd (Fin.cons z ζ) (cons_mem_openPolydisc (hzs.symm ▸ hsR) hζ)
      have hp_le : ∏ j : Fin d, ‖(ξ j.succ - a j.succ) ^ β j‖ ≤
          s ^ (∑ j : Fin d, β j) * ∏ j : Fin d, q ^ β j := by
        calc ∏ j : Fin d, ‖(ξ j.succ - a j.succ) ^ β j‖
            = ∏ j : Fin d, ‖ξ j.succ - a j.succ‖ ^ β j := by
              refine Finset.prod_congr rfl fun j _ => norm_pow _ _
          _ ≤ ∏ j : Fin d, (q * s) ^ β j :=
              prod_le_prod_nonneg Finset.univ (fun _ _ => pow_nonneg (norm_nonneg _) _)
                (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hq_le j.succ) _)
          _ = (∏ j : Fin d, q ^ β j) * (∏ j : Fin d, s ^ β j) := by
              simp_rw [mul_pow, Finset.prod_mul_distrib]
          _ = s ^ (∑ j : Fin d, β j) * ∏ j : Fin d, q ^ β j := by
              rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, mul_comm]
      have hcomb : ‖polydiscCoeff (fun ζ : CVec d => f (Fin.cons z ζ)) (Fin.tail a) s β‖ *
          ∏ j : Fin d, ‖(ξ j.succ - a j.succ) ^ β j‖ ≤ M₀ * ∏ j : Fin d, q ^ β j := by
        calc _ ≤ (M₀ / s ^ (∑ j : Fin d, β j)) * (s ^ (∑ j : Fin d, β j) * ∏ j : Fin d, q ^ β j) :=
              mul_le_mul hc_le hp_le (Finset.prod_nonneg fun _ _ => norm_nonneg _)
                (div_nonneg hM₀ (pow_nonneg hs0.le _))
          _ = M₀ * ∏ j : Fin d, q ^ β j := by field_simp [(pow_pos hs0 _).ne']
      calc (s ^ (n + 1))⁻¹ * (‖polydiscCoeff (fun ζ : CVec d => f (Fin.cons z ζ)) (Fin.tail a) s β‖ *
              ∏ j : Fin d, ‖(ξ j.succ - a j.succ) ^ β j‖)
          ≤ (s ^ (n + 1))⁻¹ * (M₀ * ∏ j : Fin d, q ^ β j) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ = (s ^ (n + 1))⁻¹ * M₀ * ∏ j : Fin d, q ^ β j := by ring
    have hpc_cont : ∀ β : Fin d → ℕ,
        ContinuousOn (fun z : ℂ => polydiscCoeff (fun ζ : CVec d => f (Fin.cons z ζ)) (Fin.tail a) s β)
          (Metric.sphere (a 0) s) := by
      intro β
      have hF : DifferentiableOn ℂ (Function.uncurry fun (z : ℂ) (ζ : CVec d) => f (Fin.cons z ζ))
          (Metric.ball (a 0) R ×ˢ openPolydisc (Fin.tail a) R) := by
        intro ⟨z, ζ⟩ ⟨hz, hζ⟩
        have hzR : ‖z - a 0‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have hmem : Fin.cons z ζ ∈ openPolydisc a R := cons_mem_openPolydisc hzR hζ
        have hfat := hf.differentiableAt ((isOpen_openPolydisc a R).mem_nhds hmem)
        have hmap : Differentiable ℂ (fun p : ℂ × CVec d => Fin.cons (α := fun _ => ℂ) p.1 p.2) :=
          diff_finCons differentiable_fst differentiable_snd
        exact (hfat.comp (z, ζ) (hmap (z, ζ))).differentiableWithinAt
      have hFbdd : ∀ z ∈ Metric.ball (a 0) R, ∀ ζ ∈ openPolydisc (Fin.tail a) R, ‖f (Fin.cons z ζ)‖ ≤ M₀ := by
        intro z hz ζ hζ
        have hzR : ‖z - a 0‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        exact hbdd (Fin.cons z ζ) (cons_mem_openPolydisc hzR hζ)
      have hd := polydiscCoeff_differentiableOn_param Metric.isOpen_ball hs0 hsR hM₀ hF hFbdd β
      exact hd.continuousOn.mono (fun z hz => by
        rw [Metric.mem_sphere] at hz; rw [Metric.mem_ball, hz]; exact hsR)
    have hcoeff_1D : ∀ n : ℕ,
        (cauchyPowerSeries g (a 0) sNN n (fun _ => ξ 0 - a 0)) =
        ∑' β : Fin d → ℕ,
          polydiscCoeff f a s (Fin.cons n β) * ∏ j : Fin (d + 1), (ξ j - a j) ^ (Fin.cons n β) j := by
      intro n
      have h1d_apply : cauchyPowerSeries g (a 0) sNN n (fun _ => ξ 0 - a 0) =
          (ξ 0 - a 0) ^ n * ((2 * Real.pi * Complex.I)⁻¹ *
            ∮ z in C(a 0, s), (z - a 0)⁻¹ ^ n * (z - a 0)⁻¹ * g z) := by
        rw [cauchyPowerSeries_apply]
        change (2 * Real.pi * Complex.I)⁻¹ *
            ∮ z in C(a 0, s), ((ξ 0 - a 0) / (z - a 0)) ^ n * ((z - a 0)⁻¹ * g z) = _
        have heq : ∮ z in C(a 0, s), ((ξ 0 - a 0) / (z - a 0)) ^ n * ((z - a 0)⁻¹ * g z) =
            (ξ 0 - a 0) ^ n * ∮ z in C(a 0, s), (z - a 0)⁻¹ ^ n * (z - a 0)⁻¹ * g z := by
          rw [← smul_eq_mul, ← circleIntegral.integral_smul]
          refine circleIntegral.integral_congr hs0.le fun z _ => by
            simp only [smul_eq_mul, div_eq_mul_inv, mul_pow]; ring
        rw [heq]; ring
      rw [h1d_apply]
      let term : (Fin d → ℕ) → ℂ → ℂ := fun β z =>
        (z - a 0)⁻¹ ^ n * (z - a 0)⁻¹ *
          (polydiscCoeff (fun ζ : CVec d => f (Fin.cons z ζ)) (Fin.tail a) s β *
            ∏ j : Fin d, (ξ j.succ - a j.succ) ^ β j)
      have hsum_u : Summable (fun β : Fin d → ℕ => (s ^ (n + 1))⁻¹ * M₀ * ∏ j : Fin d, q ^ β j) :=
        (summable_mv_geom hq0 hq1).1.mul_left _
      have hunif : TendstoUniformlyOn
          (fun (F : Finset (Fin d → ℕ)) (z : ℂ) => ∑ β ∈ F, term β z)
          (fun z : ℂ => (z - a 0)⁻¹ ^ n * (z - a 0)⁻¹ * g z) atTop (Metric.sphere (a 0) s) := by
        have ht1 := tendstoUniformlyOn_tsum_bound hsum_u (fun β z hz => hterm_bdd n β z hz)
        refine ht1.congr_right fun z hz => ?_
        have hzs : ‖z - a 0‖ = s := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hfz_diff : DifferentiableOn ℂ (fun ζ : CVec d => f (Fin.cons z ζ)) (openPolydisc (Fin.tail a) R) := by
          intro ζ hζ
          have hmem : Fin.cons z ζ ∈ openPolydisc a R := cons_mem_openPolydisc (hzs.symm ▸ hsR) hζ
          have hfat := hf.differentiableAt ((isOpen_openPolydisc a R).mem_nhds hmem)
          have hmap : Differentiable ℂ (fun ζ' : CVec d => Fin.cons (α := fun _ => ℂ) z ζ') :=
            diff_finCons (differentiable_const z) differentiable_id
          exact (hfat.comp ζ (hmap ζ)).differentiableWithinAt
        have hfz_bdd : ∀ ζ ∈ openPolydisc (Fin.tail a) R, ‖f (Fin.cons z ζ)‖ ≤ M₀ := fun ζ hζ =>
          hbdd (Fin.cons z ζ) (cons_mem_openPolydisc (hzs.symm ▸ hsR) hζ)
        have hih := polydiscCoeff_hasSum hs0 hsR hM₀ hfz_diff hfz_bdd (Fin.tail ξ) (fun i => by simpa [Fin.tail] using hξ i.succ)
        have hmul := hih.mul_left ((z - a 0)⁻¹ ^ n * (z - a 0)⁻¹)
        exact hmul.tsum_eq
      have hcont_F : ∀ F : Finset (Fin d → ℕ),
          ContinuousOn (fun z : ℂ => ∑ β ∈ F, term β z) (Metric.sphere (a 0) s) := by
        intro F
        refine continuousOn_finset_sum_aux F fun β _ => ?_
        have hinv_cont : ContinuousOn (fun z : ℂ => (z - a 0)⁻¹) (Metric.sphere (a 0) s) := by
          refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_
          have hzs : ‖z - a 0‖ = s := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
          rw [h0, norm_zero] at hzs; linarith
        exact ((hinv_cont.pow n).mul hinv_cont).mul ((hpc_cont β).mul continuousOn_const)
      have htend_int := hunif.tendsto_circleIntegral_of_continuousOn hs0.le
        (Filter.Eventually.of_forall hcont_F)
      have hterm_int : ∀ F : Finset (Fin d → ℕ),
          (ξ 0 - a 0) ^ n * ((2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(a 0, s), ∑ β ∈ F, term β z) =
          ∑ β ∈ F, polydiscCoeff f a s (Fin.cons n β) * ∏ j : Fin (d + 1), (ξ j - a j) ^ (Fin.cons n β) j := by
        intro F
        have hint_sum : ∮ z in C(a 0, s), ∑ β ∈ F, term β z = ∑ β ∈ F, ∮ z in C(a 0, s), term β z := by
          refine circleIntegral_finset_sum F fun β _ => ?_
          have hinv_cont : ContinuousOn (fun z : ℂ => (z - a 0)⁻¹) (Metric.sphere (a 0) s) := by
            refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_
            have hzs : ‖z - a 0‖ = s := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
            rw [h0, norm_zero] at hzs; linarith
          exact (((hinv_cont.pow n).mul hinv_cont).mul ((hpc_cont β).mul continuousOn_const)).circleIntegrable hs0.le
        rw [hint_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hpull : ∮ z in C(a 0, s), term β z =
            (∏ j : Fin d, (ξ j.succ - a j.succ) ^ β j) *
              ∮ z in C(a 0, s), (z - a 0)⁻¹ ^ n * (z - a 0)⁻¹ *
                polydiscCoeff (fun ζ : CVec d => f (Fin.cons z ζ)) (Fin.tail a) s β := by
          rw [← smul_eq_mul, ← circleIntegral.integral_smul]
          refine circleIntegral.integral_congr hs0.le fun z _ => by
            dsimp [term]; simp [smul_eq_mul]; ring
        rw [hpull, Fin.prod_univ_succ]
        change (ξ 0 - a 0) ^ n * ((2 * Real.pi * Complex.I)⁻¹ *
            ((∏ j : Fin d, (ξ j.succ - a j.succ) ^ β j) *
              ∮ z in C(a 0, s), (z - a 0)⁻¹ ^ n * (z - a 0)⁻¹ *
                polydiscCoeff (fun ζ : CVec d => f (Fin.cons z ζ)) (Fin.tail a) s β)) =
          ((2 * Real.pi * Complex.I)⁻¹ *
            ∮ z in C(a 0, s), (z - a 0)⁻¹ ^ n * (z - a 0)⁻¹ *
              polydiscCoeff (fun ζ : CVec d => f (Fin.cons z ζ)) (Fin.tail a) s β) *
            ((ξ 0 - a 0) ^ n * ∏ j : Fin d, (ξ j.succ - a j.succ) ^ β j)
        ring
      have htend_full := (htend_int.const_mul (2 * Real.pi * Complex.I)⁻¹).const_mul ((ξ 0 - a 0) ^ n)
      have hhas_beta : HasSum (fun β : Fin d → ℕ =>
          polydiscCoeff f a s (Fin.cons n β) * ∏ j : Fin (d + 1), (ξ j - a j) ^ (Fin.cons n β) j)
          ((ξ 0 - a 0) ^ n * ((2 * Real.pi * Complex.I)⁻¹ *
            ∮ z in C(a 0, s), (z - a 0)⁻¹ ^ n * (z - a 0)⁻¹ * g z)) := by
        rw [HasSum]
        exact htend_full.congr (fun F => hterm_int F)
      exact hhas_beta.tsum_eq.symm
    let e : (Fin (d + 1) → ℕ) ≃ ℕ × (Fin d → ℕ) :=
      { toFun := fun α => (α 0, Fin.tail α)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun α => by funext j; refine Fin.cases (by simp) (fun i => by simp [Fin.tail]) j
        right_inv := fun ⟨n, β⟩ => by ext <;> simp }
    have hnorm_sum : Summable (fun α : Fin (d + 1) → ℕ =>
        ‖polydiscCoeff f a s α * ∏ j : Fin (d + 1), (ξ j - a j) ^ α j‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun α => ?_)
        ((summable_mv_geom hq0 hq1).1.mul_left M₀)
      rw [norm_mul, norm_prod]
      have hc := polydiscCoeff_norm_le hs0 hsR hM₀ hbdd α
      have hp : ∏ j : Fin (d + 1), ‖(ξ j - a j) ^ α j‖ ≤
          s ^ (∑ j : Fin (d + 1), α j) * ∏ j : Fin (d + 1), q ^ α j := by
        calc ∏ j : Fin (d + 1), ‖(ξ j - a j) ^ α j‖
            = ∏ j : Fin (d + 1), ‖ξ j - a j‖ ^ α j :=
              Finset.prod_congr rfl fun j _ => norm_pow _ _
          _ ≤ ∏ j : Fin (d + 1), (q * s) ^ α j :=
              prod_le_prod_nonneg Finset.univ (fun _ _ => pow_nonneg (norm_nonneg _) _)
                (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hq_le j) _)
          _ = s ^ (∑ j : Fin (d + 1), α j) * ∏ j : Fin (d + 1), q ^ α j := by
              simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
      calc ‖polydiscCoeff f a s α‖ * ∏ j : Fin (d + 1), ‖(ξ j - a j) ^ α j‖
          ≤ (M₀ / s ^ (∑ j : Fin (d + 1), α j)) *
              (s ^ (∑ j : Fin (d + 1), α j) * ∏ j : Fin (d + 1), q ^ α j) :=
            mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _)
              (div_nonneg hM₀ (pow_nonneg hs0.le _))
        _ = M₀ * ∏ j : Fin (d + 1), q ^ α j := by field_simp [(pow_pos hs0 _).ne']
    have hsum_all : Summable (fun α : Fin (d + 1) → ℕ =>
        polydiscCoeff f a s α * ∏ j : Fin (d + 1), (ξ j - a j) ^ α j) :=
      Summable.of_norm hnorm_sum
    have htsum_eq : ∑' α : Fin (d + 1) → ℕ,
        polydiscCoeff f a s α * ∏ j : Fin (d + 1), (ξ j - a j) ^ α j = f ξ := by
      have hprod_sum : Summable (fun p : ℕ × (Fin d → ℕ) =>
          polydiscCoeff f a s (Fin.cons p.1 p.2) * ∏ j : Fin (d + 1), (ξ j - a j) ^ (Fin.cons p.1 p.2) j) :=
        e.symm.summable_iff.mpr hsum_all
      calc ∑' α : Fin (d + 1) → ℕ,
              polydiscCoeff f a s α * ∏ j : Fin (d + 1), (ξ j - a j) ^ α j
          = ∑' p : ℕ × (Fin d → ℕ),
              polydiscCoeff f a s (Fin.cons p.1 p.2) * ∏ j : Fin (d + 1), (ξ j - a j) ^ (Fin.cons p.1 p.2) j :=
            (e.symm.tsum_eq _).symm
        _ = ∑' n : ℕ, ∑' β : Fin d → ℕ,
              polydiscCoeff f a s (Fin.cons n β) * ∏ j : Fin (d + 1), (ξ j - a j) ^ (Fin.cons n β) j :=
            hprod_sum.tsum_prod
        _ = ∑' n : ℕ, cauchyPowerSeries g (a 0) sNN n (fun _ => ξ 0 - a 0) :=
            tsum_congr fun n => (hcoeff_1D n).symm
        _ = f ξ := hsum1D.tsum_eq
    rw [← htsum_eq]
    exact hsum_all.hasSum

/-! ### Part 3: One-step extension and polydisc chain -/

private lemma isOpen_l2BallC {k : ℕ} (c : CVec k) (ρ : ℝ) :
    IsOpen {u : CVec k | l2NormC (u - c) < ρ} := by
  have hcont : Continuous (fun u : CVec k => l2NormC (u - c)) := by
    unfold l2NormC; fun_prop
  exact isOpen_lt hcont continuous_const

/-- Identity theorem on an open polydisc `openPolydisc a R`: two holomorphic functions agreeing
on a smaller open polydisc `openPolydisc a r` (`0 < r ≤ R`) agree on `openPolydisc a R`. -/
private lemma eqOn_openPolydisc_of_eqOn_sub {d : ℕ} {a : CVec d} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) {f g : CVec d → ℂ}
    (hf : DifferentiableOn ℂ f (openPolydisc a R))
    (hg : DifferentiableOn ℂ g (openPolydisc a R))
    (heq : ∀ ξ ∈ openPolydisc a r, f ξ = g ξ) :
    ∀ ξ ∈ openPolydisc a R, f ξ = g ξ := by
  intro ξ hξ
  -- Slice along the complex line ζ ↦ a + ζ • (ξ - a) on the open disc containing [0, 1]
  have hq : ∃ t : ℝ, 1 < t ∧ ∀ j : Fin d, t * ‖ξ j - a j‖ < R := by
    by_cases h0 : d = 0
    · exact ⟨2, by norm_num, fun j => Fin.elim0 (h0 ▸ j)⟩
    · haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero h0⟩⟩
      let m : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin d => ‖ξ j - a j‖)
      have hm_lt : m < R := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ => hξ j
      by_cases hm0 : m = 0
      · refine ⟨2, by norm_num, fun j => ?_⟩
        have hj : ‖ξ j - a j‖ ≤ 0 := hm0 ▸ Finset.le_sup' (fun j => ‖ξ j - a j‖) (Finset.mem_univ j)
        have : ‖ξ j - a j‖ = 0 := le_antisymm hj (norm_nonneg _)
        rw [this, mul_zero]; linarith
      · have hm_pos : 0 < m := lt_of_le_of_ne
          (le_trans (norm_nonneg _) (Finset.le_sup' (fun j => ‖ξ j - a j‖) (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero h0⟩)))
          (Ne.symm hm0)
        refine ⟨(1 + R / m) / 2, by have : 1 < R / m := (one_lt_div hm_pos).mpr hm_lt; linarith, fun j => ?_⟩
        have hj : ‖ξ j - a j‖ ≤ m := Finset.le_sup' (fun j => ‖ξ j - a j‖) (Finset.mem_univ j)
        have h1 : (1 + R / m) / 2 * m = (m + R) / 2 := by field_simp [hm_pos.ne']
        have hpos_f : 0 ≤ (1 + R / m) / 2 := by
          have : 0 < R / m := div_pos (lt_of_lt_of_le hr hrR) hm_pos
          linarith
        have h2 : (1 + R / m) / 2 * ‖ξ j - a j‖ ≤ (1 + R / m) / 2 * m :=
          mul_le_mul_of_nonneg_left hj hpos_f
        linarith
  rcases hq with ⟨t, ht1, htR⟩
  let φ : ℂ → CVec d := fun ζ => fun j => a j + ζ * (ξ j - a j)
  have hφ_mem : ∀ ζ ∈ Metric.ball (0 : ℂ) t, φ ζ ∈ openPolydisc a R := by
    intro ζ hζ j
    have hζt : ‖ζ‖ < t := by simpa [Metric.mem_ball] using hζ
    dsimp [φ]
    rw [add_sub_cancel_left, norm_mul]
    calc ‖ζ‖ * ‖ξ j - a j‖ ≤ t * ‖ξ j - a j‖ := mul_le_mul_of_nonneg_right hζt.le (norm_nonneg _)
      _ < R := htR j
  have hφ_diff : Differentiable ℂ φ := by
    rw [differentiable_pi]; intro j
    change Differentiable ℂ (fun ζ : ℂ => a j + ζ * (ξ j - a j)); fun_prop
  have hfφ : AnalyticOnNhd ℂ (f ∘ φ) (Metric.ball (0 : ℂ) t) :=
    (DifferentiableOn.analyticOnNhd
      (fun ζ hζ => ((hf.differentiableAt ((isOpen_openPolydisc a R).mem_nhds (hφ_mem ζ hζ))).comp ζ (hφ_diff ζ)).differentiableWithinAt)
      Metric.isOpen_ball)
  have hgφ : AnalyticOnNhd ℂ (g ∘ φ) (Metric.ball (0 : ℂ) t) :=
    (DifferentiableOn.analyticOnNhd
      (fun ζ hζ => ((hg.differentiableAt ((isOpen_openPolydisc a R).mem_nhds (hφ_mem ζ hζ))).comp ζ (hφ_diff ζ)).differentiableWithinAt)
      Metric.isOpen_ball)
  have hev : (f ∘ φ) =ᶠ[𝓝 (0 : ℂ)] (g ∘ φ) := by
    have hopen : IsOpen (φ ⁻¹' openPolydisc a r) := (isOpen_openPolydisc a r).preimage hφ_diff.continuous
    have h0 : (0 : ℂ) ∈ φ ⁻¹' openPolydisc a r := by
      intro j; simp [φ, hr]
    exact Filter.eventually_of_mem (hopen.mem_nhds h0) fun ζ hζ => heq (φ ζ) hζ
  have heq_on := hfφ.eqOn_of_preconnected_of_eventuallyEq hgφ
    (convex_ball (0 : ℂ) t).isPreconnected (Metric.mem_ball_self (by linarith)) hev
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) t := by simpa [Metric.mem_ball] using ht1
  have hφ1 : φ 1 = ξ := by funext j; simp [φ]
  have := heq_on h1_mem
  simpa [Function.comp, hφ1] using this

/-- One-step polydisc extension (Section 4.1, "One step"). -/
private lemma cross_one_step {k d : ℕ}
    {u₀ : RVec k} {ρ r R M₀ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hrR : r < R) (hM₀ : 0 ≤ M₀)
    (a : CVec d)
    (F : CVec k → CVec d → ℂ)
    (hF_joint : DifferentiableOn ℂ (Function.uncurry F)
      ({u : CVec k | l2NormC (u - rToC u₀) < ρ} ×ˢ openPolydisc a r))
    (hF_bdd_joint : ∀ u : CVec k, l2NormC (u - rToC u₀) < ρ →
      ∀ ξ ∈ openPolydisc a r, ‖F u ξ‖ ≤ M₀)
    (hF_real_holo : ∀ x : RVec k, l2NormR (x - u₀) < ρ →
      DifferentiableOn ℂ (F (rToC x)) (openPolydisc a R))
    (hF_real_bdd : ∀ x : RVec k, l2NormR (x - u₀) < ρ →
      ∀ ξ ∈ openPolydisc a R, ‖F (rToC x) ξ‖ ≤ M₀)
    {R' : ℝ} (hR'0 : 0 < R') (hR'lt : R' < R) :
    ∃ (ρ₁ M₁ : ℝ) (F_tilde : CVec k → CVec d → ℂ),
      0 < ρ₁ ∧ ρ₁ ≤ ρ ∧ 0 ≤ M₁ ∧
      DifferentiableOn ℂ (Function.uncurry F_tilde)
        ({u : CVec k | l2NormC (u - rToC u₀) < ρ₁} ×ˢ openPolydisc a R') ∧
      (∀ u : CVec k, l2NormC (u - rToC u₀) < ρ₁ →
        ∀ ξ ∈ openPolydisc a R', ‖F_tilde u ξ‖ ≤ M₁) ∧
      (∀ x : RVec k, l2NormR (x - u₀) < ρ₁ →
        ∀ ξ ∈ openPolydisc a R', F_tilde (rToC x) ξ = F (rToC x) ξ) := by
  have hR0 : 0 < R := lt_trans hr hrR
  -- Choose ε ∈ (0, 1) small enough that R_ε = R^(1-ε) * r^ε > R'
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ R' < R ^ (1 - ε) * r ^ ε := by
    have htend : Tendsto (fun ε : ℝ => R ^ (1 - ε) * r ^ ε) (𝓝 0) (𝓝 (R ^ (1 - (0 : ℝ)) * r ^ (0 : ℝ))) := by
      refine (ContinuousAt.rpow continuousAt_const (continuousAt_const.sub continuousAt_id) (Or.inl hR0.ne')).mul ?_
      exact ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl hr.ne')
    simp only [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one] at htend
    have hmem : Set.Ioi R' ∈ 𝓝 R := Ioi_mem_nhds hR'lt
    have hev := htend.eventually hmem
    obtain ⟨δ', hδ'0, hδ'⟩ := Metric.eventually_nhds_iff.mp hev
    let ε := min (1 / 2) (δ' / 2)
    refine ⟨ε, by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    apply hδ'
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε)]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ'0)
  rcases hε_exists with ⟨ε, hε0, hε1, hR'Rε⟩
  let Rε : ℝ := R ^ (1 - ε) * r ^ ε
  have hRε_pos : 0 < Rε := mul_pos (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hr _)
  obtain ⟨δ, hδ0, htwo⟩ := lemma_2_1_two_constants (k := k) hε0 hε1
  let ρ₁ : ℝ := min (ρ / 2) (δ * ρ)
  have hρ₁_pos : 0 < ρ₁ := lt_min (half_pos hρ) (mul_pos hδ0 hρ)
  have hρ₁_le : ρ₁ ≤ ρ := le_trans (min_le_left _ _) (by linarith)
  let s : ℝ := r / 2
  have hs0 : 0 < s := half_pos hr
  have hsr : s < r := half_lt_self hr
  have hsR : s < R := lt_trans hsr hrR
  let c : (Fin d → ℕ) → CVec k → ℂ := fun α u => polydiscCoeff (F u) a s α
  let U : Set (CVec k) := {u : CVec k | l2NormC (u - rToC u₀) < ρ}
  have hU_open : IsOpen U := isOpen_l2BallC (rToC u₀) ρ
  have hc_diff : ∀ α : Fin d → ℕ, DifferentiableOn ℂ (c α) U := fun α =>
    polydiscCoeff_differentiableOn_param hU_open hs0 hsr hM₀ hF_joint hF_bdd_joint α
  have hc_bdd_U : ∀ α : Fin d → ℕ, ∀ u ∈ U, ‖c α u‖ ≤ M₀ / r ^ (∑ j : Fin d, α j) := by
    intro α u hu
    have hFu_diff : DifferentiableOn ℂ (F u) (openPolydisc a r) := by
      intro ξ hξ
      have hfat : DifferentiableAt ℂ (Function.uncurry F) (u, ξ) :=
        hF_joint.differentiableAt ((hU_open.prod (isOpen_openPolydisc a r)).mem_nhds ⟨hu, hξ⟩)
      have hpair : DifferentiableAt ℂ (fun ζ : CVec d => (u, ζ)) ξ :=
        (differentiableAt_const u).prodMk differentiableAt_id
      have hcomp : DifferentiableAt ℂ (fun ζ : CVec d => F u ζ) ξ := hfat.comp ξ hpair
      exact hcomp.differentiableWithinAt
    exact polydiscCoeff_norm_le_full hs0 hsr hM₀ hFu_diff (hF_bdd_joint u hu) α
  have hc_bdd_real : ∀ α : Fin d → ℕ, ∀ x : RVec k, l2NormR (x - u₀) < ρ →
      ‖c α (rToC x)‖ ≤ (M₀ / r ^ (∑ j : Fin d, α j)) * (r / R) ^ (∑ j : Fin d, α j) := by
    intro α x hx
    have hbd := polydiscCoeff_norm_le_full hs0 hsR hM₀ (hF_real_holo x hx) (hF_real_bdd x hx) α
    have heq : (M₀ / r ^ (∑ j : Fin d, α j)) * (r / R) ^ (∑ j : Fin d, α j) =
        M₀ / R ^ (∑ j : Fin d, α j) := by
      rw [div_pow]; field_simp [(pow_pos hr _).ne', (pow_pos hR0 _).ne']
    rw [heq]; exact hbd
  -- Apply Lemma 2.1 to each c α
  have hc_bdd_U1 : ∀ α : Fin d → ℕ, ∀ u : CVec k, l2NormC (u - rToC u₀) < ρ₁ →
      ‖c α u‖ ≤ M₀ / Rε ^ (∑ j : Fin d, α j) := by
    intro α u hu
    have hre_lt : l2NormR (reVec u - u₀) < ρ / 2 := by
      have hle : l2NormR (reVec u - u₀) ≤ l2NormC (u - rToC u₀) := by
        unfold l2NormR l2NormC reVec rToC
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |(u i - (u₀ i : ℂ)).re| ≤ ‖u i - (u₀ i : ℂ)‖ := Complex.abs_re_le_norm _
        have h2 : (u i - (u₀ i : ℂ)).re = (u i).re - u₀ i := by simp
        rw [h2] at h1
        have hsq : ((u i).re - u₀ i) ^ 2 = |(u i).re - u₀ i| ^ 2 := (sq_abs _).symm
        rw [Pi.sub_apply, Pi.sub_apply, hsq]
        nlinarith [abs_nonneg ((u i).re - u₀ i), norm_nonneg (u i - (u₀ i : ℂ))]
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hu (min_le_left _ _))
    have him_le : l2NormR (imVec u) ≤ δ * ρ := by
      have hle : l2NormR (imVec u) ≤ l2NormC (u - rToC u₀) := by
        unfold l2NormR l2NormC imVec rToC
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |(u i - (u₀ i : ℂ)).im| ≤ ‖u i - (u₀ i : ℂ)‖ := Complex.abs_im_le_norm _
        have h2 : (u i - (u₀ i : ℂ)).im = (u i).im := by simp
        rw [h2] at h1
        have hsq : (u i).im ^ 2 = |(u i).im| ^ 2 := (sq_abs _).symm
        rw [Pi.sub_apply, hsq]
        nlinarith [abs_nonneg (u i).im, norm_nonneg (u i - (u₀ i : ℂ))]
      exact le_trans hle (le_trans hu.le (min_le_right _ _))
    let N : ℕ := ∑ j : Fin d, α j
    have hq0 : 0 < (r / R) ^ N := pow_pos (div_pos hr hR0) N
    have hq1 : (r / R) ^ N ≤ 1 := pow_le_one₀ (div_nonneg hr.le hR0.le) ((div_le_one hR0).mpr hrR.le)
    have hbd := htwo u₀ hρ (div_nonneg hM₀ (pow_nonneg hr.le N)) hq0 hq1 (c α)
      (hc_diff α) (hc_bdd_U α) (hc_bdd_real α) u hre_lt him_le
    have heq : (M₀ / r ^ N) * ((r / R) ^ N) ^ (1 - ε) = M₀ / Rε ^ N := by
      have hpow1 : ((r / R) ^ N) ^ (1 - ε) = ((r / R) ^ (1 - ε)) ^ N := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hr.le hR0.le),
          ← Real.rpow_mul (div_nonneg hr.le hR0.le), mul_comm]
      have hpow2 : (r / R) ^ (1 - ε) = r ^ (1 - ε) / R ^ (1 - ε) :=
        Real.div_rpow hr.le hR0.le (1 - ε)
      have hpow3 : r⁻¹ * (r ^ (1 - ε) / R ^ (1 - ε)) = Rε⁻¹ := by
        have hr1 : r ^ (1 - ε) = r * (r ^ ε)⁻¹ := by
          rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
        rw [hr1]
        dsimp [Rε]
        have hr_ne : r ≠ 0 := hr.ne'
        have hR_ne : R ^ (1 - ε) ≠ 0 := (Real.rpow_pos_of_pos hR0 (1 - ε)).ne'
        have hre_ne : r ^ ε ≠ 0 := (Real.rpow_pos_of_pos hr ε).ne'
        field_simp [hr_ne, hR_ne, hre_ne]
      rw [hpow1, hpow2, div_eq_mul_inv (a := M₀), div_eq_mul_inv (a := M₀), mul_assoc, ← inv_pow, ← mul_pow, hpow3, inv_pow]
    exact hbd.trans_eq heq
  -- Define F_tilde by power series on U₁ ×ˢ openPolydisc a R'
  let F_tilde : CVec k → CVec d → ℂ := fun u ξ =>
    ∑' α : Fin d → ℕ, c α u * ∏ j : Fin d, (ξ j - a j) ^ α j
  let q' : ℝ := R' / Rε
  have hq'0 : 0 ≤ q' := div_nonneg hR'0.le hRε_pos.le
  have hq'1 : q' < 1 := (div_lt_one hRε_pos).mpr hR'Rε
  let M₁ : ℝ := M₀ * ((1 - q')⁻¹) ^ d
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg hM₀ (pow_nonneg (inv_nonneg.mpr (by linarith)) d)
  let U₁ : Set (CVec k) := {u : CVec k | l2NormC (u - rToC u₀) < ρ₁}
  have hU₁_open : IsOpen U₁ := isOpen_l2BallC (rToC u₀) ρ₁
  have hterm_le : ∀ α : Fin d → ℕ, ∀ p ∈ U₁ ×ˢ openPolydisc a R',
      ‖c α p.1 * ∏ j : Fin d, (p.2 j - a j) ^ α j‖ ≤ M₀ * ∏ j : Fin d, q' ^ α j := by
    rintro α ⟨u, ξ⟩ ⟨hu, hξ⟩
    rw [norm_mul, norm_prod]
    have hc := hc_bdd_U1 α u hu
    have hp : ∏ j : Fin d, ‖(ξ j - a j) ^ α j‖ ≤
        Rε ^ (∑ j : Fin d, α j) * ∏ j : Fin d, q' ^ α j := by
      calc ∏ j : Fin d, ‖(ξ j - a j) ^ α j‖
          = ∏ j : Fin d, ‖ξ j - a j‖ ^ α j := Finset.prod_congr rfl fun j _ => norm_pow _ _
        _ ≤ ∏ j : Fin d, R' ^ α j :=
            prod_le_prod_nonneg Finset.univ (fun _ _ => pow_nonneg (norm_nonneg _) _)
              (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hξ j).le _)
        _ = ∏ j : Fin d, (q' * Rε) ^ α j := by
            refine Finset.prod_congr rfl fun j _ => by
              dsimp [q']; rw [div_mul_cancel₀ _ hRε_pos.ne']
        _ = Rε ^ (∑ j : Fin d, α j) * ∏ j : Fin d, q' ^ α j := by
            simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
    calc ‖c α u‖ * ∏ j : Fin d, ‖(ξ j - a j) ^ α j‖
        ≤ (M₀ / Rε ^ (∑ j : Fin d, α j)) * (Rε ^ (∑ j : Fin d, α j) * ∏ j : Fin d, q' ^ α j) :=
          mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (div_nonneg hM₀ (pow_nonneg hRε_pos.le _))
      _ = M₀ * ∏ j : Fin d, q' ^ α j := by field_simp [(pow_pos hRε_pos _).ne']
  have hF_tilde_diff : DifferentiableOn ℂ (Function.uncurry F_tilde) (U₁ ×ˢ openPolydisc a R') := by
    refine differentiableOn_tsum_of_summable_norm_mv (hU₁_open.prod (isOpen_openPolydisc a R'))
      ((summable_mv_geom hq'0 hq'1).1.mul_left M₀) (fun α => ?_) hterm_le
    intro ⟨u, ξ⟩ ⟨hu, _⟩
    have huU : u ∈ U := lt_of_lt_of_le hu hρ₁_le
    have h1 : DifferentiableAt ℂ (fun p : CVec k × CVec d => c α p.1) (u, ξ) :=
      ((hc_diff α).differentiableAt (hU_open.mem_nhds huU)).comp (u, ξ) differentiableAt_fst
    have h2 : DifferentiableAt ℂ (fun p : CVec k × CVec d => ∏ j : Fin d, (p.2 j - a j) ^ α j) (u, ξ) := by
      have hprod_diff : ∀ s : Finset (Fin d), Differentiable ℂ (fun p : CVec k × CVec d => ∏ j ∈ s, (p.2 j - a j) ^ α j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using differentiable_const (1 : ℂ)
        | @insert j s hj ih =>
          have hfun : (fun p : CVec k × CVec d => ∏ i ∈ insert j s, (p.2 i - a i) ^ α i) =
              fun p => (p.2 j - a j) ^ α j * ∏ i ∈ s, (p.2 i - a i) ^ α i := by
            funext p; exact Finset.prod_insert hj
          rw [hfun]
          have h1 : Differentiable ℂ (fun p : CVec k × CVec d => (p.2 j - a j) ^ α j) := by
            have hlin : Differentiable ℂ (fun p : CVec k × CVec d => p.2 j - a j) := by fun_prop
            induction α j with
            | zero => simp
            | succ n ihn =>
              have hfun : (fun p : CVec k × CVec d => (p.2 j - a j) ^ (n + 1)) =
                  fun p => (p.2 j - a j) ^ n * (p.2 j - a j) := by
                funext p; exact pow_succ _ n
              rw [hfun]
              exact fun p => (ihn p).mul (hlin p)
          exact h1.mul ih
      exact hprod_diff Finset.univ (u, ξ)
    exact (h1.mul h2).differentiableWithinAt
  have hF_tilde_bdd : ∀ u ∈ U₁, ∀ ξ ∈ openPolydisc a R', ‖F_tilde u ξ‖ ≤ M₁ := by
    intro u hu ξ hξ
    have hsum_geom := summable_mv_geom (d := d) hq'0 hq'1
    calc ‖∑' α : Fin d → ℕ, c α u * ∏ j : Fin d, (ξ j - a j) ^ α j‖
        ≤ ∑' α : Fin d → ℕ, ‖c α u * ∏ j : Fin d, (ξ j - a j) ^ α j‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun α => hterm_le α (u, ξ) ⟨hu, hξ⟩) (hsum_geom.1.mul_left M₀))
      _ ≤ ∑' α : Fin d → ℕ, M₀ * ∏ j : Fin d, q' ^ α j :=
          Summable.tsum_le_tsum (fun α => hterm_le α (u, ξ) ⟨hu, hξ⟩)
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
              (fun α => hterm_le α (u, ξ) ⟨hu, hξ⟩) (hsum_geom.1.mul_left M₀))
            (hsum_geom.1.mul_left M₀)
      _ = M₁ := by rw [tsum_mul_left, hsum_geom.2]
  have hF_tilde_real : ∀ x : RVec k, l2NormR (x - u₀) < ρ₁ →
      ∀ ξ ∈ openPolydisc a R', F_tilde (rToC x) ξ = F (rToC x) ξ := by
    intro x hx
    have hxρ : l2NormR (x - u₀) < ρ := lt_of_lt_of_le hx hρ₁_le
    have hxU₁ : rToC x ∈ U₁ := by
      change l2NormC (rToC x - rToC u₀) < ρ₁
      have hsub : rToC x - rToC u₀ = rToC (x - u₀) := by funext i; simp [rToC]
      rw [hsub]
      have hl2 : l2NormC (rToC (x - u₀)) = l2NormR (x - u₀) := by
        unfold l2NormC l2NormR rToC; congr 1
        refine Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hl2]; exact hx
    have hft_holo : DifferentiableOn ℂ (F_tilde (rToC x)) (openPolydisc a R') := by
      intro ξ hξ
      have hfat : DifferentiableAt ℂ (Function.uncurry F_tilde) (rToC x, ξ) :=
        hF_tilde_diff.differentiableAt ((hU₁_open.prod (isOpen_openPolydisc a R')).mem_nhds (Set.mem_prod.mpr ⟨hxU₁, hξ⟩))
      have hpair : DifferentiableAt ℂ (fun ζ : CVec d => (rToC x, ζ)) ξ :=
        (differentiableAt_const (rToC x)).prodMk differentiableAt_id
      have hcomp : DifferentiableAt ℂ (fun ζ : CVec d => F_tilde (rToC x) ζ) ξ := hfat.comp ξ hpair
      exact hcomp.differentiableWithinAt
    have hf_holo : DifferentiableOn ℂ (F (rToC x)) (openPolydisc a R') :=
      (hF_real_holo x hxρ).mono (fun ξ hξ j => lt_trans (hξ j) hR'lt)
    let r_small : ℝ := min s R'
    have hr_small_pos : 0 < r_small := lt_min hs0 hR'0
    apply eqOn_openPolydisc_of_eqOn_sub hr_small_pos (min_le_right _ _) hft_holo hf_holo
    intro ξ hξ
    have hξs : ξ ∈ openPolydisc a s := fun j => lt_of_lt_of_le (hξ j) (min_le_left _ _)
    exact (polydiscCoeff_hasSum hs0 hsR hM₀ (hF_real_holo x hxρ) (hF_real_bdd x hxρ) ξ hξs).tsum_eq
  exact ⟨ρ₁, M₁, F_tilde, hρ₁_pos, hρ₁_le, hM₁_nn, hF_tilde_diff, hF_tilde_bdd, hF_tilde_real⟩

/-- **Lemma 4.1 (`cr:cross`, Elementary cross lemma).** -/
theorem lemma_4_1_cross_lemma {k d : ℕ}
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
        ∀ ξ ∈ openPolydisc ξ₀ r', F_ext (rToC x) ξ = F (rToC x) ξ := by
  have ha₀_mem : a₀ ∈ D := hD0_sub (fun j => by simpa using hr₀)
  have hpc : IsPathConnected D := hD_open.isConnected_iff_isPathConnected.mp hD_conn
  obtain ⟨γ, hγ_mem⟩ := hpc.joinedIn a₀ ha₀_mem ξ₀ hξ₀
  -- Compact image of γ in open D has positive distance to Dᶜ
  have hcomp : IsCompact (γ '' Set.univ) := isCompact_univ.image γ.continuous
  have hsubD : γ '' Set.univ ⊆ D := by
    rintro _ ⟨t, _, rfl⟩; exact hγ_mem t
  have hdist_pos : ∃ ϱ : ℝ, 0 < ϱ ∧ ∀ t : unitInterval, openPolydisc (γ t) (4 * ϱ) ⊆ D := by
    -- Cover compact γ '' univ by open balls Metric.ball (γ t) (r_t / 2) where Metric.ball (γ t) r_t ⊆ D
    have hcov : ∀ t : unitInterval, ∃ r_t : ℝ, 0 < r_t ∧ Metric.ball (γ t) r_t ⊆ D := fun t =>
      Metric.isOpen_iff.mp hD_open (γ t) (hγ_mem t)
    choose r_fun hr_pos hr_sub using hcov
    obtain ⟨s_fin, hs_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun t : unitInterval => γ ⁻¹' Metric.ball (γ t) (r_fun t / 2))
      (fun t => Metric.isOpen_ball.preimage γ.continuous)
      (fun t _ => Set.mem_iUnion.mpr ⟨t, by simpa [Metric.mem_ball] using half_pos (hr_pos t)⟩)
    have hs_ne : s_fin.Nonempty := by
      rcases Finset.eq_empty_or_nonempty s_fin with rfl | hne
      · exfalso
        have := hs_cov (Set.mem_univ (0 : unitInterval))
        simp at this
      · exact hne
    let δ_min : ℝ := s_fin.inf' hs_ne (fun t => r_fun t / 2)
    have hδ_pos : 0 < δ_min := (Finset.lt_inf'_iff hs_ne).mpr fun t _ => half_pos (hr_pos t)
    refine ⟨δ_min / 5, by positivity, fun t ξ hξ => ?_⟩
    have ht_cov := hs_cov (Set.mem_univ t)
    simp only [Set.mem_iUnion, Set.mem_preimage] at ht_cov
    rcases ht_cov with ⟨t₀, ht₀_mem, ht_ball⟩
    apply hr_sub t₀
    rw [Metric.mem_ball] at ht_ball ⊢
    have hξ_dist : dist ξ (γ t) < 4 * (δ_min / 5) := by
      rw [dist_pi_lt_iff (by positivity)]
      intro j; simpa [dist_eq_norm] using hξ j
    have hδ_le : δ_min ≤ r_fun t₀ / 2 := Finset.inf'_le (fun s => r_fun s / 2) ht₀_mem
    calc dist ξ (γ t₀) ≤ dist ξ (γ t) + dist (γ t) (γ t₀) := dist_triangle _ _ _
      _ < 4 * (δ_min / 5) + r_fun t₀ / 2 := add_lt_add hξ_dist ht_ball
      _ ≤ r_fun t₀ := by linarith
  rcases hdist_pos with ⟨ϱ, hϱ0, hϱ_sub⟩
  have huc' : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuous_iff.mp huc' ϱ hϱ0
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    subst hm0; simp at hm; linarith [div_pos one_pos hη0]
  let pt : ℕ → unitInterval := fun j =>
    ⟨min 1 ((j : ℝ) / (m : ℝ)),
      ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg m)), min_le_left _ _⟩⟩
  have hpt0 : γ (pt 0) = a₀ := by
    have : pt 0 = 0 := by apply Subtype.ext; simp [pt]
    rw [this]; exact γ.source
  have hptm : γ (pt m) = ξ₀ := by
    have : pt m = 1 := by
      apply Subtype.ext
      have hmne : (m : ℝ) ≠ 0 := (Nat.cast_ne_zero (R := ℝ)).mpr hm_pos.ne'
      simp [pt, div_self hmne]
    rw [this]; exact γ.target
  have hstep_dist : ∀ j : ℕ, j < m → ∀ i : Fin d, ‖γ (pt (j + 1)) i - γ (pt j) i‖ < ϱ := by
    intro j hj i
    have hd_lt : dist (pt (j + 1)) (pt j) < η := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have h1 : (j : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hj.le)
      have h2 : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hj)
      dsimp [pt]
      rw [min_eq_right h1, min_eq_right h2]
      have hdiff : ((j + 1 : ℕ) : ℝ) / (m : ℝ) - (j : ℝ) / (m : ℝ) = 1 / (m : ℝ) := by
        push_cast; field_simp [hmR.ne']; ring
      rw [hdiff, abs_of_pos (by positivity)]
      exact (div_lt_iff₀ hmR).mpr ((div_lt_iff₀ hη0).mp hm |>.trans_eq (mul_comm _ _))
    have hdist_γ := hη hd_lt
    have hi_le : ‖γ (pt (j + 1)) i - γ (pt j) i‖ ≤ dist (γ (pt (j + 1))) (γ (pt j)) := by
      rw [← dist_eq_norm]; exact dist_le_pi_dist _ _ i
    exact lt_of_le_of_lt hi_le hdist_γ
  -- Step 0: extend from P(a₀, min r₀ ϱ) to P(a₀, 3*ϱ)
  let r_init : ℝ := min r₀ ϱ
  have hr_init_pos : 0 < r_init := lt_min hr₀ hϱ0
  have hr_init_lt : r_init < 4 * ϱ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hP0_sub : openPolydisc a₀ (4 * ϱ) ⊆ D := by rw [← hpt0]; exact hϱ_sub (pt 0)
  obtain ⟨ρ₀, M₀, F₀, hρ₀_pos, hρ₀_le, hM₀_nn, hF₀_diff, hF₀_bdd, hF₀_real⟩ :=
    cross_one_step hρ_u hr_init_pos hr_init_lt hM a₀ F
      (hF_joint.mono (Set.prod_mono_right (fun ξ hξ j => lt_of_lt_of_le (hξ j) (min_le_left _ _))))
      (fun u hu ξ hξ => hF_bdd_joint u hu ξ (fun j => lt_of_lt_of_le (hξ j) (min_le_left _ _)))
      (fun x hx => (hF_real_holo x hx).mono hP0_sub)
      (fun x hx ξ hξ => hF_real_bdd x hx ξ (hP0_sub hξ))
      (R' := 3 * ϱ) (by positivity) (by linarith)
  -- Induct along j = 0, ..., m: extend to U_j ×ˢ openPolydisc (γ (pt j)) (3 * ϱ)
  have hchain : ∀ j : ℕ, j ≤ m →
      ∃ (ρ_j M_j : ℝ) (F_j : CVec k → CVec d → ℂ),
        0 < ρ_j ∧ ρ_j ≤ ρ_u ∧ 0 ≤ M_j ∧
        DifferentiableOn ℂ (Function.uncurry F_j)
          ({u : CVec k | l2NormC (u - rToC u₀) < ρ_j} ×ˢ openPolydisc (γ (pt j)) (3 * ϱ)) ∧
        (∀ u : CVec k, l2NormC (u - rToC u₀) < ρ_j →
          ∀ ξ ∈ openPolydisc (γ (pt j)) (3 * ϱ), ‖F_j u ξ‖ ≤ M_j) ∧
        (∀ x : RVec k, l2NormR (x - u₀) < ρ_j →
          ∀ ξ ∈ openPolydisc (γ (pt j)) (3 * ϱ), F_j (rToC x) ξ = F (rToC x) ξ) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hpt0]
      exact ⟨ρ₀, M₀, F₀, hρ₀_pos, hρ₀_le, hM₀_nn, hF₀_diff, hF₀_bdd, hF₀_real⟩
    | succ j ih =>
      intro hj_le
      obtain ⟨ρ_j, M_j, F_j, hρj_pos, hρj_le, hMj_nn, hFj_diff, hFj_bdd, hFj_real⟩ :=
        ih (Nat.le_of_succ_le hj_le)
      have hsub_poly : openPolydisc (γ (pt (j + 1))) ϱ ⊆ openPolydisc (γ (pt j)) (3 * ϱ) := by
        intro ξ hξ i
        have h1 : ‖ξ i - γ (pt (j + 1)) i‖ < ϱ := hξ i
        have h2 : ‖γ (pt (j + 1)) i - γ (pt j) i‖ < ϱ := hstep_dist j (Nat.lt_of_succ_le hj_le) i
        have hsplit : ξ i - γ (pt j) i = (ξ i - γ (pt (j + 1)) i) + (γ (pt (j + 1)) i - γ (pt j) i) := by ring
        rw [hsplit]
        calc ‖(ξ i - γ (pt (j + 1)) i) + (γ (pt (j + 1)) i - γ (pt j) i)‖
            ≤ ‖ξ i - γ (pt (j + 1)) i‖ + ‖γ (pt (j + 1)) i - γ (pt j) i‖ := norm_add_le _ _
          _ < ϱ + ϱ := add_lt_add h1 h2
          _ < 3 * ϱ := by linarith
      classical
      let G_j : CVec k → CVec d → ℂ := fun u ξ =>
        if ξ ∈ openPolydisc (γ (pt (j + 1))) ϱ then F_j u ξ
        else F (rToC (reVec u)) ξ
      have hG_joint : DifferentiableOn ℂ (Function.uncurry G_j)
          ({u : CVec k | l2NormC (u - rToC u₀) < ρ_j} ×ˢ openPolydisc (γ (pt (j + 1))) ϱ) := by
        refine (hFj_diff.mono (Set.prod_mono_right hsub_poly)).congr ?_
        rintro ⟨u, ξ⟩ ⟨_, hξ⟩
        simp [Function.uncurry, G_j, hξ]
      have hG_bdd_joint : ∀ u : CVec k, l2NormC (u - rToC u₀) < ρ_j →
          ∀ ξ ∈ openPolydisc (γ (pt (j + 1))) ϱ, ‖G_j u ξ‖ ≤ max M M_j := by
        intro u hu ξ hξ
        simp only [G_j, hξ, ↓reduceIte]
        exact (hFj_bdd u hu ξ (hsub_poly hξ)).trans (le_max_right _ _)
      have hG_real_eq : ∀ x : RVec k, l2NormR (x - u₀) < ρ_j →
          ∀ ξ ∈ openPolydisc (γ (pt (j + 1))) (4 * ϱ), G_j (rToC x) ξ = F (rToC x) ξ := by
        intro x hx ξ _
        dsimp [G_j]
        split_ifs with hξ
        · exact hFj_real x hx ξ (hsub_poly hξ)
        · have : reVec (rToC x) = x := by funext i; simp [reVec, rToC]
          rw [this]
      have hP_next_sub : openPolydisc (γ (pt (j + 1))) (4 * ϱ) ⊆ D := hϱ_sub (pt (j + 1))
      have hG_real_holo : ∀ x : RVec k, l2NormR (x - u₀) < ρ_j →
          DifferentiableOn ℂ (G_j (rToC x)) (openPolydisc (γ (pt (j + 1))) (4 * ϱ)) := by
        intro x hx
        exact ((hF_real_holo x (lt_of_lt_of_le hx hρj_le)).mono hP_next_sub).congr (hG_real_eq x hx)
      have hG_real_bdd : ∀ x : RVec k, l2NormR (x - u₀) < ρ_j →
          ∀ ξ ∈ openPolydisc (γ (pt (j + 1))) (4 * ϱ), ‖G_j (rToC x) ξ‖ ≤ max M M_j := by
        intro x hx ξ hξ
        rw [hG_real_eq x hx ξ hξ]
        exact (hF_real_bdd x (lt_of_lt_of_le hx hρj_le) ξ (hP_next_sub hξ)).trans (le_max_left _ _)
      obtain ⟨ρ_next, M_next, F_next, hρn_pos, hρn_le, hMn_nn, hFn_diff, hFn_bdd, hFn_real⟩ :=
        cross_one_step hρj_pos hϱ0 (by linarith : ϱ < 4 * ϱ) (le_trans hM (le_max_left _ _))
          (γ (pt (j + 1))) G_j hG_joint hG_bdd_joint hG_real_holo hG_real_bdd
          (R' := 3 * ϱ) (by positivity) (by linarith)
      refine ⟨ρ_next, M_next, F_next, hρn_pos, le_trans hρn_le hρj_le, hMn_nn, hFn_diff, hFn_bdd, ?_⟩
      intro x hx ξ hξ
      rw [hFn_real x hx ξ hξ]
      exact hG_real_eq x (lt_of_lt_of_le hx hρn_le) ξ (fun i => lt_trans (hξ i) (by linarith))
  obtain ⟨ρ', _, F_ext, hρ'_pos, hρ'_le, _, hFext_diff, _, hFext_real⟩ := hchain m le_rfl
  rw [hptm] at hFext_diff hFext_real
  have hP_end : openPolydisc ξ₀ (3 * ϱ) ⊆ D := by
    intro ξ hξ
    rw [← hptm] at hξ
    exact hϱ_sub (pt m) (fun i => lt_trans (hξ i) (by linarith))
  exact ⟨ρ', 3 * ϱ, F_ext, hρ'_pos, hρ'_le, by positivity, hP_end, hFext_diff, hFext_real⟩

end IsingAnalyticMass
