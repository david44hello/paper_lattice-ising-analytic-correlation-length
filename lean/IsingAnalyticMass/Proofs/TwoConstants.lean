-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core
public import Mathlib.Analysis.Complex.Hadamard

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section

/-!
# Lemma 2.1 (`lee:two`): Two-Constants Estimate on Complex Balls

If `g` is analytic on the Euclidean ball `{u ∈ ℂ^k : |u - u₀| < ρ}` (`u₀ ∈ ℝ^k`, `ρ > 0`),
bounded by `M` there and by `M * q` (`0 < q ≤ 1`) at the real points of the ball, then for
every `ε ∈ (0, 1)` there exists `δ > 0` (depending only on `ε`) such that
`‖g u‖ ≤ M * q ^ (1 - ε)` whenever `|Re u - u₀| < ρ / 2` and `|Im u| ≤ δ * ρ`.

We prove this cleanly via the conformal map `z ↦ (1/2) * (exp(i z) - 1) / (exp(i z) + 1)`
from the vertical strip `0 ≤ Re z ≤ π/2` into the disc `‖ζ‖ ≤ 1/2 < 1` and Mathlib's
Hadamard three-lines theorem (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'`).
-/

namespace IsingAnalyticMass

open Complex Set

private lemma l2NormR_nonneg {k : ℕ} (x : RVec k) : 0 ≤ l2NormR x :=
  Real.sqrt_nonneg _

private lemma l2NormR_eq_zero_iff {k : ℕ} (x : RVec k) : l2NormR x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsum : ∑ i : Fin k, (x i) ^ 2 = 0 := by
      have hsq : l2NormR x ^ 2 = 0 := by rw [h]; ring
      rw [l2NormR, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))] at hsq
      exact hsq
    funext i
    have hi : (x i) ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j : Fin k => (x j) ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      linarith [sq_nonneg (x i)]
    exact sq_eq_zero_iff.mp hi
  · intro h
    subst h
    simp [l2NormR]

private lemma l2NormC_add_le {k : ℕ} (z w : CVec k) :
    l2NormC (z + w) ≤ l2NormC z + l2NormC w := by
  unfold l2NormC
  have h1 : 0 ≤ ∑ i : Fin k, ‖z i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin k, ‖w i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h12 : 0 ≤ ∑ i : Fin k, ‖(z + w) i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  have hcs : (∑ i : Fin k, ‖z i‖ * ‖w i‖) ^ 2 ≤
      (∑ i : Fin k, ‖z i‖ ^ 2) * (∑ i : Fin k, ‖w i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖z i‖) (fun i => ‖w i‖)
  have hcs_sqrt : ∑ i : Fin k, ‖z i‖ * ‖w i‖ ≤
      Real.sqrt (∑ i : Fin k, ‖z i‖ ^ 2) * Real.sqrt (∑ i : Fin k, ‖w i‖ ^ 2) := by
    rw [← Real.sqrt_mul h1]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ i : Fin k, ‖(z + w) i‖ ^ 2 ≤
      (∑ i : Fin k, ‖z i‖ ^ 2) + 2 * (∑ i : Fin k, ‖z i‖ * ‖w i‖) + (∑ i : Fin k, ‖w i‖ ^ 2) := by
    calc ∑ i : Fin k, ‖(z + w) i‖ ^ 2
        ≤ ∑ i : Fin k, (‖z i‖ + ‖w i‖) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have htri : ‖(z + w) i‖ ≤ ‖z i‖ + ‖w i‖ := norm_add_le (z i) (w i)
          nlinarith [norm_nonneg ((z + w) i), norm_nonneg (z i), norm_nonneg (w i)]
      _ = (∑ i : Fin k, ‖z i‖ ^ 2) + 2 * (∑ i : Fin k, ‖z i‖ * ‖w i‖) +
          (∑ i : Fin k, ‖w i‖ ^ 2) := by
          have h1' : ∑ i : Fin k, (‖z i‖ + ‖w i‖) ^ 2 =
              ∑ i : Fin k, (‖z i‖ ^ 2 + 2 * (‖z i‖ * ‖w i‖) + ‖w i‖ ^ 2) := by
            apply Finset.sum_congr rfl; intro i _; ring
          rw [h1', Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc ∑ i : Fin k, ‖(z + w) i‖ ^ 2
      ≤ (∑ i : Fin k, ‖z i‖ ^ 2) + 2 * (Real.sqrt (∑ i : Fin k, ‖z i‖ ^ 2) *
          Real.sqrt (∑ i : Fin k, ‖w i‖ ^ 2)) + (∑ i : Fin k, ‖w i‖ ^ 2) := by linarith
    _ = (Real.sqrt (∑ i : Fin k, ‖z i‖ ^ 2) + Real.sqrt (∑ i : Fin k, ‖w i‖ ^ 2)) ^ 2 := by
          rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]; ring

private lemma l2NormC_rToC {k : ℕ} (x : RVec k) : l2NormC (rToC x) = l2NormR x := by
  unfold l2NormC l2NormR rToC
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma l2NormC_smul_rToC {k : ℕ} (c : ℂ) (x : RVec k) :
    l2NormC (fun i => c * (x i : ℂ)) = ‖c‖ * l2NormR x := by
  unfold l2NormC l2NormR
  have hsum : ∑ i : Fin k, ‖c * (x i : ℂ)‖ ^ 2 = ‖c‖ ^ 2 * ∑ i : Fin k, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

private lemma conformal_denom_ne_zero {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ Real.pi / 2) :
    Complex.exp (Complex.I * z) + 1 ≠ 0 := by
  intro h
  have hre : (Complex.exp (Complex.I * z) + 1).re = 0 := by rw [h]; rfl
  have hexp_re : (Complex.exp (Complex.I * z)).re = Real.exp (-z.im) * Real.cos z.re := by
    rw [Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im]
  have hcos : 0 ≤ Real.cos z.re :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hz1⟩
  have hpos : 0 ≤ Real.exp (-z.im) * Real.cos z.re :=
    mul_nonneg (Real.exp_pos _).le hcos
  simp only [Complex.add_re, Complex.one_re, hexp_re] at hre
  linarith

private lemma conformal_norm_le_half {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ Real.pi / 2) :
    ‖(1 / 2 : ℂ) * ((Complex.exp (Complex.I * z) - 1) / (Complex.exp (Complex.I * z) + 1))‖
      ≤ 1 / 2 := by
  set w : ℂ := Complex.exp (Complex.I * z)
  have hw_re : 0 ≤ w.re := by
    have hexp_re : w.re = Real.exp (-z.im) * Real.cos z.re := by
      simp [w, Complex.exp_re, Complex.mul_re, Complex.mul_im]
    rw [hexp_re]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hz1⟩)
  have hden : w + 1 ≠ 0 := conformal_denom_ne_zero hz0 hz1
  have hle : ‖w - 1‖ ≤ ‖w + 1‖ := by
    have hsq : ‖w - 1‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      nlinarith
    nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, norm_div]
  have hdiv : ‖w - 1‖ / ‖w + 1‖ ≤ 1 := (div_le_one (norm_pos_iff.mpr hden)).mpr hle
  linarith

private lemma conformal_eval_real {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (1 / 2 : ℂ) * ((Complex.exp (Complex.I * ((θ * Real.pi / 2 : ℝ) : ℂ)) - 1) /
      (Complex.exp (Complex.I * ((θ * Real.pi / 2 : ℝ) : ℂ)) + 1)) =
    (((1 / 2 : ℝ) * Real.tan (θ * Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
  set α : ℝ := θ * Real.pi / 4
  have hα_lt : α < Real.pi / 2 := by
    dsimp [α]; nlinarith [Real.pi_pos]
  have hα_gt : -(Real.pi / 2) < α := by
    dsimp [α]; nlinarith [Real.pi_pos]
  have hcos_ne : Real.cos α ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hα_gt, hα_lt⟩).ne'
  have hcosC_ne : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_ne
  have h2α : ((θ * Real.pi / 2 : ℝ) : ℂ) = 2 * (α : ℂ) := by
    dsimp [α]; push_cast; ring
  have hden : Complex.exp (Complex.I * ((θ * Real.pi / 2 : ℝ) : ℂ)) + 1 ≠ 0 :=
    conformal_denom_ne_zero (by simp; nlinarith [Real.pi_pos]) (by simp; nlinarith [Real.pi_pos])
  have htan : (Real.tan α : ℂ) = (Real.sin α : ℂ) / (Real.cos α : ℂ) := by
    rw [Real.tan_eq_sin_div_cos]; push_cast; rfl
  rw [Complex.ofReal_mul, htan]
  have hexp_eq : Complex.exp (Complex.I * ((θ * Real.pi / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * (α : ℂ)) := by
    rw [← Complex.exp_add, h2α]; congr 1; ring
  have hexp_pos : Complex.exp (Complex.I * (α : ℂ)) =
      (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-(Complex.I * (α : ℂ))) =
      (Real.cos α : ℂ) - (Real.sin α : ℂ) * Complex.I := by
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  have hmul : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (-(Complex.I * (α : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hnum_id : Complex.exp (Complex.I * ((θ * Real.pi / 2 : ℝ) : ℂ)) - 1 =
      Complex.exp (Complex.I * (α : ℂ)) * (2 * (Real.sin α : ℂ) * Complex.I) := by
    rw [hexp_eq]
    calc Complex.exp (Complex.I * ↑α) * Complex.exp (Complex.I * ↑α) - 1
        = Complex.exp (Complex.I * ↑α) *
            (Complex.exp (Complex.I * ↑α) - Complex.exp (-(Complex.I * ↑α))) := by
          rw [mul_sub, hmul]
      _ = Complex.exp (Complex.I * ↑α) * (2 * (Real.sin α : ℂ) * Complex.I) := by
          rw [hexp_pos, hexp_neg]; ring
  have hden_id : Complex.exp (Complex.I * ((θ * Real.pi / 2 : ℝ) : ℂ)) + 1 =
      Complex.exp (Complex.I * (α : ℂ)) * (2 * (Real.cos α : ℂ)) := by
    rw [hexp_eq]
    calc Complex.exp (Complex.I * ↑α) * Complex.exp (Complex.I * ↑α) + 1
        = Complex.exp (Complex.I * ↑α) *
            (Complex.exp (Complex.I * ↑α) + Complex.exp (-(Complex.I * ↑α))) := by
          rw [mul_add, hmul]
      _ = Complex.exp (Complex.I * ↑α) * (2 * (Real.cos α : ℂ)) := by
          rw [hexp_pos, hexp_neg]; ring
  rw [hnum_id, hden_id]
  have hexp_ne : Complex.exp (Complex.I * (α : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp_ne, hcosC_ne]
  push_cast
  ring

/-- **Lemma 2.1 (`lee:two`, Two constants).** -/
theorem lemma_2_1_two_constants {k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (u₀ : RVec k) {ρ M q : ℝ}, 0 < ρ → 0 ≤ M → 0 < q → q ≤ 1 →
        ∀ (g : CVec k → ℂ),
          DifferentiableOn ℂ g {u : CVec k | l2NormC (u - rToC u₀) < ρ} →
          (∀ u : CVec k, l2NormC (u - rToC u₀) < ρ → ‖g u‖ ≤ M) →
          (∀ x : RVec k, l2NormR (x - u₀) < ρ → ‖g (rToC x)‖ ≤ M * q) →
          ∀ u : CVec k, l2NormR (reVec u - u₀) < ρ / 2 → l2NormR (imVec u) ≤ δ * ρ →
            ‖g u‖ ≤ M * q ^ (1 - ε) := by
  have harg0 : 0 < ε * Real.pi / 4 := by nlinarith [Real.pi_pos]
  have harg1 : ε * Real.pi / 4 < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have htan_pos : 0 < Real.tan (ε * Real.pi / 4) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two harg0 harg1
  refine ⟨(1 / 4 : ℝ) * Real.tan (ε * Real.pi / 4), by positivity, ?_⟩
  intro u₀ ρ M q hρ hM hq0 hq1 g hg_diff hg_bdd hg_real u hre him
  set a : RVec k := reVec u
  set b : RVec k := imVec u
  by_cases hb : b = 0
  · -- Real point u = rToC a
    have hu_eq : u = rToC a := by
      funext i
      have hbi : (u i).im = 0 := congrFun hb i
      exact Complex.ext rfl (by simp [rToC, hbi])
    rw [hu_eq]
    have ha_lt : l2NormR (a - u₀) < ρ := by linarith
    have h1 : ‖g (rToC a)‖ ≤ M * q := hg_real a ha_lt
    have hq_le : q ≤ q ^ (1 - ε) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith : 1 - ε ≤ 1)
    exact h1.trans (mul_le_mul_of_nonneg_left hq_le hM)
  · -- Non-real point: slice along a + (ρ/2) * ζ * (b / |b|) and apply Hadamard three-lines
    have hbnorm_pos : 0 < l2NormR b :=
      lt_of_le_of_ne (l2NormR_nonneg b) (fun h => hb ((l2NormR_eq_zero_iff b).mp h.symm))
    let bhat : RVec k := fun i => b i / l2NormR b
    have hbhat_norm : l2NormR bhat = 1 := by
      unfold l2NormR bhat
      have hsum : ∑ i : Fin k, (b i / l2NormR b) ^ 2 = (∑ i : Fin k, (b i) ^ 2) / (l2NormR b) ^ 2 := by
        rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum, l2NormR, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (b i))]
      have hne : ∑ i : Fin k, (b i) ^ 2 ≠ 0 := by
        intro hz
        have : l2NormR b = 0 := by unfold l2NormR; rw [hz, Real.sqrt_zero]
        linarith
      rw [div_self hne, Real.sqrt_one]
    let φ : ℂ → CVec k := fun ζ i => (a i : ℂ) + ((ρ / 2 : ℝ) : ℂ) * ζ * (bhat i : ℂ)
    have hφ_ball : ∀ ζ : ℂ, ‖ζ‖ < 1 → l2NormC (φ ζ - rToC u₀) < ρ := by
      intro ζ hζ
      have hsplit : φ ζ - rToC u₀ = rToC (a - u₀) + fun i => (((ρ / 2 : ℝ) : ℂ) * ζ) * (bhat i : ℂ) := by
        funext i; simp [φ, rToC]; ring
      rw [hsplit]
      have htri := l2NormC_add_le (rToC (a - u₀)) (fun i => (((ρ / 2 : ℝ) : ℂ) * ζ) * (bhat i : ℂ))
      rw [l2NormC_rToC, l2NormC_smul_rToC, hbhat_norm, mul_one, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ρ / 2)] at htri
      nlinarith
    have hφ_diff : Differentiable ℂ φ := by
      rw [differentiable_pi]
      intro i
      change Differentiable ℂ (fun ζ : ℂ => (a i : ℂ) + ((ρ / 2 : ℝ) : ℂ) * ζ * (bhat i : ℂ))
      fun_prop
    let G : ℂ → ℂ := g ∘ φ
    have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) := by
      intro ζ hζ
      have hζ' : ‖ζ‖ < 1 := by simpa [Metric.mem_ball] using hζ
      have hmem : φ ζ ∈ {v : CVec k | l2NormC (v - rToC u₀) < ρ} := hφ_ball ζ hζ'
      have hopen : IsOpen {v : CVec k | l2NormC (v - rToC u₀) < ρ} := by
        have hcont : Continuous (fun v : CVec k => l2NormC (v - rToC u₀)) := by
          unfold l2NormC
          fun_prop
        exact isOpen_lt hcont continuous_const
      exact ((hg_diff.differentiableAt (hopen.mem_nhds hmem)).comp ζ (hφ_diff ζ)).differentiableWithinAt
    let ψ : ℂ → ℂ := fun z =>
      (1 / 2 : ℂ) * ((Complex.exp (Complex.I * z) - 1) / (Complex.exp (Complex.I * z) + 1))
    let f : ℂ → ℂ := G ∘ ψ
    have hψ_diff : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2),
        DifferentiableAt ℂ ψ z := by
      intro z hz
      have hden : Complex.exp (Complex.I * z) + 1 ≠ 0 := conformal_denom_ne_zero hz.1 hz.2
      have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.I * w) - 1) z := by fun_prop
      have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Complex.I * w) + 1) z := by fun_prop
      exact (h1.div h2 hden).const_mul (1 / 2 : ℂ)
    have hf_diffAt : ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2),
        DifferentiableAt ℂ f z := by
      intro z hz
      have hψ_lt : ‖ψ z‖ < 1 := lt_of_le_of_lt (conformal_norm_le_half hz.1 hz.2) (by norm_num)
      have hmem : ψ z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hψ_lt
      exact (hG_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).comp z (hψ_diff z hz)
    have hf_diffCont : DiffContOnCl ℂ f (Complex.HadamardThreeLines.verticalStrip 0 (Real.pi / 2)) := by
      constructor
      · intro z hz
        exact (hf_diffAt z ⟨hz.1.le, hz.2.le⟩).differentiableWithinAt
      · intro z hz
        have hcl : closure (Complex.HadamardThreeLines.verticalStrip 0 (Real.pi / 2)) ⊆
            Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2) := by
          have hclosed : IsClosed (Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2)) :=
            isClosed_Icc.preimage Complex.continuous_re
          exact closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩) hclosed
        exact (hf_diffAt z (hcl hz)).continuousAt.continuousWithinAt
    have hf_bdd : BddAbove ((norm ∘ f) ''
        Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2)) := by
      refine ⟨M, ?_⟩
      rintro y ⟨z, hz, rfl⟩
      have hψ_lt : ‖ψ z‖ < 1 := lt_of_le_of_lt (conformal_norm_le_half hz.1 hz.2) (by norm_num)
      exact hg_bdd (φ (ψ z)) (hφ_ball (ψ z) hψ_lt)
    have hleft : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖f z‖ ≤ M * q := by
      intro z hz
      have hzre : z.re = 0 := hz
      have hψ_lt : ‖ψ z‖ < 1 :=
        lt_of_le_of_lt (conformal_norm_le_half (by linarith) (by linarith [Real.pi_pos])) (by norm_num)
      have hψ_im : (ψ z).im = 0 := by
        have hw : Complex.exp (Complex.I * z) = ((Real.exp (-z.im) : ℝ) : ℂ) := by
          have hIz : Complex.I * z = ((-z.im : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [hzre]
          rw [hIz, Complex.ofReal_exp]
        dsimp [ψ]
        rw [hw]
        have : (1 / 2 : ℂ) * ((((Real.exp (-z.im) : ℝ) : ℂ) - 1) / (((Real.exp (-z.im) : ℝ) : ℂ) + 1)) =
            (((1 / 2 : ℝ) * ((Real.exp (-z.im) - 1) / (Real.exp (-z.im) + 1)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_im]
      let x : RVec k := fun i => a i + (ρ / 2) * (ψ z).re * bhat i
      have hφ_eq : φ (ψ z) = rToC x := by
        funext i
        have hψ_eq : ψ z = ((ψ z).re : ℂ) := Complex.ext rfl (by simp [hψ_im])
        dsimp [φ, rToC, x]
        conv_lhs => rw [hψ_eq]
        push_cast
        ring
      have hx_lt : l2NormR (x - u₀) < ρ := by
        rw [← l2NormC_rToC]
        have hsub : rToC (x - u₀) = φ (ψ z) - rToC u₀ := by
          funext i; rw [hφ_eq]; simp [rToC]
        rw [hsub]
        exact hφ_ball (ψ z) hψ_lt
      change ‖g (φ (ψ z))‖ ≤ M * q
      rw [hφ_eq]
      exact hg_real x hx_lt
    have hright : ∀ z ∈ Complex.re ⁻¹' ({Real.pi / 2} : Set ℝ), ‖f z‖ ≤ M := by
      intro z hz
      have hzre : z.re = Real.pi / 2 := hz
      have hψ_lt : ‖ψ z‖ < 1 :=
        lt_of_le_of_lt (conformal_norm_le_half (by linarith [Real.pi_pos]) (by linarith)) (by norm_num)
      exact hg_bdd (φ (ψ z)) (hφ_ball (ψ z) hψ_lt)
    -- Evaluate at z₀ = θ * π / 2
    let s : ℝ := 2 * l2NormR b / ρ
    have hs_pos : 0 < s := by positivity
    have hs_le : 2 * s ≤ Real.tan (ε * Real.pi / 4) := by
      dsimp [s]
      have h1 : 4 * l2NormR b / ρ ≤ Real.tan (ε * Real.pi / 4) := by
        rw [div_le_iff₀ hρ]
        linarith
      have h2 : 2 * (2 * l2NormR b / ρ) = 4 * l2NormR b / ρ := by ring
      linarith
    let θ : ℝ := (4 / Real.pi) * Real.arctan (2 * s)
    have hθ0 : 0 ≤ θ := by
      dsimp [θ]
      exact mul_nonneg (by positivity) (Real.arctan_nonneg.mpr (by positivity))
    have hθ_le : θ ≤ ε := by
      dsimp [θ]
      have hatan : Real.arctan (2 * s) ≤ ε * Real.pi / 4 := by
        calc Real.arctan (2 * s)
            ≤ Real.arctan (Real.tan (ε * Real.pi / 4)) := Real.arctan_mono hs_le
          _ = ε * Real.pi / 4 := Real.arctan_tan (by linarith [Real.pi_pos]) harg1
      have hpi : 0 < Real.pi := Real.pi_pos
      have : (4 / Real.pi) * Real.arctan (2 * s) ≤ (4 / Real.pi) * (ε * Real.pi / 4) :=
        mul_le_mul_of_nonneg_left hatan (by positivity)
      have hsimp : (4 / Real.pi) * (ε * Real.pi / 4) = ε := by field_simp
      linarith
    have hθ1 : θ < 1 := lt_of_le_of_lt hθ_le hε1
    let z₀ : ℂ := ((θ * Real.pi / 2 : ℝ) : ℂ)
    have hz₀_mem : z₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.pi / 2) := by
      change z₀.re ∈ Icc 0 (Real.pi / 2)
      simp only [z₀, Complex.ofReal_re, mem_Icc]
      exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      (f := f) (z := z₀) (a := M * q) (b := M) (l := 0) (u := Real.pi / 2)
      (by linarith [Real.pi_pos]) hz₀_mem hf_diffCont hf_bdd hleft hright
    have hz₀_ratio : (z₀.re - 0) / (Real.pi / 2 - 0) = θ := by
      simp only [z₀, Complex.ofReal_re, sub_zero]
      field_simp [Real.pi_ne_zero]
    rw [hz₀_ratio] at hhad
    have htan_θ : (1 / 2 : ℝ) * Real.tan (θ * Real.pi / 4) = s := by
      have harg : θ * Real.pi / 4 = Real.arctan (2 * s) := by
        dsimp [θ]; field_simp [Real.pi_ne_zero]
      rw [harg, Real.tan_arctan]; ring
    have hψz₀ : ψ z₀ = (s : ℂ) * Complex.I := by
      dsimp [ψ, z₀]
      rw [conformal_eval_real hθ0 hθ1, htan_θ]
    have hφsI : φ ((s : ℂ) * Complex.I) = u := by
      funext i
      dsimp [φ, bhat, s]
      apply Complex.ext
      · simp [a, reVec]
      · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
          Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero]
        have hbn : l2NormR b ≠ 0 := hbnorm_pos.ne'
        have hρn : ρ ≠ 0 := hρ.ne'
        change ρ / 2 * (2 * l2NormR b / ρ) * (b i / l2NormR b) = (u i).im
        field_simp [hbn, hρn]
        rfl
    have hf_eq_gu : f z₀ = g u := by
      change g (φ (ψ z₀)) = g u
      rw [hψz₀, hφsI]
    rw [hf_eq_gu] at hhad
    have hpow_eq : (M * q) ^ (1 - θ) * M ^ θ = M * q ^ (1 - θ) := by
      rw [Real.mul_rpow hM hq0.le]
      calc M ^ (1 - θ) * q ^ (1 - θ) * M ^ θ
          = (M ^ (1 - θ) * M ^ θ) * q ^ (1 - θ) := by ring
        _ = M * q ^ (1 - θ) := by
          by_cases hM0 : M = 0
          · subst hM0
            rw [Real.zero_rpow (by linarith : 1 - θ ≠ 0), zero_mul, zero_mul]
          · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
            rw [← Real.rpow_add hMpos, sub_add_cancel, Real.rpow_one]
    have hq_mono : q ^ (1 - θ) ≤ q ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
    calc ‖g u‖
        ≤ (M * q) ^ (1 - θ) * M ^ θ := hhad
      _ = M * q ^ (1 - θ) := hpow_eq
      _ ≤ M * q ^ (1 - ε) := mul_le_mul_of_nonneg_left hq_mono hM

end IsingAnalyticMass
