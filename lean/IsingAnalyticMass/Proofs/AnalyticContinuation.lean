-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core
public import IsingAnalyticMass.Proofs.FixedConeRenewal

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Connected.Basic

@[expose] public section

/-!
# Proposition 3.5 (`oz:main`): Uniform Real-Parameter Analytic Continuation of `1 / Ĝ_u`
-/

namespace IsingAnalyticMass

open Complex Set Filter Topology ProbabilityTheory
open scoped BigOperators

/-! ### Section 1: Spin-Flip Symmetry `(β, h) ↦ (β, -h)` -/

private def flipParam (u : ℝ × ℝ) : ℝ × ℝ := (u.1, -u.2)

private lemma flipParam_involutive : Function.Involutive flipParam := fun u => by
  ext <;> simp [flipParam]

private lemma continuous_flipParam : Continuous flipParam :=
  continuous_fst.prodMk continuous_snd.neg

private lemma isingHamiltonian_neg_field_flipConfig {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (h : ℝ) (ω : V → Bool) :
    isingHamiltonian J (fun _ => -h) (flipConfig ω) =
      isingHamiltonian J (fun _ => h) ω := by
  simp only [isingHamiltonian_def, flipConfig_apply, isingSpin_not]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · refine Finset.sum_congr rfl fun i _ => by ring

private lemma isingBoltzmannWeight_neg_field_flipConfig {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (h : ℝ) (ω : V → Bool) :
    isingBoltzmannWeight 1 J (fun _ => -h) (flipConfig ω) =
      isingBoltzmannWeight 1 J (fun _ => h) ω := by
  simp only [isingBoltzmannWeight_def, isingHamiltonian_neg_field_flipConfig]

private lemma isingPartition_neg_field {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (h : ℝ) :
    isingPartition 1 J (fun _ => -h) = isingPartition 1 J (fun _ => h) := by
  let e : (V → Bool) ≃ (V → Bool) :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  rw [isingPartition_eq_tsum, isingPartition_eq_tsum, ← e.tsum_eq]
  exact tsum_congr fun ω => isingBoltzmannWeight_neg_field_flipConfig J h ω

private lemma isingSpinCov_singleton_neg_field {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (h : ℝ) (a b : V) :
    isingSpinCov 1 J (fun _ => -h) {a} {b} = isingSpinCov 1 J (fun _ => h) {a} {b} := by
  let e : (V → Bool) ≃ (V → Bool) :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  have hexp_one : ∀ c : V,
      isingExpect 1 J (fun _ => -h) (isingSpinProd {c}) =
        -isingExpect 1 J (fun _ => h) (isingSpinProd {c}) := fun c => by
    rw [isingExpect_eq_tsum, isingExpect_eq_tsum, isingPartition_neg_field, ← neg_div]
    congr 1
    rw [← e.tsum_eq, ← tsum_neg]
    refine tsum_congr fun ω => ?_
    change isingBoltzmannWeight 1 J (fun _ => -h) (flipConfig ω) *
        isingSpinProd {c} (flipConfig ω) = _
    rw [isingBoltzmannWeight_neg_field_flipConfig, isingSpinProd_singleton,
      isingSpinProd_singleton, flipConfig_apply, isingSpin_not]
    ring
  have hexp_two :
      isingExpect 1 J (fun _ => -h) (fun ω => isingSpinProd {a} ω * isingSpinProd {b} ω) =
        isingExpect 1 J (fun _ => h) (fun ω => isingSpinProd {a} ω * isingSpinProd {b} ω) := by
    rw [isingExpect_eq_tsum, isingExpect_eq_tsum, isingPartition_neg_field]
    congr 1
    rw [← e.tsum_eq]
    refine tsum_congr fun ω => ?_
    change isingBoltzmannWeight 1 J (fun _ => -h) (flipConfig ω) *
        (isingSpinProd {a} (flipConfig ω) * isingSpinProd {b} (flipConfig ω)) = _
    rw [isingBoltzmannWeight_neg_field_flipConfig]
    simp only [isingSpinProd_singleton, flipConfig_apply, isingSpin_not]
    ring
  rw [isingSpinCov_def, isingSpinCov_def, hexp_two, hexp_one a, hexp_one b]
  ring

private lemma G_box_flipParam {d : ℕ} (n : ℕ) (u : ℝ × ℝ) (x : ZLat d) :
    G_box d n (flipParam u) x = G_box d n u x := by
  unfold G_box flipParam
  split_ifs with hx
  · exact isingSpinCov_singleton_neg_field _ _ _ _
  · rfl

private lemma G_inf_flipParam {d : ℕ} (u : ℝ × ℝ) (x : ZLat d) :
    G_inf d (flipParam u) x = G_inf d u x := by
  unfold G_inf
  simp_rw [G_box_flipParam]

private lemma tau_flipParam {d : ℕ} (u : ℝ × ℝ) (x : RVec d) :
    tau d (flipParam u) x = tau d u x := by
  unfold tau
  simp_rw [G_inf_flipParam]

private lemma polarBody_flipParam {d : ℕ} (u : ℝ × ℝ) :
    polarBody d (flipParam u) = polarBody d u := by
  ext ξ
  change (∀ x : RVec d, dotR ξ x ≤ tau d (flipParam u) x) ↔
    (∀ x : RVec d, dotR ξ x ≤ tau d u x)
  simp_rw [tau_flipParam]

private lemma G_hat_flipParam {d : ℕ} (u : ℝ × ℝ) (ξ : CVec d) :
    G_hat d (flipParam u) ξ = G_hat d u ξ := by
  unfold G_hat
  simp_rw [G_inf_flipParam]

private lemma G_hat_abs_conv_flipParam {d : ℕ} (u : ℝ × ℝ) (ξ : CVec d) :
    G_hat_abs_conv d (flipParam u) ξ ↔ G_hat_abs_conv d u ξ := by
  unfold G_hat_abs_conv
  simp_rw [G_inf_flipParam]

/-! ### Section 2: Euclidean Norms, Lattice Summability, and `polarBody` Geometry -/

private lemma l2NormR_nonneg' {d : ℕ} (x : RVec d) : 0 ≤ l2NormR x :=
  Real.sqrt_nonneg _

private lemma l2NormC_nonneg' {d : ℕ} (z : CVec d) : 0 ≤ l2NormC z :=
  Real.sqrt_nonneg _

private lemma sq_l2NormR {d : ℕ} (x : RVec d) :
    (l2NormR x) ^ 2 = ∑ i : Fin d, (x i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))

private lemma sq_l2NormC {d : ℕ} (z : CVec d) :
    (l2NormC z) ^ 2 = ∑ i : Fin d, ‖z i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖z i‖)

private lemma l2NormR_zero' {d : ℕ} : l2NormR (0 : RVec d) = 0 := by
  simp [l2NormR]

private lemma l2NormC_zero' {d : ℕ} : l2NormC (0 : CVec d) = 0 := by
  simp [l2NormC]

private lemma l2NormR_eq_zero_iff' {d : ℕ} (x : RVec d) : l2NormR x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsum : ∑ i : Fin d, (x i) ^ 2 = 0 := by
      have := sq_l2NormR x; rw [h] at this; linarith
    funext i
    have hi : (x i) ^ 2 ≤ 0 :=
      hsum ▸ Finset.single_le_sum (f := fun j : Fin d => (x j) ^ 2)
        (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg (x i)))
  · rintro rfl; exact l2NormR_zero'

private lemma l2NormR_neg {d : ℕ} (x : RVec d) : l2NormR (-x) = l2NormR x := by
  unfold l2NormR; simp

private lemma l2NormC_neg {d : ℕ} (z : CVec d) : l2NormC (-z) = l2NormC z := by
  unfold l2NormC; simp

private lemma l2NormR_smul {d : ℕ} (c : ℝ) (x : RVec d) :
    l2NormR (c • x) = |c| * l2NormR x := by
  unfold l2NormR
  have h : ∑ i : Fin d, (c * x i) ^ 2 = c ^ 2 * ∑ i : Fin d, (x i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  change Real.sqrt (∑ i : Fin d, (c * x i) ^ 2) = |c| * Real.sqrt (∑ i : Fin d, (x i) ^ 2)
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma l2NormC_real_smul {d : ℕ} (c : ℝ) (z : CVec d) :
    l2NormC (c • z) = |c| * l2NormC z := by
  unfold l2NormC
  have h : ∑ i : Fin d, ‖c • z i‖ ^ 2 = c ^ 2 * ∑ i : Fin d, ‖z i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  change Real.sqrt (∑ i : Fin d, ‖c • z i‖ ^ 2) = |c| * Real.sqrt (∑ i : Fin d, ‖z i‖ ^ 2)
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma l2NormC_rToC' {d : ℕ} (x : RVec d) : l2NormC (rToC x) = l2NormR x := by
  unfold l2NormC l2NormR rToC
  congr 1
  refine Finset.sum_congr rfl fun i _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma l2NormC_zToC {d : ℕ} (y : ZLat d) : l2NormC (zToC y) = l2NormR (zToR y) := by
  have : zToC y = rToC (zToR y) := by funext i; simp [zToC, rToC, zToR]
  rw [this, l2NormC_rToC']

private lemma rToC_add {d : ℕ} (x y : RVec d) : rToC (x + y) = rToC x + rToC y := by
  funext i; simp [rToC]

private lemma rToC_sub {d : ℕ} (x y : RVec d) : rToC (x - y) = rToC x - rToC y := by
  funext i; simp [rToC]

private lemma rToC_smul {d : ℕ} (c : ℝ) (x : RVec d) : rToC (c • x) = c • rToC x := by
  funext i; simp [rToC, Complex.real_smul]

private lemma reVec_rToC {d : ℕ} (x : RVec d) : reVec (rToC x) = x := by
  funext i; simp [reVec, rToC]

private lemma reVec_sub {d : ℕ} (ξ ζ : CVec d) : reVec (ξ - ζ) = reVec ξ - reVec ζ := by
  funext i; simp [reVec]

private lemma l2NormR_reVec_le {d : ℕ} (ξ : CVec d) : l2NormR (reVec ξ) ≤ l2NormC ξ := by
  unfold l2NormR l2NormC reVec
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Complex.abs_re_le_norm (ξ i)
  rw [← sq_abs]
  nlinarith [abs_nonneg (ξ i).re, norm_nonneg (ξ i)]

private lemma abs_dotR_le {d : ℕ} (x y : RVec d) :
    |dotR x y| ≤ l2NormR x * l2NormR y := by
  have hcs : (∑ i : Fin d, |x i| * |y i|) ^ 2 ≤
      (∑ i : Fin d, |x i| ^ 2) * (∑ i : Fin d, |y i| ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |x i|) (fun i => |y i|)
  simp_rw [sq_abs] at hcs
  have h1 : |dotR x y| ≤ ∑ i : Fin d, |x i| * |y i| := by
    unfold dotR
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun i _ => abs_mul (x i) (y i))
  have h2 : ∑ i : Fin d, |x i| * |y i| ≤ l2NormR x * l2NormR y := by
    unfold l2NormR
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (x i))]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans h2

private lemma norm_dotC_le {d : ℕ} (ξ ζ : CVec d) :
    ‖dotC ξ ζ‖ ≤ l2NormC ξ * l2NormC ζ := by
  have hcs : (∑ i : Fin d, ‖ξ i‖ * ‖ζ i‖) ^ 2 ≤
      (∑ i : Fin d, ‖ξ i‖ ^ 2) * (∑ i : Fin d, ‖ζ i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖ξ i‖) (fun i => ‖ζ i‖)
  have h1 : ‖dotC ξ ζ‖ ≤ ∑ i : Fin d, ‖ξ i‖ * ‖ζ i‖ := by
    unfold dotC
    exact (norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun i _ => norm_mul (ξ i) (ζ i))
  have h2 : ∑ i : Fin d, ‖ξ i‖ * ‖ζ i‖ ≤ l2NormC ξ * l2NormC ζ := by
    unfold l2NormC
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg ‖ξ i‖)]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans h2

private lemma l2NormR_add_le {d : ℕ} (x y : RVec d) :
    l2NormR (x + y) ≤ l2NormR x + l2NormR y := by
  rw [← Real.sqrt_sq (add_nonneg (l2NormR_nonneg' x) (l2NormR_nonneg' y))]
  have hcs := abs_dotR_le x y
  have hdot : dotR x y ≤ l2NormR x * l2NormR y := (le_abs_self _).trans hcs
  have hexp : ∑ i : Fin d, (x i + y i) ^ 2 =
      (∑ i : Fin d, (x i) ^ 2) + 2 * dotR x y + (∑ i : Fin d, (y i) ^ 2) := by
    unfold dotR
    calc ∑ i : Fin d, (x i + y i) ^ 2
        = ∑ i : Fin d, ((x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : (l2NormR x + l2NormR y) ^ 2 =
      (∑ i : Fin d, (x i) ^ 2) + 2 * (l2NormR x * l2NormR y) + (∑ i : Fin d, (y i) ^ 2) := by
    rw [add_sq, sq_l2NormR x, sq_l2NormR y]; ring
  unfold l2NormR at hdot hsq ⊢
  apply Real.sqrt_le_sqrt
  change ∑ i : Fin d, (x i + y i) ^ 2 ≤ _
  linarith

private lemma l2NormC_add_le' {d : ℕ} (z w : CVec d) :
    l2NormC (z + w) ≤ l2NormC z + l2NormC w := by
  have hv_le : l2NormC (z + w) ≤ l2NormR (fun i => ‖z i‖ + ‖w i‖) := by
    unfold l2NormC l2NormR
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply]
    have h := norm_add_le (z i) (w i)
    nlinarith [norm_nonneg (z i + w i), norm_nonneg (z i), norm_nonneg (w i)]
  have heq : ∀ u : CVec d, l2NormC u = l2NormR (fun i => ‖u i‖) := fun _ => rfl
  rw [heq z, heq w]
  exact hv_le.trans (l2NormR_add_le (fun i => ‖z i‖) (fun i => ‖w i‖))

private lemma coord_le_l2NormR {d : ℕ} (x : RVec d) (i : Fin d) :
    |x i| ≤ l2NormR x := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun j : Fin d => (x j) ^ 2)
    (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

private lemma coord_le_l2NormC {d : ℕ} (z : CVec d) (i : Fin d) :
    ‖z i‖ ≤ l2NormC z := by
  rw [← Real.sqrt_sq (norm_nonneg (z i))]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun j : Fin d => ‖z j‖ ^ 2)
    (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i)

private lemma pi_norm_le_l2NormR {d : ℕ} (x : RVec d) : ‖x‖ ≤ l2NormR x :=
  (pi_norm_le_iff_of_nonneg (l2NormR_nonneg' x)).mpr fun i => by
    simpa [Real.norm_eq_abs] using coord_le_l2NormR x i

private lemma l2NormR_le_sqrt_mul_norm {d : ℕ} (x : RVec d) :
    l2NormR x ≤ Real.sqrt (d : ℝ) * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  unfold l2NormR
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin d, (x i) ^ 2
      ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        rw [← sq_abs]
        nlinarith [abs_nonneg (x i), norm_nonneg x]
    _ = (d : ℝ) * ‖x‖ ^ 2 := by simp

private lemma pi_norm_le_l2NormC {d : ℕ} (z : CVec d) : ‖z‖ ≤ l2NormC z :=
  (pi_norm_le_iff_of_nonneg (l2NormC_nonneg' z)).mpr (coord_le_l2NormC z)

private lemma l2NormC_le_sqrt_mul_norm {d : ℕ} (z : CVec d) :
    l2NormC z ≤ Real.sqrt (d : ℝ) * ‖z‖ := by
  rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  unfold l2NormC
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin d, ‖z i‖ ^ 2
      ≤ ∑ _i : Fin d, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have hi : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
        nlinarith [norm_nonneg (z i), norm_nonneg z]
    _ = (d : ℝ) * ‖z‖ ^ 2 := by simp

private lemma continuous_l2NormR {d : ℕ} : Continuous (l2NormR (d := d)) := by
  unfold l2NormR; fun_prop

private lemma continuous_l2NormC {d : ℕ} : Continuous (l2NormC (k := d)) := by
  unfold l2NormC; fun_prop

private lemma isOpen_l2BallR {d : ℕ} (c : RVec d) (r : ℝ) :
    IsOpen {x : RVec d | l2NormR (x - c) < r} :=
  isOpen_lt (continuous_l2NormR.comp (continuous_id.sub continuous_const)) continuous_const

private lemma isOpen_l2BallC' {d : ℕ} (c : CVec d) (r : ℝ) :
    IsOpen {z : CVec d | l2NormC (z - c) < r} :=
  isOpen_lt (continuous_l2NormC.comp (continuous_id.sub continuous_const)) continuous_const

private lemma convex_l2BallC {d : ℕ} (c : CVec d) (r : ℝ) :
    Convex ℝ {z : CVec d | l2NormC (z - c) < r} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  change l2NormC ((a • z₁ + b • z₂) - c) < r
  have hsplit : (a • z₁ + b • z₂) - c = a • (z₁ - c) + b • (z₂ - c) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    calc (a : ℂ) * z₁ i + (b : ℂ) * z₂ i - c i
        = (a : ℂ) * z₁ i + (b : ℂ) * z₂ i - ((a : ℂ) + (b : ℂ)) * c i := by rw [habC, one_mul]
      _ = (a : ℂ) * (z₁ i - c i) + (b : ℂ) * (z₂ i - c i) := by ring
  rw [hsplit]
  have htri := l2NormC_add_le' (a • (z₁ - c)) (b • (z₂ - c))
  rw [l2NormC_real_smul, l2NormC_real_smul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hz₂
  · have h1 : a * l2NormC (z₁ - c) < a * r := mul_lt_mul_of_pos_left hz₁ ha'
    have h2 : b * l2NormC (z₂ - c) ≤ b * r := mul_le_mul_of_nonneg_left hz₂.le hb
    have hab_r : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
    linarith

private lemma isOpen_paramDist_lt (u₀ : ℝ × ℝ) (r : ℝ) :
    IsOpen {u : ℝ × ℝ | paramDist u u₀ < r} := by
  have hcont : Continuous (fun u : ℝ × ℝ => paramDist u u₀) := by
    unfold paramDist; fun_prop
  exact isOpen_lt hcont continuous_const

private lemma abs_fst_sub_le_paramDist (u v : ℝ × ℝ) :
    |u.1 - v.1| ≤ paramDist u v := by
  unfold paramDist
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u.2 - v.2)])

private lemma abs_snd_sub_le_paramDist (u v : ℝ × ℝ) :
    |u.2 - v.2| ≤ paramDist u v := by
  unfold paramDist
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u.1 - v.1)])

private lemma dotC_zToC_re {d : ℕ} (ξ : CVec d) (y : ZLat d) :
    (dotC ξ (zToC y)).re = dotR (reVec ξ) (zToR y) := by
  unfold dotC dotR reVec zToC zToR
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re]

private lemma norm_exp_dotC_zToC {d : ℕ} (ξ : CVec d) (y : ZLat d) :
    ‖Complex.exp (dotC ξ (zToC y))‖ = Real.exp (dotR (reVec ξ) (zToR y)) := by
  rw [Complex.norm_exp, dotC_zToC_re]

private lemma dotC_rToC_zToC {d : ℕ} (x : RVec d) (y : ZLat d) :
    dotC (rToC x) (zToC y) = (dotR x (zToR y) : ℂ) := by
  unfold dotC dotR rToC zToC zToR
  push_cast
  rfl

/-! #### Lattice exponential and moment summability -/

private lemma summable_exp_neg_abs_int {β : ℝ} (hβ : 0 < β) :
    Summable (fun k : ℤ => Real.exp (-β * |(k : ℝ)|)) := by
  have hq0 : 0 ≤ Real.exp (-β) := (Real.exp_pos _).le
  have hq1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnat : Summable (fun n : ℕ => Real.exp (-β * (n : ℝ))) := by
    refine (summable_geometric_of_lt_one hq0 hq1).congr fun n => ?_
    rw [← Real.exp_natCast_mul]; congr 1; ring
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hnat.congr fun n => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine hnat.congr fun n => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma summable_prod_exp_neg_abs :
    ∀ (m : ℕ) {β : ℝ}, 0 < β →
      Summable (fun y : Fin m → ℤ => ∏ i : Fin m, Real.exp (-β * |(y i : ℝ)|))
  | 0, _, _ => (hasSum_fintype _).summable
  | m + 1, β, hβ => by
    have h1 := summable_exp_neg_abs_int hβ
    have hm := summable_prod_exp_neg_abs m hβ
    let e : (Fin (m + 1) → ℤ) ≃ ℤ × (Fin m → ℤ) :=
      { toFun := fun y => (y 0, Fin.tail y)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun y => by funext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
        right_inv := fun ⟨k, z⟩ => Prod.ext (by simp) (by funext i; simp [Fin.tail]) }
    have hprod : Summable (fun p : ℤ × (Fin m → ℤ) =>
        Real.exp (-β * |(p.1 : ℝ)|) * ∏ i : Fin m, Real.exp (-β * |(p.2 i : ℝ)|)) :=
      h1.mul_of_nonneg hm (fun _ => (Real.exp_pos _).le)
        (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    refine (e.summable_iff.mpr hprod).congr fun y => ?_
    rw [Fin.prod_univ_succ]; rfl

private lemma summable_exp_neg_l2NormZ {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) :
    Summable (fun y : ZLat d => Real.exp (-α * l2NormR (zToR y))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let β : ℝ := α / (d : ℝ)
  have hβ : 0 < β := div_pos hα hd_pos
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun y => ?_)
    (summable_prod_exp_neg_abs d hβ)
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hl1 : ∑ i : Fin d, |(y i : ℝ)| ≤ (d : ℝ) * l2NormR (zToR y) := by
    calc ∑ i : Fin d, |(y i : ℝ)|
        ≤ ∑ _i : Fin d, l2NormR (zToR y) :=
          Finset.sum_le_sum fun i _ => coord_le_l2NormR (zToR y) i
      _ = (d : ℝ) * l2NormR (zToR y) := by simp
  have hsum_eq : ∑ i : Fin d, -β * |(y i : ℝ)| = -β * ∑ i : Fin d, |(y i : ℝ)| :=
    (Finset.mul_sum _ _ _).symm
  rw [hsum_eq]
  have hmul : β * ∑ i : Fin d, |(y i : ℝ)| ≤ β * ((d : ℝ) * l2NormR (zToR y)) :=
    mul_le_mul_of_nonneg_left hl1 hβ.le
  have hβd : β * ((d : ℝ) * l2NormR (zToR y)) = α * l2NormR (zToR y) := by
    dsimp [β]; field_simp [hd_pos.ne']
  linarith

private lemma pow_mul_exp_neg_le :
    ∀ (k : ℕ) {ε t : ℝ}, 0 < ε → 0 ≤ t →
      t ^ k ≤ ((2 * (k : ℝ) + 1) / ε) ^ k * Real.exp (ε * t)
  | 0, _, _, hε, ht => by simp [mul_nonneg hε.le ht]
  | k + 1, ε, t, hε, ht => by
    let δ : ℝ := ε / ((k : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have h2 : t ≤ (1 / δ) * Real.exp (δ * t) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
      linarith [Real.add_one_le_exp (δ * t)]
    have hpow := pow_le_pow_left₀ ht h2 (k + 1)
    rw [mul_pow, ← Real.exp_natCast_mul] at hpow
    have hexp_eq : ((k + 1 : ℕ) : ℝ) * (δ * t) = ε * t := by
      dsimp [δ]; push_cast; field_simp [(show (k : ℝ) + 1 ≠ 0 by positivity)]
    rw [hexp_eq] at hpow
    have hcoef : (1 / δ) ^ (k + 1) ≤ ((2 * ((k + 1 : ℕ) : ℝ) + 1) / ε) ^ (k + 1) := by
      apply pow_le_pow_left₀ (by positivity)
      dsimp [δ]
      rw [one_div_div]
      apply div_le_div_of_nonneg_right _ hε.le
      push_cast; linarith
    exact hpow.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)

private lemma summable_pow_mul_exp_neg_l2NormZ {d : ℕ} (hd : 2 ≤ d) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    Summable (fun y : ZLat d => (l2NormR (zToR y)) ^ k * Real.exp (-α * l2NormR (zToR y))) := by
  let Ck : ℝ := ((2 * (k : ℝ) + 1) / (α / 2)) ^ k
  refine Summable.of_nonneg_of_le
    (fun y => mul_nonneg (pow_nonneg (l2NormR_nonneg' _) k) (Real.exp_pos _).le)
    (fun y => ?_)
    ((summable_exp_neg_l2NormZ hd (half_pos hα)).mul_left Ck)
  have h1 := pow_mul_exp_neg_le k (half_pos hα) (l2NormR_nonneg' (zToR y))
  calc (l2NormR (zToR y)) ^ k * Real.exp (-α * l2NormR (zToR y))
      ≤ (Ck * Real.exp ((α / 2) * l2NormR (zToR y))) * Real.exp (-α * l2NormR (zToR y)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Ck * Real.exp (-(α / 2) * l2NormR (zToR y)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-! #### `unitSphere`, `tau` norm bounds, and `gaugeW` characterization of `polarBody` -/

private lemma nonempty_unitSphere {d : ℕ} (hd : 2 ≤ d) : (unitSphere d).Nonempty := by
  let i₀ : Fin d := ⟨0, by omega⟩
  refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
  unfold unitSphere
  change (∑ i : Fin d, (if i = i₀ then (1 : ℝ) else 0) ^ 2) = 1
  have h : ∀ i : Fin d, (if i = i₀ then (1 : ℝ) else 0) ^ 2 = if i = i₀ then 1 else 0 := fun i => by
    split_ifs <;> norm_num
  simp [h]

private lemma isCompact_unitSphere {d : ℕ} : IsCompact (unitSphere d) := by
  have hclosed : IsClosed (unitSphere d) := by
    unfold unitSphere
    exact isClosed_eq (by fun_prop) continuous_const
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed ?_
  intro s hs i _
  have h1 : |s i| ≤ 1 := by
    have := coord_le_l2NormR s i
    unfold l2NormR at this
    rw [hs, Real.sqrt_one] at this
    exact this
  exact abs_le.mp h1

private lemma l2NormR_eq_one_of_mem_unitSphere {d : ℕ} {s : RVec d} (hs : s ∈ unitSphere d) :
    l2NormR s = 1 := by
  unfold l2NormR
  rw [hs, Real.sqrt_one]

private lemma neg_mem_unitSphere {d : ℕ} {s : RVec d} (hs : s ∈ unitSphere d) :
    -s ∈ unitSphere d := by
  unfold unitSphere at hs ⊢
  simpa using hs

private lemma continuous_tau {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) :
    Continuous (tau d u) := by
  obtain ⟨r_lip, C_lip, hr_lip, hC_lip, hlip, _, _⟩ :=
    lemma_3_3_tau_locally_lipschitz hd ext hu
  have hself : paramDist u u < r_lip := by simp [paramDist, hr_lip]
  rw [Metric.continuous_iff]
  intro x ε hε
  have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  let K : ℝ := (C_lip + 1) * Real.sqrt (d : ℝ)
  have hK : 0 < K := mul_pos (by linarith) hd_pos
  refine ⟨ε / K, div_pos hε hK, fun y hy => ?_⟩
  rw [Real.dist_eq]
  have h1 := hlip u hu u hu hself hself y x
  have hp0 : paramDist u u = 0 := by simp [paramDist]
  rw [hp0, zero_mul, zero_add] at h1
  have hdist : ‖y - x‖ < ε / K := by simpa [dist_eq_norm] using hy
  calc |tau d u y - tau d u x|
      ≤ C_lip * l2NormR (y - x) := h1
    _ ≤ (C_lip + 1) * (Real.sqrt (d : ℝ) * ‖y - x‖) := by
        refine mul_le_mul (by linarith) (l2NormR_le_sqrt_mul_norm _) (l2NormR_nonneg' _) (by linarith)
    _ = K * ‖y - x‖ := by dsimp [K]; ring
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma exists_tau_lower_bound {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) :
    ∃ c_min : ℝ, 0 < c_min ∧ ∀ x : RVec d, c_min * l2NormR x ≤ tau d u x := by
  obtain ⟨hnn, hzero, hhom, _⟩ := ext.ott_thm12_tau_norm u hu
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_unitSphere.exists_isMinOn
    (nonempty_unitSphere hd) (continuous_tau hd ext hu).continuousOn
  have hs₀_ne : s₀ ≠ 0 := by
    intro h0
    have := l2NormR_eq_one_of_mem_unitSphere hs₀
    rw [h0, l2NormR_zero'] at this; norm_num at this
  have hc_pos : 0 < tau d u s₀ :=
    lt_of_le_of_ne (hnn s₀) (fun h => hs₀_ne ((hzero s₀).mp h.symm))
  refine ⟨tau d u s₀, hc_pos, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [l2NormR_zero', (hzero 0).mpr rfl]
  · have hnorm_pos : 0 < l2NormR x :=
      lt_of_le_of_ne (l2NormR_nonneg' x) (fun h => hx ((l2NormR_eq_zero_iff' x).mp h.symm))
    let s : RVec d := (l2NormR x)⁻¹ • x
    have hs : s ∈ unitSphere d := by
      change (∑ i : Fin d, (s i) ^ 2) = 1
      have h1 : l2NormR s = 1 := by
        rw [l2NormR_smul, abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne']
      have h2 := sq_l2NormR s
      rw [h1] at h2; linarith
    have hx_eq : x = (l2NormR x) • s := by
      dsimp [s]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    have htau_x : tau d u x = tau d u s * l2NormR x := by
      nth_rw 1 [hx_eq]
      rw [hhom (l2NormR x) s, abs_of_pos hnorm_pos, mul_comm]
    rw [htau_x]
    exact mul_le_mul_of_nonneg_right (hmin hs) hnorm_pos.le

private noncomputable def gaugeSet (d : ℕ) (u : ℝ × ℝ) (ξ : RVec d) : Set ℝ :=
  {r : ℝ | ∃ s ∈ unitSphere d, r = dotR ξ s / tau d u s}

private noncomputable def gaugeW (d : ℕ) (u : ℝ × ℝ) (ξ : RVec d) : ℝ :=
  sSup (gaugeSet d u ξ)

private lemma rescaledBoundaryPt_eq_gaugeW {d : ℕ} (u : ℝ × ℝ) (ξ₀ : RVec d) :
    rescaledBoundaryPt d u ξ₀ = (gaugeW d u ξ₀)⁻¹ • ξ₀ := rfl

private lemma tau_pos_on_unitSphere {d : ℕ} (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) {s : RVec d} (hs : s ∈ unitSphere d) :
    0 < tau d u s := by
  obtain ⟨hnn, hzero, _, _⟩ := ext.ott_thm12_tau_norm u hu
  have hs_ne : s ≠ 0 := by
    intro h0
    have := l2NormR_eq_one_of_mem_unitSphere hs
    rw [h0, l2NormR_zero'] at this; norm_num at this
  exact lt_of_le_of_ne (hnn s) (fun h => hs_ne ((hzero s).mp h.symm))

private lemma isCompact_gaugeSet {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) (ξ : RVec d) :
    IsCompact (gaugeSet d u ξ) := by
  have heq : gaugeSet d u ξ = (fun s : RVec d => dotR ξ s / tau d u s) '' unitSphere d := by
    ext r
    change (∃ s ∈ unitSphere d, r = dotR ξ s / tau d u s) ↔
      (∃ s ∈ unitSphere d, dotR ξ s / tau d u s = r)
    exact ⟨fun ⟨s, hs, hr⟩ => ⟨s, hs, hr.symm⟩, fun ⟨s, hs, hr⟩ => ⟨s, hs, hr.symm⟩⟩
  rw [heq]
  have hcont_dot : Continuous (fun s : RVec d => dotR ξ s) := by
    unfold dotR; fun_prop
  refine isCompact_unitSphere.image_of_continuousOn ?_
  exact hcont_dot.continuousOn.div (continuous_tau hd ext hu).continuousOn
    (fun s hs => (tau_pos_on_unitSphere ext hu hs).ne')

private lemma nonempty_gaugeSet {d : ℕ} (hd : 2 ≤ d) (u : ℝ × ℝ) (ξ : RVec d) :
    (gaugeSet d u ξ).Nonempty := by
  obtain ⟨s₀, hs₀⟩ := nonempty_unitSphere hd
  exact ⟨dotR ξ s₀ / tau d u s₀, s₀, hs₀, rfl⟩

private lemma le_gaugeW_of_mem_unitSphere {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) (ξ : RVec d) {s : RVec d} (hs : s ∈ unitSphere d) :
    dotR ξ s / tau d u s ≤ gaugeW d u ξ :=
  le_csSup (isCompact_gaugeSet hd ext hu ξ).bddAbove ⟨s, hs, rfl⟩

private lemma gaugeW_nonneg {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) (ξ : RVec d) :
    0 ≤ gaugeW d u ξ := by
  obtain ⟨s₀, hs₀⟩ := nonempty_unitSphere hd
  have h1 := le_gaugeW_of_mem_unitSphere hd ext hu ξ hs₀
  have h2 := le_gaugeW_of_mem_unitSphere hd ext hu ξ (neg_mem_unitSphere hs₀)
  have htau_neg : tau d u (-s₀) = tau d u s₀ := by
    have hhom := (ext.ott_thm12_tau_norm u hu).2.2.1 (-1) s₀
    have heq : (-1 : ℝ) • s₀ = -s₀ := by funext i; simp
    rw [heq, abs_neg, abs_one, one_mul] at hhom
    exact hhom
  have hdot_neg : dotR ξ (-s₀) = -dotR ξ s₀ := by
    unfold dotR; simp [← Finset.sum_neg_distrib]
  rw [hdot_neg, htau_neg, neg_div] at h2
  linarith

private lemma gaugeW_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) (ξ : RVec d) :
    gaugeW d u ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hnorm : 0 < l2NormR ξ :=
      lt_of_le_of_ne (l2NormR_nonneg' ξ) (fun h => hne ((l2NormR_eq_zero_iff' ξ).mp h.symm))
    let s : RVec d := (l2NormR ξ)⁻¹ • ξ
    have hs : s ∈ unitSphere d := by
      change (∑ i : Fin d, (s i) ^ 2) = 1
      have h1 : l2NormR s = 1 := by
        rw [l2NormR_smul, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
      have h2 := sq_l2NormR s; rw [h1] at h2; linarith
    have hdot : dotR ξ s = l2NormR ξ := by
      unfold dotR
      have : ∑ i : Fin d, ξ i * ((l2NormR ξ)⁻¹ * ξ i) =
          (l2NormR ξ)⁻¹ * ∑ i : Fin d, (ξ i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      change ∑ i : Fin d, ξ i * ((l2NormR ξ)⁻¹ * ξ i) = l2NormR ξ
      rw [this, ← sq_l2NormR, sq, ← mul_assoc, inv_mul_cancel₀ hnorm.ne', one_mul]
    have hle := le_gaugeW_of_mem_unitSphere hd ext hu ξ hs
    rw [hdot, h0] at hle
    have hpos : 0 < l2NormR ξ / tau d u s :=
      div_pos hnorm (tau_pos_on_unitSphere ext hu hs)
    linarith
  · rintro rfl
    refine le_antisymm ?_ (gaugeW_nonneg hd ext hu 0)
    refine csSup_le (nonempty_gaugeSet hd u 0) ?_
    rintro r ⟨s, _, rfl⟩
    simp [dotR]

private lemma gaugeW_smul_nonneg {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) {c : ℝ} (hc : 0 ≤ c) (ξ : RVec d) :
    gaugeW d u (c • ξ) = c * gaugeW d u ξ := by
  rcases eq_or_lt_of_le hc with rfl | _
  · simp [(gaugeW_eq_zero_iff hd ext hu 0).mpr rfl]
  have hdot_smul : ∀ s : RVec d, dotR (c • ξ) s / tau d u s = c * (dotR ξ s / tau d u s) := fun s => by
    unfold dotR
    have : ∑ i : Fin d, (c * ξ i) * s i = c * ∑ i : Fin d, ξ i * s i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    change (∑ i : Fin d, (c * ξ i) * s i) / tau d u s = _
    rw [this, mul_div_assoc]
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_gaugeSet hd u (c • ξ)) ?_
    rintro r ⟨s, hs, rfl⟩
    rw [hdot_smul]
    exact mul_le_mul_of_nonneg_left (le_gaugeW_of_mem_unitSphere hd ext hu ξ hs) hc
  · obtain ⟨s, hs, hs_eq⟩ := (isCompact_gaugeSet hd ext hu ξ).sSup_mem (nonempty_gaugeSet hd u ξ)
    change c * sSup (gaugeSet d u ξ) ≤ gaugeW d u (c • ξ)
    rw [hs_eq, ← hdot_smul]
    exact le_gaugeW_of_mem_unitSphere hd ext hu (c • ξ) hs

private lemma continuous_gaugeW {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) :
    Continuous (gaugeW d u) := by
  obtain ⟨c_min, hc_pos, htau_lb⟩ := exists_tau_lower_bound hd ext hu
  have hdiff_le : ∀ ξ₁ ξ₂ : RVec d,
      gaugeW d u ξ₁ - gaugeW d u ξ₂ ≤ l2NormR (ξ₁ - ξ₂) / c_min := fun ξ₁ ξ₂ => by
    rw [sub_le_iff_le_add']
    refine csSup_le (nonempty_gaugeSet hd u ξ₁) ?_
    rintro r ⟨s, hs, rfl⟩
    have hsplit : dotR ξ₁ s = dotR ξ₂ s + dotR (ξ₁ - ξ₂) s := by
      unfold dotR; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp; ring
    have htau_s : c_min ≤ tau d u s := by
      have := htau_lb s; rw [l2NormR_eq_one_of_mem_unitSphere hs, mul_one] at this; exact this
    have htau_pos : 0 < tau d u s := lt_of_lt_of_le hc_pos htau_s
    rw [hsplit, add_div]
    refine add_le_add (le_gaugeW_of_mem_unitSphere hd ext hu ξ₂ hs) ?_
    have h1 : dotR (ξ₁ - ξ₂) s ≤ l2NormR (ξ₁ - ξ₂) := by
      have := (le_abs_self _).trans (abs_dotR_le (ξ₁ - ξ₂) s)
      rw [l2NormR_eq_one_of_mem_unitSphere hs, mul_one] at this
      exact this
    exact (div_le_div_of_nonneg_right h1 htau_pos.le).trans
      (div_le_div_of_nonneg_left (l2NormR_nonneg' (ξ₁ - ξ₂)) hc_pos htau_s)
  rw [Metric.continuous_iff]
  intro ξ₁ ε hε
  have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  refine ⟨ε * c_min / (Real.sqrt (d : ℝ) + 1), by positivity, fun ξ₂ hdist => ?_⟩
  rw [Real.dist_eq]
  have habs : |gaugeW d u ξ₂ - gaugeW d u ξ₁| ≤ l2NormR (ξ₂ - ξ₁) / c_min := by
    rw [abs_sub_le_iff]
    refine ⟨hdiff_le ξ₂ ξ₁, ?_⟩
    have h := hdiff_le ξ₁ ξ₂
    have hneg : l2NormR (ξ₁ - ξ₂) = l2NormR (ξ₂ - ξ₁) := by
      rw [← l2NormR_neg, neg_sub]
    rwa [hneg] at h
  have hl2 : l2NormR (ξ₂ - ξ₁) / c_min < ε := by
    rw [div_lt_iff₀ hc_pos]
    have hnorm : ‖ξ₂ - ξ₁‖ < ε * c_min / (Real.sqrt (d : ℝ) + 1) := by
      simpa [dist_eq_norm] using hdist
    calc l2NormR (ξ₂ - ξ₁)
        ≤ Real.sqrt (d : ℝ) * ‖ξ₂ - ξ₁‖ := l2NormR_le_sqrt_mul_norm _
      _ < (Real.sqrt (d : ℝ) + 1) * (ε * c_min / (Real.sqrt (d : ℝ) + 1)) := by
          have h1 : Real.sqrt (d : ℝ) * ‖ξ₂ - ξ₁‖ ≤ (Real.sqrt (d : ℝ) + 1) * ‖ξ₂ - ξ₁‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          have h2 : (Real.sqrt (d : ℝ) + 1) * ‖ξ₂ - ξ₁‖ <
              (Real.sqrt (d : ℝ) + 1) * (ε * c_min / (Real.sqrt (d : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left hnorm (by positivity)
          exact lt_of_le_of_lt h1 h2
      _ = ε * c_min := mul_div_cancel₀ _ (by positivity)
  exact lt_of_le_of_lt habs hl2

private lemma mem_polarBody_iff_gaugeW_le_one {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) (ξ : RVec d) :
    ξ ∈ polarBody d u ↔ gaugeW d u ξ ≤ 1 := by
  obtain ⟨_, hzero, hhom, _⟩ := ext.ott_thm12_tau_norm u hu
  constructor
  · intro hξ
    refine csSup_le (nonempty_gaugeSet hd u ξ) ?_
    rintro r ⟨s, hs, rfl⟩
    exact (div_le_one (tau_pos_on_unitSphere ext hu hs)).mpr (hξ s)
  · intro hle x
    by_cases hx : x = 0
    · subst hx; simp [dotR, (hzero 0).mpr rfl]
    · have hnorm : 0 < l2NormR x :=
        lt_of_le_of_ne (l2NormR_nonneg' x) (fun h => hx ((l2NormR_eq_zero_iff' x).mp h.symm))
      let s : RVec d := (l2NormR x)⁻¹ • x
      have hs : s ∈ unitSphere d := by
        change (∑ i : Fin d, (s i) ^ 2) = 1
        have h1 : l2NormR s = 1 := by
          rw [l2NormR_smul, abs_of_pos (inv_pos.mpr hnorm), inv_mul_cancel₀ hnorm.ne']
        have h2 := sq_l2NormR s; rw [h1] at h2; linarith
      have h1 : dotR ξ s ≤ tau d u s :=
        (div_le_one (tau_pos_on_unitSphere ext hu hs)).mp
          ((le_gaugeW_of_mem_unitSphere hd ext hu ξ hs).trans hle)
      have hx_eq : x = (l2NormR x) • s := by
        dsimp [s]; rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
      have hdot_eq : dotR ξ x = l2NormR x * dotR ξ s := by
        nth_rw 1 [hx_eq]; unfold dotR
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp; ring
      have htau_eq : tau d u x = l2NormR x * tau d u s := by
        nth_rw 1 [hx_eq]; rw [hhom, abs_of_pos hnorm]
      rw [hdot_eq, htau_eq]
      exact mul_le_mul_of_nonneg_left h1 hnorm.le

private lemma isClosed_polarBody {d : ℕ} (u : ℝ × ℝ) :
    IsClosed (polarBody d u) := by
  have heq : polarBody d u = ⋂ x : RVec d, {ξ : RVec d | dotR ξ x ≤ tau d u x} := by
    ext ξ; simp [polarBody]
  rw [heq]
  refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
  unfold dotR; fun_prop

private lemma mem_interior_polarBody_iff_gaugeW_lt_one {d : ℕ} (hd : 2 ≤ d)
    (ext : ExternalIsingInputs d) {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) (ξ : RVec d) :
    ξ ∈ interior (polarBody d u) ↔ gaugeW d u ξ < 1 := by
  constructor
  · intro hξ
    by_cases h0 : ξ = 0
    · subst h0; rw [(gaugeW_eq_zero_iff hd ext hu 0).mpr rfl]; norm_num
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hξ)
      have hnorm : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
      let δ : ℝ := ε / (2 * ‖ξ‖)
      have hδ : 0 < δ := div_pos hε (by positivity)
      have hmem : (1 + δ) • ξ ∈ Metric.ball ξ ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        have heq : (1 + δ) • ξ - ξ = δ • ξ := by rw [add_smul, one_smul, add_sub_cancel_left]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        dsimp [δ]
        have : ε / (2 * ‖ξ‖) * ‖ξ‖ = ε / 2 := by field_simp [hnorm.ne']
        rw [this]; linarith
      have hw := (mem_polarBody_iff_gaugeW_le_one hd ext hu _).mp (hball hmem)
      rw [gaugeW_smul_nonneg hd ext hu (by linarith) ξ] at hw
      have hg_pos : 0 < gaugeW d u ξ :=
        lt_of_le_of_ne (gaugeW_nonneg hd ext hu ξ)
          (fun h => h0 ((gaugeW_eq_zero_iff hd ext hu ξ).mp h.symm))
      nlinarith
  · intro hlt
    have hopen : IsOpen {ζ : RVec d | gaugeW d u ζ < 1} :=
      isOpen_lt (continuous_gaugeW hd ext hu) continuous_const
    have hsub : {ζ : RVec d | gaugeW d u ζ < 1} ⊆ polarBody d u := fun ζ hζ =>
      (mem_polarBody_iff_gaugeW_le_one hd ext hu ζ).mpr (le_of_lt hζ)
    exact interior_maximal hsub hopen hlt

private lemma mem_frontier_polarBody_iff_gaugeW_eq_one {d : ℕ} (hd : 2 ≤ d)
    (ext : ExternalIsingInputs d) {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) (ξ : RVec d) :
    ξ ∈ frontier (polarBody d u) ↔ gaugeW d u ξ = 1 := by
  rw [frontier, (isClosed_polarBody u).closure_eq, Set.mem_sdiff,
    mem_polarBody_iff_gaugeW_le_one hd ext hu,
    mem_interior_polarBody_iff_gaugeW_lt_one hd ext hu, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

private lemma continuousAt_rescaledBoundaryPt {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ nonzeroFieldDomain)
    {ξ₀ : RVec d} (hξ₀ : ξ₀ ∈ frontier (polarBody d u₀)) :
    rescaledBoundaryPt d u₀ ξ₀ = ξ₀ ∧
    0 < l2NormR ξ₀ ∧
    ContinuousAt (fun u : ℝ × ℝ => rescaledBoundaryPt d u ξ₀) u₀ := by
  have hg₀ : gaugeW d u₀ ξ₀ = 1 :=
    (mem_frontier_polarBody_iff_gaugeW_eq_one hd ext hu₀ ξ₀).mp hξ₀
  have hres₀ : rescaledBoundaryPt d u₀ ξ₀ = ξ₀ := by
    rw [rescaledBoundaryPt_eq_gaugeW, hg₀, inv_one, one_smul]
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 => by
    rw [h0, (gaugeW_eq_zero_iff hd ext hu₀ 0).mpr rfl] at hg₀
    norm_num at hg₀
  have hnorm_pos : 0 < l2NormR ξ₀ :=
    lt_of_le_of_ne (l2NormR_nonneg' ξ₀) (fun h => hξ₀_ne ((l2NormR_eq_zero_iff' ξ₀).mp h.symm))
  refine ⟨hres₀, hnorm_pos, ?_⟩
  obtain ⟨c_min, hc_min, htau_lb⟩ := exists_tau_lower_bound hd ext hu₀
  obtain ⟨r_lip, C_lip, hr_lip, hC_lip, _, hsphere_lip, _⟩ :=
    lemma_3_3_tau_locally_lipschitz hd ext hu₀
  have hopen_dom : IsOpen nonzeroFieldDomain :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_ne.preimage continuous_snd)
  have hg_cont : ContinuousAt (fun u : ℝ × ℝ => gaugeW d u ξ₀) u₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hC1 : 0 < C_lip + 1 := by linarith
    let r₁ : ℝ := min r_lip ((c_min / 2) / (C_lip + 1))
    have hr₁ : 0 < r₁ := lt_min hr_lip (div_pos (half_pos hc_min) hC1)
    let K : ℝ := l2NormR ξ₀ * (C_lip + 1) / (c_min * (c_min / 2))
    have hK_pos : 0 < K :=
      div_pos (mul_pos hnorm_pos hC1) (mul_pos hc_min (half_pos hc_min))
    let r₂ : ℝ := min r₁ (ε / (K + 1))
    have hr₂ : 0 < r₂ := lt_min hr₁ (div_pos hε (by linarith))
    have hnhds : nonzeroFieldDomain ∩ {u | paramDist u u₀ < r₂} ∈ 𝓝 u₀ :=
      Filter.inter_mem (hopen_dom.mem_nhds hu₀)
        ((isOpen_paramDist_lt u₀ r₂).mem_nhds (by simp [paramDist, hr₂]))
    obtain ⟨δ_m, hδ_m, hsub_m⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨δ_m, hδ_m, fun u hu_dist => ?_⟩
    obtain ⟨hu_dom, hu_r2⟩ := hsub_m hu_dist
    have hu_rlip : paramDist u u₀ < r_lip :=
      lt_of_lt_of_le hu_r2 ((min_le_left _ _).trans (min_le_left _ _))
    have hu_cm : paramDist u u₀ < (c_min / 2) / (C_lip + 1) :=
      lt_of_lt_of_le hu_r2 ((min_le_left _ _).trans (min_le_right _ _))
    have hu_eps : paramDist u u₀ < ε / (K + 1) :=
      lt_of_lt_of_le hu_r2 (min_le_right _ _)
    have hratio_diff : ∀ s ∈ unitSphere d,
        |dotR ξ₀ s / tau d u s - dotR ξ₀ s / tau d u₀ s| ≤ K * paramDist u u₀ := fun s hs => by
      have htau0_lb : c_min ≤ tau d u₀ s := by
        have := htau_lb s; rw [l2NormR_eq_one_of_mem_unitSphere hs, mul_one] at this; exact this
      have htau_diff : |tau d u s - tau d u₀ s| ≤ C_lip * paramDist u u₀ :=
        hsphere_lip u hu_dom hu_rlip s hs
      have hC_lt : C_lip * paramDist u u₀ < c_min / 2 := by
        have : (C_lip + 1) * paramDist u u₀ < c_min / 2 := by
          have := (lt_div_iff₀ hC1).mp hu_cm; linarith
        nlinarith [show 0 ≤ paramDist u u₀ from Real.sqrt_nonneg _]
      have htau_u_lb : c_min / 2 ≤ tau d u s := by
        have := (abs_sub_le_iff.mp htau_diff).2; linarith
      have htu_pos : 0 < tau d u s := lt_of_lt_of_le (half_pos hc_min) htau_u_lb
      have ht0_pos : 0 < tau d u₀ s := lt_of_lt_of_le hc_min htau0_lb
      have hsub_eq : dotR ξ₀ s / tau d u s - dotR ξ₀ s / tau d u₀ s =
          dotR ξ₀ s * (tau d u₀ s - tau d u s) / (tau d u s * tau d u₀ s) := by
        field_simp [htu_pos.ne', ht0_pos.ne']
      rw [hsub_eq, abs_div, abs_mul, abs_of_pos (mul_pos htu_pos ht0_pos), abs_sub_comm]
      have hdot_le : |dotR ξ₀ s| ≤ l2NormR ξ₀ := by
        have := abs_dotR_le ξ₀ s
        rw [l2NormR_eq_one_of_mem_unitSphere hs, mul_one] at this; exact this
      have hnum_nn : 0 ≤ l2NormR ξ₀ * ((C_lip + 1) * paramDist u u₀) :=
        mul_nonneg hnorm_pos.le (mul_nonneg hC1.le (Real.sqrt_nonneg _))
      have hnum : |dotR ξ₀ s| * |tau d u s - tau d u₀ s| ≤
          l2NormR ξ₀ * ((C_lip + 1) * paramDist u u₀) := by
        refine mul_le_mul hdot_le ?_ (abs_nonneg _) hnorm_pos.le
        exact htau_diff.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      have hden_pos : 0 < c_min * (c_min / 2) := mul_pos hc_min (half_pos hc_min)
      have hden : c_min * (c_min / 2) ≤ tau d u s * tau d u₀ s := by
        have := mul_le_mul htau_u_lb htau0_lb hc_min.le htu_pos.le
        linarith
      calc |dotR ξ₀ s| * |tau d u s - tau d u₀ s| / (tau d u s * tau d u₀ s)
          ≤ (l2NormR ξ₀ * ((C_lip + 1) * paramDist u u₀)) / (tau d u s * tau d u₀ s) :=
            div_le_div_of_nonneg_right hnum (mul_pos htu_pos ht0_pos).le
        _ ≤ (l2NormR ξ₀ * ((C_lip + 1) * paramDist u u₀)) / (c_min * (c_min / 2)) :=
            div_le_div_of_nonneg_left hnum_nn hden_pos hden
        _ = K * paramDist u u₀ := by dsimp [K]; ring
    have hg_le1 : gaugeW d u ξ₀ ≤ gaugeW d u₀ ξ₀ + K * paramDist u u₀ := by
      refine csSup_le (nonempty_gaugeSet hd u ξ₀) ?_
      rintro r ⟨s, hs, rfl⟩
      have h := (abs_sub_le_iff.mp (hratio_diff s hs)).1
      linarith [le_gaugeW_of_mem_unitSphere hd ext hu₀ ξ₀ hs]
    have hg_le2 : gaugeW d u₀ ξ₀ ≤ gaugeW d u ξ₀ + K * paramDist u u₀ := by
      refine csSup_le (nonempty_gaugeSet hd u₀ ξ₀) ?_
      rintro r ⟨s, hs, rfl⟩
      have h := (abs_sub_le_iff.mp (hratio_diff s hs)).2
      linarith [le_gaugeW_of_mem_unitSphere hd ext hu_dom ξ₀ hs]
    rw [Real.dist_eq]
    have habs : |gaugeW d u ξ₀ - gaugeW d u₀ ξ₀| ≤ K * paramDist u u₀ :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hlt : K * paramDist u u₀ < ε := by
      have : (K + 1) * paramDist u u₀ < ε := by
        have := (lt_div_iff₀ (by linarith : 0 < K + 1)).mp hu_eps; linarith
      nlinarith [show 0 ≤ paramDist u u₀ from Real.sqrt_nonneg _]
    exact lt_of_le_of_lt habs hlt
  have hinv_cont : ContinuousAt (fun u : ℝ × ℝ => (gaugeW d u ξ₀)⁻¹) u₀ :=
    hg_cont.inv₀ (by rw [hg₀]; exact one_ne_zero)
  exact hinv_cont.smul continuousAt_const

/-! ### Section 3: Real and Complex Laplace Series (`laplaceC` and `laplaceR`) -/

private lemma norm_complex_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  let s : Set ℂ := Metric.closedBall 0 ‖z‖
  have hderiv_le : ∀ w ∈ s, ‖deriv Complex.exp w‖ ≤ Real.exp ‖z‖ := fun w hw => by
    have hw_norm : ‖w‖ ≤ ‖z‖ := by simpa [s, Metric.mem_closedBall] using hw
    rw [Complex.deriv_exp, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self w.re).trans ((Complex.abs_re_le_norm w).trans hw_norm))
  have h0_mem : (0 : ℂ) ∈ s := Metric.mem_closedBall_self (norm_nonneg z)
  have hz_mem : z ∈ s := by simp [s, Metric.mem_closedBall]
  have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
    (fun w _ => Complex.differentiable_exp w) hderiv_le h0_mem hz_mem
  simpa [Complex.exp_zero, mul_comm] using h

private lemma differentiableAt_div_field {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f g : E → 𝕜} {x : E}
    (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) (hg0 : g x ≠ 0) :
    DifferentiableAt 𝕜 (fun z => f z / g z) x := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (hg.inv hg0)

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun z => f z / g z)
      (((g x) ^ 2)⁻¹ • (g x • f' - f x • g')) x := by
  have hmul := hf.mul ((hasDerivAt_inv hg0).comp_hasFDerivAt x hg)
  simp_rw [div_eq_mul_inv]
  refine hmul.congr_fderiv ?_
  ext v
  simp
  have hg_inv : (g x)⁻¹ = ((g x) ^ 2)⁻¹ * g x := by
    have : ((g x) ^ 2)⁻¹ * g x * g x = 1 := by
      have h1 : ((g x) ^ 2)⁻¹ * g x * g x = ((g x) ^ 2)⁻¹ * (g x) ^ 2 := by ring
      rw [h1, inv_mul_cancel₀ (pow_ne_zero 2 hg0)]
    exact inv_eq_of_mul_eq_one_left this
  rw [hg_inv]
  ring

private lemma abs_real_exp_sub_one_le (t : ℝ) :
    |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  have h := norm_complex_exp_sub_one_le (t : ℂ)
  rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

private noncomputable def dotC_CLM {d : ℕ} (v : CVec d) : CVec d →L[ℂ] ℂ :=
  ∑ i : Fin d, v i • ContinuousLinearMap.proj i

private lemma dotC_CLM_apply {d : ℕ} (v ξ : CVec d) :
    dotC_CLM v ξ = dotC ξ v := by
  unfold dotC_CLM dotC
  simp [mul_comm]

private lemma norm_dotC_CLM_le {d : ℕ} (v : CVec d) :
    ‖dotC_CLM v‖ ≤ Real.sqrt (d : ℝ) * l2NormC v := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (l2NormC_nonneg' v)) fun ξ => ?_
  rw [dotC_CLM_apply]
  calc ‖dotC ξ v‖
      ≤ l2NormC ξ * l2NormC v := norm_dotC_le ξ v
    _ ≤ (Real.sqrt (d : ℝ) * ‖ξ‖) * l2NormC v :=
        mul_le_mul_of_nonneg_right (l2NormC_le_sqrt_mul_norm ξ) (l2NormC_nonneg' v)
    _ = (Real.sqrt (d : ℝ) * l2NormC v) * ‖ξ‖ := by ring

private noncomputable def dotR_CLM {d : ℕ} (v : RVec d) : RVec d →L[ℝ] ℝ :=
  ∑ i : Fin d, v i • ContinuousLinearMap.proj i

private lemma dotR_CLM_apply {d : ℕ} (v x : RVec d) :
    dotR_CLM v x = dotR x v := by
  unfold dotR_CLM dotR
  simp [mul_comm]

private lemma norm_dotR_CLM_le {d : ℕ} (v : RVec d) :
    ‖dotR_CLM v‖ ≤ Real.sqrt (d : ℝ) * l2NormR v := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (l2NormR_nonneg' v)) fun x => ?_
  rw [dotR_CLM_apply, Real.norm_eq_abs]
  calc |dotR x v|
      ≤ l2NormR x * l2NormR v := abs_dotR_le x v
    _ ≤ (Real.sqrt (d : ℝ) * ‖x‖) * l2NormR v :=
        mul_le_mul_of_nonneg_right (l2NormR_le_sqrt_mul_norm x) (l2NormR_nonneg' v)
    _ = (Real.sqrt (d : ℝ) * l2NormR v) * ‖x‖ := by ring

/-- General holomorphy criterion for lattice Fourier–Laplace series on any open set `U ⊆ ℂ^d`
with uniform exponential-moment majorant. -/
private lemma differentiableOn_complex_exp_tsum {d : ℕ} {U : Set (CVec d)} (hU : IsOpen U)
    {c : ZLat d → ℂ} {u_maj : ZLat d → ℝ}
    (hu_sum : Summable u_maj)
    (hu_mom : Summable (fun y : ZLat d => u_maj y * l2NormR (zToR y)))
    (hbdd : ∀ y : ZLat d, ∀ ζ ∈ U, ‖Complex.exp (dotC ζ (zToC y)) * c y‖ ≤ u_maj y) :
    DifferentiableOn ℂ (fun ζ : CVec d => ∑' y : ZLat d, Complex.exp (dotC ζ (zToC y)) * c y) U := by
  let f : ZLat d → CVec d → ℂ := fun y ζ => Complex.exp (dotC ζ (zToC y)) * c y
  let f' : ZLat d → CVec d → CVec d →L[ℂ] ℂ := fun y ζ =>
    (Complex.exp (dotC ζ (zToC y)) * c y) • dotC_CLM (zToC y)
  have hf_has : ∀ y : ZLat d, ∀ ζ : CVec d, HasFDerivAt (f y) (f' y ζ) ζ := fun y ζ => by
    have hdot : HasFDerivAt (fun w : CVec d => dotC w (zToC y)) (dotC_CLM (zToC y)) ζ := by
      have heq : (fun w : CVec d => dotC w (zToC y)) = dotC_CLM (zToC y) :=
        funext fun w => (dotC_CLM_apply (zToC y) w).symm
      rw [heq]; exact (dotC_CLM (zToC y)).hasFDerivAt
    have hexp : HasFDerivAt (fun w : CVec d => Complex.exp (dotC w (zToC y)))
        (Complex.exp (dotC ζ (zToC y)) • dotC_CLM (zToC y)) ζ :=
      (Complex.hasDerivAt_exp (dotC ζ (zToC y))).comp_hasFDerivAt ζ hdot
    refine (hexp.mul_const (c y)).congr_fderiv ?_
    ext v; simp [f', smul_eq_mul, mul_assoc, mul_comm]
  have hf'_bdd : ∀ y : ZLat d, ∀ ζ ∈ U,
      ‖f' y ζ‖ ≤ Real.sqrt (d : ℝ) * (u_maj y * l2NormR (zToR y)) := fun y ζ hζ => by
    dsimp [f']
    rw [norm_smul]
    have h1 := hbdd y ζ hζ
    have h2 := norm_dotC_CLM_le (zToC y)
    rw [l2NormC_zToC] at h2
    have hu_nn : 0 ≤ u_maj y := (norm_nonneg _).trans h1
    calc ‖Complex.exp (dotC ζ (zToC y)) * c y‖ * ‖dotC_CLM (zToC y)‖
        ≤ u_maj y * (Real.sqrt (d : ℝ) * l2NormR (zToR y)) :=
          mul_le_mul h1 h2 (norm_nonneg _) hu_nn
      _ = Real.sqrt (d : ℝ) * (u_maj y * l2NormR (zToR y)) := by ring
  have htend_f' : TendstoUniformlyOn
      (fun (s : Finset (ZLat d)) (ζ : CVec d) => ∑ y ∈ s, f' y ζ)
      (fun ζ : CVec d => ∑' y : ZLat d, f' y ζ) atTop U :=
    tendstoUniformlyOn_tsum (hu_mom.mul_left (Real.sqrt (d : ℝ))) hf'_bdd
  intro ζ₀ hζ₀
  have hfd := hasFDerivAt_of_tendstoUniformlyOn hU htend_f'
    (fun s ζ _ => HasFDerivAt.fun_sum fun y _ => hf_has y ζ)
    (fun ζ hζ => (Summable.of_norm_bounded hu_sum fun y => hbdd y ζ hζ).hasSum)
    hζ₀
  exact hfd.differentiableAt.differentiableWithinAt

private noncomputable def laplaceC {d : ℕ} (w : ZLat d → ℝ) (ζ : CVec d) : ℂ :=
  ∑' y : ZLat d, Complex.exp (dotC ζ (zToC y)) * (w y : ℂ)

private noncomputable def laplaceR {d : ℕ} (w : ZLat d → ℝ) (x : RVec d) : ℝ :=
  ∑' y : ZLat d, Real.exp (dotR x (zToR y)) * w y

private lemma laplaceC_rToC {d : ℕ} (w : ZLat d → ℝ) (x : RVec d) :
    laplaceC w (rToC x) = (laplaceR w x : ℂ) := by
  unfold laplaceC laplaceR
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun y => ?_
  rw [dotC_rToC_zToC, Complex.ofReal_mul, Complex.ofReal_exp]

private lemma laplaceC_zero {d : ℕ} (w : ZLat d → ℝ) :
    laplaceC w 0 = ((∑' y : ZLat d, w y : ℝ) : ℂ) := by
  have h0 : (0 : CVec d) = rToC 0 := by funext i; simp [rToC]
  rw [h0, laplaceC_rToC]
  congr 1
  unfold laplaceR
  refine tsum_congr fun y => by simp [dotR]

private lemma laplaceR_zero {d : ℕ} (w : ZLat d → ℝ) :
    laplaceR w 0 = ∑' y : ZLat d, w y := by
  unfold laplaceR
  refine tsum_congr fun y => by simp [dotR]

private lemma laplaceC_bounds_and_holo {d : ℕ} (hd : 2 ≤ d)
    {w : ZLat d → ℝ} {C α : ℝ} (hα : 0 < α)
    (hw : ∀ y : ZLat d, |w y| ≤ C * Real.exp (-α * l2NormR (zToR y))) :
    DifferentiableOn ℂ (laplaceC w) {ζ : CVec d | l2NormC ζ < 3 * α / 4} ∧
    (∀ ζ : CVec d, l2NormC ζ ≤ α / 2 →
      ‖laplaceC w ζ‖ ≤ C * ∑' y : ZLat d, Real.exp (-(α / 2) * l2NormR (zToR y))) ∧
    (∀ ζ : CVec d, l2NormC ζ ≤ α / 2 →
      ‖laplaceC w ζ - laplaceC w 0‖ ≤
        l2NormC ζ * (C * ∑' y : ZLat d,
          l2NormR (zToR y) * Real.exp (-(α / 2) * l2NormR (zToR y)))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hopen : IsOpen {ζ : CVec d | l2NormC ζ < 3 * α / 4} :=
      isOpen_lt continuous_l2NormC continuous_const
    let u_maj : ZLat d → ℝ := fun y => C * Real.exp (-(α / 4) * l2NormR (zToR y))
    have hu_sum : Summable u_maj :=
      (summable_exp_neg_l2NormZ hd (by positivity : 0 < α / 4)).mul_left C
    have hu_mom : Summable (fun y : ZLat d => u_maj y * l2NormR (zToR y)) := by
      refine ((summable_pow_mul_exp_neg_l2NormZ hd 1 (by positivity : 0 < α / 4)).mul_left C).congr fun y => ?_
      dsimp [u_maj]; ring
    refine differentiableOn_complex_exp_tsum hopen hu_sum hu_mom fun y ζ hζ => ?_
    rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_eq_abs]
    have hdot : dotR (reVec ζ) (zToR y) ≤ (3 * α / 4) * l2NormR (zToR y) := by
      calc dotR (reVec ζ) (zToR y)
          ≤ |dotR (reVec ζ) (zToR y)| := le_abs_self _
        _ ≤ l2NormR (reVec ζ) * l2NormR (zToR y) := abs_dotR_le _ _
        _ ≤ (3 * α / 4) * l2NormR (zToR y) :=
            mul_le_mul_of_nonneg_right ((l2NormR_reVec_le ζ).trans hζ.le) (l2NormR_nonneg' _)
    calc Real.exp (dotR (reVec ζ) (zToR y)) * |w y|
        ≤ Real.exp ((3 * α / 4) * l2NormR (zToR y)) * (C * Real.exp (-α * l2NormR (zToR y))) :=
          mul_le_mul (Real.exp_le_exp.mpr hdot) (hw y) (abs_nonneg _) (Real.exp_pos _).le
      _ = u_maj y := by
          dsimp [u_maj]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  · intro ζ hζ
    let g : ZLat d → ℝ := fun y => C * Real.exp (-(α / 2) * l2NormR (zToR y))
    have hg_sum : Summable g := (summable_exp_neg_l2NormZ hd (half_pos hα)).mul_left C
    have hterm : ∀ y : ZLat d, ‖Complex.exp (dotC ζ (zToC y)) * (w y : ℂ)‖ ≤ g y := fun y => by
      rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_eq_abs]
      have hdot : dotR (reVec ζ) (zToR y) ≤ (α / 2) * l2NormR (zToR y) :=
        (le_abs_self _).trans ((abs_dotR_le _ _).trans
          (mul_le_mul_of_nonneg_right ((l2NormR_reVec_le ζ).trans hζ) (l2NormR_nonneg' _)))
      calc Real.exp (dotR (reVec ζ) (zToR y)) * |w y|
          ≤ Real.exp ((α / 2) * l2NormR (zToR y)) * (C * Real.exp (-α * l2NormR (zToR y))) :=
            mul_le_mul (Real.exp_le_exp.mpr hdot) (hw y) (abs_nonneg _) (Real.exp_pos _).le
        _ = g y := by dsimp [g]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hnorm_sum : Summable (fun y : ZLat d => ‖Complex.exp (dotC ζ (zToC y)) * (w y : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hg_sum
    calc ‖laplaceC w ζ‖
        ≤ ∑' y : ZLat d, ‖Complex.exp (dotC ζ (zToC y)) * (w y : ℂ)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' y : ZLat d, g y := hnorm_sum.tsum_le_tsum hterm hg_sum
      _ = C * ∑' y : ZLat d, Real.exp (-(α / 2) * l2NormR (zToR y)) := tsum_mul_left
  · intro ζ hζ
    let g₁ : ZLat d → ℝ := fun y =>
      l2NormC ζ * (C * (l2NormR (zToR y) * Real.exp (-(α / 2) * l2NormR (zToR y))))
    have hm1 := summable_pow_mul_exp_neg_l2NormZ hd 1 (half_pos hα)
    have hg₁_sum : Summable g₁ := by
      refine ((hm1.mul_left C).mul_left (l2NormC ζ)).congr fun y => ?_
      dsimp [g₁]; simp [pow_one]
    have h0_sum : Summable (fun y : ZLat d => (w y : ℂ)) := by
      refine Summable.of_norm_bounded
        ((summable_exp_neg_l2NormZ hd hα).mul_left C) fun y => ?_
      simpa [Complex.norm_real, Real.norm_eq_abs] using hw y
    have hζ_sum : Summable (fun y : ZLat d => Complex.exp (dotC ζ (zToC y)) * (w y : ℂ)) := by
      refine Summable.of_norm_bounded
        ((summable_exp_neg_l2NormZ hd (half_pos hα)).mul_left C) fun y => ?_
      rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_eq_abs]
      have hdot : dotR (reVec ζ) (zToR y) ≤ (α / 2) * l2NormR (zToR y) :=
        (le_abs_self _).trans ((abs_dotR_le _ _).trans
          (mul_le_mul_of_nonneg_right ((l2NormR_reVec_le ζ).trans hζ) (l2NormR_nonneg' _)))
      calc Real.exp (dotR (reVec ζ) (zToR y)) * |w y|
          ≤ Real.exp ((α / 2) * l2NormR (zToR y)) * (C * Real.exp (-α * l2NormR (zToR y))) :=
            mul_le_mul (Real.exp_le_exp.mpr hdot) (hw y) (abs_nonneg _) (Real.exp_pos _).le
        _ = C * Real.exp (-(α / 2) * l2NormR (zToR y)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hsub_tsum : laplaceC w ζ - laplaceC w 0 =
        ∑' y : ZLat d, (Complex.exp (dotC ζ (zToC y)) - 1) * (w y : ℂ) := by
      unfold laplaceC
      have h0_eq : (fun y : ZLat d => Complex.exp (dotC 0 (zToC y)) * (w y : ℂ)) =
          fun y => (w y : ℂ) := by
        funext y; simp [dotC]
      rw [h0_eq, ← hζ_sum.tsum_sub h0_sum]
      exact tsum_congr fun y => by ring
    have hterm : ∀ y : ZLat d, ‖(Complex.exp (dotC ζ (zToC y)) - 1) * (w y : ℂ)‖ ≤ g₁ y := fun y => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hndot : ‖dotC ζ (zToC y)‖ ≤ l2NormC ζ * l2NormR (zToR y) := by
        simpa [l2NormC_zToC] using norm_dotC_le ζ (zToC y)
      have hndot2 : ‖dotC ζ (zToC y)‖ ≤ (α / 2) * l2NormR (zToR y) :=
        hndot.trans (mul_le_mul_of_nonneg_right hζ (l2NormR_nonneg' _))
      have hexp1 : ‖Complex.exp (dotC ζ (zToC y)) - 1‖ ≤
          (l2NormC ζ * l2NormR (zToR y)) * Real.exp ((α / 2) * l2NormR (zToR y)) :=
        (norm_complex_exp_sub_one_le _).trans
          (mul_le_mul hndot (Real.exp_le_exp.mpr hndot2) (Real.exp_pos _).le
            (mul_nonneg (l2NormC_nonneg' _) (l2NormR_nonneg' _)))
      calc ‖Complex.exp (dotC ζ (zToC y)) - 1‖ * |w y|
          ≤ ((l2NormC ζ * l2NormR (zToR y)) * Real.exp ((α / 2) * l2NormR (zToR y))) *
              (C * Real.exp (-α * l2NormR (zToR y))) :=
            mul_le_mul hexp1 (hw y) (abs_nonneg _)
              (mul_nonneg (mul_nonneg (l2NormC_nonneg' _) (l2NormR_nonneg' _)) (Real.exp_pos _).le)
        _ = g₁ y := by
            dsimp [g₁]
            have hexp_mul : Real.exp ((α / 2) * l2NormR (zToR y)) * Real.exp (-α * l2NormR (zToR y)) =
                Real.exp (-(α / 2) * l2NormR (zToR y)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc (l2NormC ζ * l2NormR (zToR y) * Real.exp ((α / 2) * l2NormR (zToR y))) *
                  (C * Real.exp (-α * l2NormR (zToR y)))
                = l2NormC ζ * C * l2NormR (zToR y) *
                    (Real.exp ((α / 2) * l2NormR (zToR y)) * Real.exp (-α * l2NormR (zToR y))) := by ring
              _ = l2NormC ζ * C * l2NormR (zToR y) * Real.exp (-(α / 2) * l2NormR (zToR y)) := by
                    rw [hexp_mul]
              _ = _ := by ring
    have hnorm_sum : Summable (fun y : ZLat d => ‖(Complex.exp (dotC ζ (zToC y)) - 1) * (w y : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hg₁_sum
    rw [hsub_tsum]
    calc ‖∑' y : ZLat d, (Complex.exp (dotC ζ (zToC y)) - 1) * (w y : ℂ)‖
        ≤ ∑' y : ZLat d, ‖(Complex.exp (dotC ζ (zToC y)) - 1) * (w y : ℂ)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' y : ZLat d, g₁ y := hnorm_sum.tsum_le_tsum hterm hg₁_sum
      _ = l2NormC ζ * (C * ∑' y : ZLat d,
            l2NormR (zToR y) * Real.exp (-(α / 2) * l2NormR (zToR y))) := by
          dsimp [g₁]; rw [tsum_mul_left, tsum_mul_left]

/-- First Fréchet derivative of `laplaceR w` on `{x : ℝ^d | |x| < 3 α / 4}`. -/
private lemma hasFDerivAt_laplaceR {d : ℕ} (hd : 2 ≤ d)
    {w : ZLat d → ℝ} {C α : ℝ} (hα : 0 < α)
    (hw : ∀ y : ZLat d, |w y| ≤ C * Real.exp (-α * l2NormR (zToR y)))
    {x : RVec d} (hx : l2NormR x < 3 * α / 4) :
    HasFDerivAt (laplaceR w)
      (∑' y : ZLat d, (Real.exp (dotR x (zToR y)) * w y) • dotR_CLM (zToR y)) x ∧
    ∀ η : RVec d,
      fderiv ℝ (laplaceR w) x η = laplaceR (fun y => w y * dotR η (zToR y)) x := by
  let U : Set (RVec d) := {z : RVec d | l2NormR z < 3 * α / 4}
  have hU : IsOpen U := isOpen_lt continuous_l2NormR continuous_const
  let f : ZLat d → RVec d → ℝ := fun y z => Real.exp (dotR z (zToR y)) * w y
  let f' : ZLat d → RVec d → RVec d →L[ℝ] ℝ := fun y z =>
    (Real.exp (dotR z (zToR y)) * w y) • dotR_CLM (zToR y)
  have hw' : ∀ y : ZLat d, |w y| ≤ max C 0 * Real.exp (-α * l2NormR (zToR y)) := fun y =>
    (hw y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  let u_maj : ZLat d → ℝ := fun y => max C 0 * Real.exp (-(α / 4) * l2NormR (zToR y))
  have hu_sum : Summable u_maj :=
    (summable_exp_neg_l2NormZ hd (by positivity : 0 < α / 4)).mul_left (max C 0)
  have hu_mom : Summable (fun y : ZLat d =>
      Real.sqrt (d : ℝ) * (u_maj y * l2NormR (zToR y))) := by
    refine (((summable_pow_mul_exp_neg_l2NormZ hd 1 (by positivity : 0 < α / 4)).mul_left
      (max C 0)).mul_left (Real.sqrt (d : ℝ))).congr fun y => ?_
    dsimp [u_maj]; ring
  have hf_bdd : ∀ y : ZLat d, ∀ z ∈ U, ‖f y z‖ ≤ u_maj y := fun y z hz => by
    simp only [f, u_maj, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdot : dotR z (zToR y) ≤ (3 * α / 4) * l2NormR (zToR y) :=
      (le_abs_self _).trans ((abs_dotR_le _ _).trans
        (mul_le_mul_of_nonneg_right (le_of_lt hz) (l2NormR_nonneg' _)))
    calc Real.exp (dotR z (zToR y)) * |w y|
        ≤ Real.exp ((3 * α / 4) * l2NormR (zToR y)) * (max C 0 * Real.exp (-α * l2NormR (zToR y))) :=
          mul_le_mul (Real.exp_le_exp.mpr hdot) (hw' y) (abs_nonneg _) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (-(α / 4) * l2NormR (zToR y)) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hf'_bdd : ∀ y : ZLat d, ∀ z ∈ U,
      ‖f' y z‖ ≤ Real.sqrt (d : ℝ) * (u_maj y * l2NormR (zToR y)) := fun y z hz => by
    dsimp [f']
    rw [norm_smul]
    calc ‖Real.exp (dotR z (zToR y)) * w y‖ * ‖dotR_CLM (zToR y)‖
        ≤ u_maj y * (Real.sqrt (d : ℝ) * l2NormR (zToR y)) :=
          mul_le_mul (hf_bdd y z hz) (norm_dotR_CLM_le (zToR y)) (norm_nonneg _)
            ((norm_nonneg _).trans (hf_bdd y z hz))
      _ = Real.sqrt (d : ℝ) * (u_maj y * l2NormR (zToR y)) := by ring
  have hf_has : ∀ y : ZLat d, ∀ z : RVec d, HasFDerivAt (f y) (f' y z) z := fun y z => by
    have hdot : HasFDerivAt (fun v : RVec d => dotR v (zToR y)) (dotR_CLM (zToR y)) z := by
      have heq : (fun v : RVec d => dotR v (zToR y)) = dotR_CLM (zToR y) :=
        funext fun v => (dotR_CLM_apply (zToR y) v).symm
      rw [heq]; exact (dotR_CLM (zToR y)).hasFDerivAt
    have hexp := (Real.hasDerivAt_exp (dotR z (zToR y))).comp_hasFDerivAt z hdot
    refine (hexp.mul_const (w y)).congr_fderiv ?_
    ext v; simp [f', smul_eq_mul, mul_assoc, mul_comm]
  have htend : TendstoUniformlyOn
      (fun (s : Finset (ZLat d)) (z : RVec d) => ∑ y ∈ s, f' y z)
      (fun z : RVec d => ∑' y : ZLat d, f' y z) atTop U :=
    tendstoUniformlyOn_tsum hu_mom hf'_bdd
  have hfd : HasFDerivAt (laplaceR w) (∑' y : ZLat d, f' y x) x :=
    hasFDerivAt_of_tendstoUniformlyOn hU htend
      (fun s z _ => HasFDerivAt.fun_sum fun y _ => hf_has y z)
      (fun z hz => (Summable.of_norm_bounded hu_sum fun y => hf_bdd y z hz).hasSum)
      hx
  refine ⟨hfd, fun η => ?_⟩
  rw [hfd.fderiv]
  have hsum_f' : Summable (fun y : ZLat d => f' y x) :=
    Summable.of_norm_bounded hu_mom fun y => hf'_bdd y x hx
  have happly := ((ContinuousLinearMap.apply ℝ ℝ η).hasSum hsum_f'.hasSum).tsum_eq.symm
  dsimp at happly
  rw [happly]
  unfold laplaceR
  refine tsum_congr fun y => ?_
  simp [f', dotR_CLM_apply, mul_assoc]

/-- Second directional derivative of `laplaceR w` on `{x : ℝ^d | |x| < α / 2}`. -/
private lemma hasFDerivAt_second_laplaceR {d : ℕ} (hd : 2 ≤ d)
    {w : ZLat d → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hw : ∀ y : ZLat d, |w y| ≤ C * Real.exp (-α * l2NormR (zToR y)))
    {x : RVec d} (hx : l2NormR x < α / 2) (η : RVec d) :
    DifferentiableAt ℝ (fun z : RVec d => fderiv ℝ (laplaceR w) z η) x ∧
    fderiv ℝ (fun z : RVec d => fderiv ℝ (laplaceR w) z η) x η =
      laplaceR (fun y => w y * (dotR η (zToR y)) ^ 2) x := by
  let α' : ℝ := 3 * α / 4
  have hα' : 0 < α' := by positivity
  let C' : ℝ := C * l2NormR η * (3 / (α / 4))
  have hw' : ∀ y : ZLat d, |w y * dotR η (zToR y)| ≤ C' * Real.exp (-α' * l2NormR (zToR y)) := fun y => by
    rw [abs_mul]
    have h1 : |dotR η (zToR y)| ≤ l2NormR η * l2NormR (zToR y) := abs_dotR_le _ _
    have h2 : l2NormR (zToR y) ≤ (3 / (α / 4)) * Real.exp ((α / 4) * l2NormR (zToR y)) := by
      have h2' := pow_mul_exp_neg_le 1 (by positivity : 0 < α / 4) (l2NormR_nonneg' (zToR y))
      norm_num at h2'
      exact h2'
    have hdot_le : |dotR η (zToR y)| ≤
        l2NormR η * ((3 / (α / 4)) * Real.exp ((α / 4) * l2NormR (zToR y))) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (l2NormR_nonneg' η))
    calc |w y| * |dotR η (zToR y)|
        ≤ (C * Real.exp (-α * l2NormR (zToR y))) *
            (l2NormR η * ((3 / (α / 4)) * Real.exp ((α / 4) * l2NormR (zToR y)))) :=
          mul_le_mul (hw y) hdot_le (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ = C' * (Real.exp (-α * l2NormR (zToR y)) * Real.exp ((α / 4) * l2NormR (zToR y))) := by
          dsimp [C']; ring
      _ = C' * Real.exp (-α' * l2NormR (zToR y)) := by
          rw [← Real.exp_add]; congr 2; dsimp [α']; ring
  have hx' : l2NormR x < 3 * α' / 4 := by dsimp [α']; linarith
  obtain ⟨hfd2, heval2⟩ := hasFDerivAt_laplaceR hd hα' hw' hx'
  have hev : (fun z : RVec d => fderiv ℝ (laplaceR w) z η) =ᶠ[𝓝 x]
      laplaceR (fun y => w y * dotR η (zToR y)) := by
    have hopen : IsOpen {z : RVec d | l2NormR z < 3 * α / 4} :=
      isOpen_lt continuous_l2NormR continuous_const
    have hx_in : x ∈ {z : RVec d | l2NormR z < 3 * α / 4} := lt_trans hx (by linarith)
    filter_upwards [hopen.mem_nhds hx_in] with z hz
    exact (hasFDerivAt_laplaceR hd hα hw hz).2 η
  have hfd_eq := hfd2.congr_of_eventuallyEq hev
  refine ⟨hfd_eq.differentiableAt, ?_⟩
  rw [hfd_eq.fderiv, ← hfd2.fderiv, heval2 η]
  unfold laplaceR
  refine tsum_congr fun y => by ring

/-- Perturbation bound on `fderiv ℝ (laplaceR w) x η - fderiv ℝ (laplaceR w) 0 η`
for `l2NormR x ≤ α / 2`. -/
private lemma fderiv_laplaceR_sub_zero_le {d : ℕ} (hd : 2 ≤ d)
    {w : ZLat d → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hw : ∀ y : ZLat d, |w y| ≤ C * Real.exp (-α * l2NormR (zToR y)))
    {x : RVec d} (hx : l2NormR x ≤ α / 2) (η : RVec d) :
    |fderiv ℝ (laplaceR w) x η - fderiv ℝ (laplaceR w) 0 η| ≤
      l2NormR x * l2NormR η *
        (C * ∑' y : ZLat d, (l2NormR (zToR y)) ^ 2 * Real.exp (-(α / 2) * l2NormR (zToR y))) := by
  have hx_lt : l2NormR x < 3 * α / 4 := lt_of_le_of_lt hx (by linarith)
  have h0_lt : l2NormR (0 : RVec d) < 3 * α / 4 := by rw [l2NormR_zero']; positivity
  rw [(hasFDerivAt_laplaceR hd hα hw hx_lt).2 η, (hasFDerivAt_laplaceR hd hα hw h0_lt).2 η]
  unfold laplaceR
  have h0_eq : (fun y : ZLat d => Real.exp (dotR 0 (zToR y)) * (w y * dotR η (zToR y))) =
      fun y => w y * dotR η (zToR y) := by funext y; simp [dotR]
  rw [h0_eq]
  have hm1 := summable_pow_mul_exp_neg_l2NormZ hd 1 (half_pos hα)
  have hm2 := summable_pow_mul_exp_neg_l2NormZ hd 2 (half_pos hα)
  have hs_x : Summable (fun y : ZLat d => Real.exp (dotR x (zToR y)) * (w y * dotR η (zToR y))) := by
    refine Summable.of_norm_bounded ((hm1.mul_left C).mul_left (l2NormR η)) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdot_x : dotR x (zToR y) ≤ (α / 2) * l2NormR (zToR y) :=
      (le_abs_self _).trans ((abs_dotR_le _ _).trans (mul_le_mul_of_nonneg_right hx (l2NormR_nonneg' _)))
    calc Real.exp (dotR x (zToR y)) * (|w y| * |dotR η (zToR y)|)
        ≤ Real.exp ((α / 2) * l2NormR (zToR y)) *
            ((C * Real.exp (-α * l2NormR (zToR y))) * (l2NormR η * l2NormR (zToR y))) :=
          mul_le_mul (Real.exp_le_exp.mpr hdot_x)
            (mul_le_mul (hw y) (abs_dotR_le _ _) (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le
      _ = l2NormR η * (C * (l2NormR (zToR y) ^ 1 * Real.exp (-(α / 2) * l2NormR (zToR y)))) := by
          have hexp_mul : Real.exp ((α / 2) * l2NormR (zToR y)) * Real.exp (-α * l2NormR (zToR y)) =
              Real.exp (-(α / 2) * l2NormR (zToR y)) := by
            rw [← Real.exp_add]; congr 1; ring
          simp only [pow_one]
          calc Real.exp ((α / 2) * l2NormR (zToR y)) *
                (C * Real.exp (-α * l2NormR (zToR y)) * (l2NormR η * l2NormR (zToR y)))
              = l2NormR η * C * l2NormR (zToR y) *
                  (Real.exp ((α / 2) * l2NormR (zToR y)) * Real.exp (-α * l2NormR (zToR y))) := by ring
            _ = _ := by rw [hexp_mul]; ring
  have hs_0 : Summable (fun y : ZLat d => w y * dotR η (zToR y)) := by
    refine Summable.of_norm_bounded ((hm1.mul_left C).mul_left (l2NormR η)) fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hle_exp : Real.exp (-α * l2NormR (zToR y)) ≤ Real.exp (-(α / 2) * l2NormR (zToR y)) :=
      Real.exp_le_exp.mpr (by nlinarith [l2NormR_nonneg' (zToR y)])
    calc |w y| * |dotR η (zToR y)|
        ≤ (C * Real.exp (-α * l2NormR (zToR y))) * (l2NormR η * l2NormR (zToR y)) :=
          mul_le_mul (hw y) (abs_dotR_le _ _) (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
      _ ≤ (C * Real.exp (-(α / 2) * l2NormR (zToR y))) * (l2NormR η * l2NormR (zToR y)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_exp hC)
            (mul_nonneg (l2NormR_nonneg' _) (l2NormR_nonneg' _))
      _ = l2NormR η * (C * (l2NormR (zToR y) ^ 1 * Real.exp (-(α / 2) * l2NormR (zToR y)))) := by
          simp only [pow_one]; ring
  rw [← hs_x.tsum_sub hs_0]
  let g₂ : ZLat d → ℝ := fun y =>
    (l2NormR x * l2NormR η) * (C * ((l2NormR (zToR y)) ^ 2 * Real.exp (-(α / 2) * l2NormR (zToR y))))
  have hg₂_sum : Summable g₂ := (hm2.mul_left C).mul_left (l2NormR x * l2NormR η)
  have hterm : ∀ y : ZLat d,
      ‖Real.exp (dotR x (zToR y)) * (w y * dotR η (zToR y)) - w y * dotR η (zToR y)‖ ≤ g₂ y := fun y => by
    have hfac : Real.exp (dotR x (zToR y)) * (w y * dotR η (zToR y)) - w y * dotR η (zToR y) =
        (Real.exp (dotR x (zToR y)) - 1) * w y * dotR η (zToR y) := by ring
    rw [hfac, Real.norm_eq_abs, abs_mul, abs_mul]
    have hdot1 : |dotR x (zToR y)| ≤ l2NormR x * l2NormR (zToR y) := abs_dotR_le _ _
    have hdot2 : |dotR x (zToR y)| ≤ (α / 2) * l2NormR (zToR y) :=
      hdot1.trans (mul_le_mul_of_nonneg_right hx (l2NormR_nonneg' _))
    have hexp1 : |Real.exp (dotR x (zToR y)) - 1| ≤
        (l2NormR x * l2NormR (zToR y)) * Real.exp ((α / 2) * l2NormR (zToR y)) :=
      (abs_real_exp_sub_one_le _).trans
        (mul_le_mul hdot1 (Real.exp_le_exp.mpr hdot2) (Real.exp_pos _).le
          (mul_nonneg (l2NormR_nonneg' _) (l2NormR_nonneg' _)))
    have h12_nn : 0 ≤ ((l2NormR x * l2NormR (zToR y)) * Real.exp ((α / 2) * l2NormR (zToR y))) :=
      mul_nonneg (mul_nonneg (l2NormR_nonneg' _) (l2NormR_nonneg' _)) (Real.exp_pos _).le
    calc |Real.exp (dotR x (zToR y)) - 1| * |w y| * |dotR η (zToR y)|
        ≤ ((l2NormR x * l2NormR (zToR y)) * Real.exp ((α / 2) * l2NormR (zToR y))) *
            (C * Real.exp (-α * l2NormR (zToR y))) * (l2NormR η * l2NormR (zToR y)) := by
          refine mul_le_mul
            (mul_le_mul hexp1 (hw y) (abs_nonneg _) h12_nn)
            (abs_dotR_le _ _) (abs_nonneg _)
            (mul_nonneg h12_nn (mul_nonneg hC (Real.exp_pos _).le))
      _ = g₂ y := by
          dsimp [g₂]
          have hexp_mul : Real.exp ((α / 2) * l2NormR (zToR y)) * Real.exp (-α * l2NormR (zToR y)) =
              Real.exp (-(α / 2) * l2NormR (zToR y)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (l2NormR x * l2NormR (zToR y) * Real.exp ((α / 2) * l2NormR (zToR y))) *
                (C * Real.exp (-α * l2NormR (zToR y))) * (l2NormR η * l2NormR (zToR y))
              = (l2NormR x * l2NormR η) * C * (l2NormR (zToR y)) ^ 2 *
                  (Real.exp ((α / 2) * l2NormR (zToR y)) * Real.exp (-α * l2NormR (zToR y))) := by ring
            _ = _ := by rw [hexp_mul]; ring
  have hnorm_sum : Summable (fun y : ZLat d =>
      ‖Real.exp (dotR x (zToR y)) * (w y * dotR η (zToR y)) - w y * dotR η (zToR y)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hg₂_sum
  rw [← Real.norm_eq_abs]
  calc ‖∑' y : ZLat d, (Real.exp (dotR x (zToR y)) * (w y * dotR η (zToR y)) - w y * dotR η (zToR y))‖
      ≤ ∑' y : ZLat d, ‖Real.exp (dotR x (zToR y)) * (w y * dotR η (zToR y)) - w y * dotR η (zToR y)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' y : ZLat d, g₂ y := hnorm_sum.tsum_le_tsum hterm hg₂_sum
    _ = l2NormR x * l2NormR η *
          (C * ∑' y : ZLat d, (l2NormR (zToR y)) ^ 2 * Real.exp (-(α / 2) * l2NormR (zToR y))) := by
        dsimp [g₂]; rw [tsum_mul_left, tsum_mul_left]

/-! ### Section 4: Convolution Multiplicativity, Moments, and Renewal Identity -/

private lemma zToR_add {d : ℕ} (x y : ZLat d) : zToR (x + y) = zToR x + zToR y := by
  funext i; simp [zToR]

private lemma zToR_sub {d : ℕ} (x y : ZLat d) : zToR (x - y) = zToR x - zToR y := by
  funext i; simp [zToR]

private lemma zToC_add {d : ℕ} (x y : ZLat d) : zToC (x + y) = zToC x + zToC y := by
  funext i; simp [zToC]

private lemma dotR_add_right {d : ℕ} (ξ x y : RVec d) :
    dotR ξ (x + y) = dotR ξ x + dotR ξ y := by
  unfold dotR; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp; ring

private lemma dotR_sub_right {d : ℕ} (ξ x y : RVec d) :
    dotR ξ (x - y) = dotR ξ x - dotR ξ y := by
  unfold dotR; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp; ring

private lemma dotC_add_right {d : ℕ} (ζ x y : CVec d) :
    dotC ζ (x + y) = dotC ζ x + dotC ζ y := by
  unfold dotC; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp; ring

private lemma dotC_sub_left {d : ℕ} (ξ ζ x : CVec d) :
    dotC (ξ - ζ) x = dotC ξ x - dotC ζ x := by
  unfold dotC; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp; ring

private lemma convZ_laplace {d : ℕ} {f g : ZLat d → ℝ}
    (hf0 : ∀ y, 0 ≤ f y) (hg0 : ∀ y, 0 ≤ g y) (ζ : CVec d)
    (hf : Summable (fun y : ZLat d => Real.exp (dotR (reVec ζ) (zToR y)) * f y))
    (hg : Summable (fun y : ZLat d => Real.exp (dotR (reVec ζ) (zToR y)) * g y)) :
    (∀ x : ZLat d, 0 ≤ convZ f g x) ∧
    Summable (fun x : ZLat d => Real.exp (dotR (reVec ζ) (zToR x)) * convZ f g x) ∧
    (∑' x : ZLat d, Real.exp (dotR (reVec ζ) (zToR x)) * convZ f g x) =
      (∑' y : ZLat d, Real.exp (dotR (reVec ζ) (zToR y)) * f y) *
      (∑' y : ZLat d, Real.exp (dotR (reVec ζ) (zToR y)) * g y) ∧
    Summable (fun x : ZLat d => Complex.exp (dotC ζ (zToC x)) * (convZ f g x : ℂ)) ∧
    laplaceC (convZ f g) ζ = laplaceC f ζ * laplaceC g ζ := by
  let wR : ZLat d → ℝ := fun y => Real.exp (dotR (reVec ζ) (zToR y))
  let wC : ZLat d → ℂ := fun y => Complex.exp (dotC ζ (zToC y))
  have hwR_add : ∀ y₁ y₂ : ZLat d, wR (y₁ + y₂) = wR y₁ * wR y₂ := fun y₁ y₂ => by
    dsimp [wR]; rw [zToR_add, dotR_add_right, Real.exp_add]
  have hwC_add : ∀ y₁ y₂ : ZLat d, wC (y₁ + y₂) = wC y₁ * wC y₂ := fun y₁ y₂ => by
    dsimp [wC]; rw [zToC_add, dotC_add_right, Complex.exp_add]
  have hconv_nn : ∀ x : ZLat d, 0 ≤ convZ f g x := fun x =>
    tsum_nonneg fun y => mul_nonneg (hf0 y) (hg0 (x - y))
  let e : ZLat d × ZLat d ≃ ZLat d × ZLat d :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun ⟨x, y⟩ => by ext <;> simp
      right_inv := fun ⟨y₁, y₂⟩ => by ext <;> simp }
  let prodFnR : ZLat d × ZLat d → ℝ := fun q => (wR q.1 * f q.1) * (wR q.2 * g q.2)
  have hprod_orig : Summable prodFnR :=
    hf.mul_of_nonneg hg (fun y => mul_nonneg (Real.exp_pos _).le (hf0 y))
      (fun y => mul_nonneg (Real.exp_pos _).le (hg0 y))
  have hprod_R : Summable (fun p : ZLat d × ZLat d => wR p.1 * (f p.2 * g (p.1 - p.2))) := by
    refine (e.summable_iff.mpr hprod_orig).congr fun ⟨x, y⟩ => ?_
    dsimp [e, prodFnR]
    have hxy : y + (x - y) = x := add_sub_cancel y x
    calc (wR y * f y) * (wR (x - y) * g (x - y))
        = (wR y * wR (x - y)) * (f y * g (x - y)) := by ring
      _ = wR x * (f y * g (x - y)) := by rw [← hwR_add, hxy]
  have hconvR_eq : ∀ x : ZLat d,
      (∑' y : ZLat d, wR x * (f y * g (x - y))) = wR x * convZ f g x := fun x => by
    unfold convZ; exact tsum_mul_left
  have hsum_R : Summable (fun x : ZLat d => wR x * convZ f g x) :=
    hprod_R.prod.congr hconvR_eq
  have htsum_R : (∑' x : ZLat d, wR x * convZ f g x) =
      (∑' y : ZLat d, wR y * f y) * (∑' y : ZLat d, wR y * g y) := by
    calc ∑' x : ZLat d, wR x * convZ f g x
        = ∑' x : ZLat d, ∑' y : ZLat d, wR x * (f y * g (x - y)) :=
          tsum_congr fun x => (hconvR_eq x).symm
      _ = ∑' p : ZLat d × ZLat d, wR p.1 * (f p.2 * g (p.1 - p.2)) := hprod_R.tsum_prod.symm
      _ = ∑' p : ZLat d × ZLat d, prodFnR (e p) := by
          refine tsum_congr fun ⟨x, y⟩ => ?_
          dsimp [e, prodFnR]
          have hxy : y + (x - y) = x := add_sub_cancel y x
          nth_rw 1 [← hxy]; rw [hwR_add]; ring
      _ = ∑' q : ZLat d × ZLat d, prodFnR q := e.tsum_eq prodFnR
      _ = (∑' y : ZLat d, wR y * f y) * (∑' y : ZLat d, wR y * g y) :=
          (tsum_mul_tsum_of_summable_norm
            (hf.congr fun y => (Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf0 y))).symm)
            (hg.congr fun y => (Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg0 y))).symm)).symm
  have hprod_C_norm : Summable (fun p : ZLat d × ZLat d =>
      ‖wC p.1 * ((f p.2 : ℂ) * (g (p.1 - p.2) : ℂ))‖) := by
    refine hprod_R.congr fun ⟨x, y⟩ => ?_
    rw [norm_mul, norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hf0 y), Real.norm_of_nonneg (hg0 (x - y))]
  have hprod_C : Summable (fun p : ZLat d × ZLat d =>
      wC p.1 * ((f p.2 : ℂ) * (g (p.1 - p.2) : ℂ))) :=
    Summable.of_norm hprod_C_norm
  have hconvC_eq : ∀ x : ZLat d,
      (∑' y : ZLat d, wC x * ((f y : ℂ) * (g (x - y) : ℂ))) = wC x * (convZ f g x : ℂ) := fun x => by
    unfold convZ
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun y => by push_cast; rfl
  have hsum_C : Summable (fun x : ZLat d => wC x * (convZ f g x : ℂ)) :=
    hprod_C.prod.congr hconvC_eq
  have hfC_norm : Summable (fun y : ZLat d => ‖wC y * (f y : ℂ)‖) := by
    refine hf.congr fun y => ?_
    rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_of_nonneg (hf0 y)]
  have hgC_norm : Summable (fun y : ZLat d => ‖wC y * (g y : ℂ)‖) := by
    refine hg.congr fun y => ?_
    rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_of_nonneg (hg0 y)]
  let prodFnC : ZLat d × ZLat d → ℂ := fun q => (wC q.1 * (f q.1 : ℂ)) * (wC q.2 * (g q.2 : ℂ))
  have htsum_C : laplaceC (convZ f g) ζ = laplaceC f ζ * laplaceC g ζ := by
    unfold laplaceC
    calc ∑' x : ZLat d, wC x * (convZ f g x : ℂ)
        = ∑' x : ZLat d, ∑' y : ZLat d, wC x * ((f y : ℂ) * (g (x - y) : ℂ)) :=
          tsum_congr fun x => (hconvC_eq x).symm
      _ = ∑' p : ZLat d × ZLat d, wC p.1 * ((f p.2 : ℂ) * (g (p.1 - p.2) : ℂ)) :=
          hprod_C.tsum_prod.symm
      _ = ∑' p : ZLat d × ZLat d, prodFnC (e p) := by
          refine tsum_congr fun ⟨x, y⟩ => ?_
          dsimp [e, prodFnC]
          have hxy : y + (x - y) = x := add_sub_cancel y x
          nth_rw 1 [← hxy]; rw [hwC_add]; ring
      _ = ∑' q : ZLat d × ZLat d, prodFnC q := e.tsum_eq prodFnC
      _ = (∑' y : ZLat d, wC y * (f y : ℂ)) * (∑' y : ZLat d, wC y * (g y : ℂ)) :=
          (tsum_mul_tsum_of_summable_norm hfC_norm hgC_norm).symm
  exact ⟨hconv_nn, hsum_R, htsum_R, hsum_C, htsum_C⟩

private lemma iterConvZ_laplace {d : ℕ} {p : ZLat d → ℝ} (hp0 : ∀ y, 0 ≤ p y) (ζ : CVec d)
    (hp : Summable (fun y : ZLat d => Real.exp (dotR (reVec ζ) (zToR y)) * p y)) :
    ∀ M : ℕ,
      (∀ x : ZLat d, 0 ≤ iterConvZ p M x) ∧
      Summable (fun x : ZLat d => Real.exp (dotR (reVec ζ) (zToR x)) * iterConvZ p M x) ∧
      (∑' x : ZLat d, Real.exp (dotR (reVec ζ) (zToR x)) * iterConvZ p M x) =
        (laplaceR p (reVec ζ)) ^ M ∧
      Summable (fun x : ZLat d => Complex.exp (dotC ζ (zToC x)) * (iterConvZ p M x : ℂ)) ∧
      laplaceC (iterConvZ p M) ζ = (laplaceC p ζ) ^ M
  | 0 => by
    refine ⟨fun x => by unfold iterConvZ; split_ifs <;> norm_num, ?_, ?_, ?_, ?_⟩
    · have heq : (fun x : ZLat d => Real.exp (dotR (reVec ζ) (zToR x)) * iterConvZ p 0 x) =
          fun x => if x = 0 then 1 else 0 := by
        funext x; unfold iterConvZ; split_ifs with hx
        · subst hx; simp [zToR, dotR]
        · simp
      rw [heq]; exact (hasSum_ite_eq 0 1).summable
    · have heq : (fun x : ZLat d => Real.exp (dotR (reVec ζ) (zToR x)) * iterConvZ p 0 x) =
          fun x => if x = 0 then 1 else 0 := by
        funext x; unfold iterConvZ; split_ifs with hx
        · subst hx; simp [zToR, dotR]
        · simp
      rw [heq, tsum_ite_eq, pow_zero]
    · have heq : (fun x : ZLat d => Complex.exp (dotC ζ (zToC x)) * (iterConvZ p 0 x : ℂ)) =
          fun x => if x = 0 then 1 else 0 := by
        funext x; unfold iterConvZ; split_ifs with hx
        · subst hx; simp [zToC, dotC]
        · simp
      rw [heq]; exact (hasSum_ite_eq 0 (1 : ℂ)).summable
    · unfold laplaceC
      have heq : (fun x : ZLat d => Complex.exp (dotC ζ (zToC x)) * (iterConvZ p 0 x : ℂ)) =
          fun x => if x = 0 then 1 else 0 := by
        funext x; unfold iterConvZ; split_ifs with hx
        · subst hx; simp [zToC, dotC]
        · simp
      rw [heq, tsum_ite_eq, pow_zero]
  | M + 1 => by
    obtain ⟨hnnM, hsumRM, htsumRM, _, htsumCM⟩ := iterConvZ_laplace hp0 ζ hp M
    obtain ⟨hnn1, hsumR1, htsumR1, hsumC1, htsumC1⟩ := convZ_laplace hnnM hp0 ζ hsumRM hp
    refine ⟨hnn1, hsumR1, ?_, hsumC1, ?_⟩
    · change (∑' x : ZLat d, Real.exp (dotR (reVec ζ) (zToR x)) * convZ (iterConvZ p M) p x) = _
      rw [htsumR1, htsumRM, pow_succ]; rfl
    · change laplaceC (convZ (iterConvZ p M) p) ζ = _
      rw [htsumC1, htsumCM, pow_succ]

/-- Mean and second-moment identities for `laplaceR p` at `0`. -/
private lemma laplaceR_moments_at_zero {d : ℕ} (hd : 2 ≤ d)
    {p : ZLat d → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hp0 : ∀ y, 0 ≤ p y) (hp_sum1 : (∑' y : ZLat d, p y) = 1)
    (hp_tail : ∀ y : ZLat d, p y ≤ C * Real.exp (-α * l2NormR (zToR y))) :
    (∀ η : RVec d, fderiv ℝ (laplaceR p) 0 η = dotR η (meanZ p)) ∧
    (∀ η : RVec d, covQuadZ p η ≤ laplaceR (fun y => p y * (dotR η (zToR y)) ^ 2) 0) := by
  have hw : ∀ y : ZLat d, |p y| ≤ C * Real.exp (-α * l2NormR (zToR y)) :=
    fun y => by rw [abs_of_nonneg (hp0 y)]; exact hp_tail y
  have h0_lt : l2NormR (0 : RVec d) < 3 * α / 4 := by rw [l2NormR_zero']; positivity
  have hm0 := summable_exp_neg_l2NormZ hd hα
  have hm1 := summable_pow_mul_exp_neg_l2NormZ hd 1 hα
  have hm2 := summable_pow_mul_exp_neg_l2NormZ hd 2 hα
  have hp_summable : Summable p :=
    Summable.of_nonneg_of_le hp0 hp_tail (hm0.mul_left C)
  constructor
  · intro η
    rw [(hasFDerivAt_laplaceR hd hα hw h0_lt).2 η, laplaceR_zero]
    unfold dotR meanZ
    have hcoord_sum : ∀ i : Fin d, Summable (fun y : ZLat d => η i * ((y i : ℝ) * p y)) := fun i => by
      refine Summable.of_norm_bounded ((hm1.mul_left C).mul_left |η i|) fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp0 y)]
      have hy : |(y i : ℝ)| ≤ l2NormR (zToR y) := coord_le_l2NormR (zToR y) i
      calc |η i| * (|(y i : ℝ)| * p y)
          ≤ |η i| * (l2NormR (zToR y) * (C * Real.exp (-α * l2NormR (zToR y)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hy (hp_tail y) (hp0 y) (l2NormR_nonneg' _)) (abs_nonneg _)
        _ = |η i| * (C * ((l2NormR (zToR y)) ^ 1 * Real.exp (-α * l2NormR (zToR y)))) := by
            simp only [pow_one]; ring
    calc ∑' y : ZLat d, p y * ∑ i : Fin d, η i * (zToR y) i
        = ∑' y : ZLat d, ∑ i : Fin d, η i * ((y i : ℝ) * p y) :=
          tsum_congr fun y => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [zToR]; ring
      _ = ∑ i : Fin d, ∑' y : ZLat d, η i * ((y i : ℝ) * p y) :=
          Summable.tsum_finsetSum fun i _ => hcoord_sum i
      _ = ∑ i : Fin d, η i * ∑' y : ZLat d, (y i : ℝ) * p y :=
          Finset.sum_congr rfl fun i _ => tsum_mul_left
  · intro η
    rw [laplaceR_zero]
    let X : ZLat d → ℝ := fun y => dotR η (zToR y)
    have hX1_sum : Summable (fun y : ZLat d => p y * X y) := by
      refine Summable.of_norm_bounded ((hm1.mul_left C).mul_left (l2NormR η)) fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 y)]
      calc p y * |X y|
          ≤ (C * Real.exp (-α * l2NormR (zToR y))) * (l2NormR η * l2NormR (zToR y)) :=
            mul_le_mul (hp_tail y) (abs_dotR_le _ _) (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
        _ = l2NormR η * (C * ((l2NormR (zToR y)) ^ 1 * Real.exp (-α * l2NormR (zToR y)))) := by
            simp only [pow_one]; ring
    have hX2_sum : Summable (fun y : ZLat d => p y * (X y) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun y => mul_nonneg (hp0 y) (sq_nonneg _)) (fun y => ?_)
        ((hm2.mul_left C).mul_left ((l2NormR η) ^ 2))
      have hsq : (X y) ^ 2 ≤ (l2NormR η) ^ 2 * (l2NormR (zToR y)) ^ 2 := by
        rw [← sq_abs (X y), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_dotR_le _ _) 2
      calc p y * (X y) ^ 2
          ≤ (C * Real.exp (-α * l2NormR (zToR y))) * ((l2NormR η) ^ 2 * (l2NormR (zToR y)) ^ 2) :=
            mul_le_mul (hp_tail y) hsq (sq_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
        _ = (l2NormR η) ^ 2 * (C * ((l2NormR (zToR y)) ^ 2 * Real.exp (-α * l2NormR (zToR y)))) := by ring
    let M₁ : ℝ := ∑' z : ZLat d, p z * X z
    let M₂ : ℝ := ∑' z : ZLat d, p z * (X z) ^ 2
    have hinner : ∀ y : ZLat d,
        (∑' z : ZLat d, p y * p z * (dotR η (zToR (y - z))) ^ 2) =
          (p y * (X y) ^ 2) + p y * M₂ - 2 * (p y * X y) * M₁ := fun y => by
      have hterm_eq : (fun z : ZLat d => p y * p z * (dotR η (zToR (y - z))) ^ 2) =
          fun z => ((p y * (X y) ^ 2) * p z + p y * (p z * (X z) ^ 2)) -
            (2 * (p y * X y)) * (p z * X z) := by
        funext z
        rw [zToR_sub, dotR_sub_right]
        dsimp [X]; ring
      rw [hterm_eq]
      have hs1' : HasSum (fun z : ZLat d => (p y * (X y) ^ 2) * p z) (p y * (X y) ^ 2) := by
        have := hp_summable.hasSum.mul_left (p y * (X y) ^ 2)
        rwa [hp_sum1, mul_one] at this
      have hs2 : HasSum (fun z : ZLat d => p y * (p z * (X z) ^ 2)) (p y * M₂) :=
        hX2_sum.hasSum.mul_left (p y)
      have hs3 : HasSum (fun z : ZLat d => (2 * (p y * X y)) * (p z * X z)) ((2 * (p y * X y)) * M₁) :=
        hX1_sum.hasSum.mul_left (2 * (p y * X y))
      exact ((hs1'.add hs2).sub hs3).tsum_eq.trans (by ring)
    have houter : covQuadZ p η = M₂ - M₁ ^ 2 := by
      unfold covQuadZ
      simp_rw [hinner]
      have ho1 : HasSum (fun y : ZLat d => p y * (X y) ^ 2) M₂ := hX2_sum.hasSum
      have ho2 : HasSum (fun y : ZLat d => p y * M₂) M₂ := by
        have := hp_summable.hasSum.mul_right M₂
        rwa [hp_sum1, one_mul] at this
      have ho3 : HasSum (fun y : ZLat d => 2 * (p y * X y) * M₁) (2 * M₁ * M₁) := by
        have := (hX1_sum.hasSum.mul_left 2).mul_right M₁
        simpa [M₁, mul_assoc] using this
      rw [((ho1.add ho2).sub ho3).tsum_eq]
      ring
    rw [houter]
    dsimp [M₂, X]
    nlinarith [sq_nonneg M₁]

/-- Absolute convergence of `G_hat` at a real point `ζ ∈ ℝ^d` forces `ζ ∈ polarBody d u`
whenever `u ∈ nonzeroFieldDomain` and `G_inf d u ≥ 0`. -/
private lemma mem_polarBody_of_G_hat_abs_conv_real {d : ℕ} (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) (hG_nn : ∀ z : ZLat d, 0 ≤ G_inf d u z)
    {ζ : RVec d} (hconv : G_hat_abs_conv d u (rToC ζ)) :
    ζ ∈ polarBody d u := by
  obtain ⟨hnn, hzero, _, _⟩ := ext.ott_thm12_tau_norm u hu
  intro x
  by_cases hx0 : x = 0
  · subst hx0; simp [dotR, (hzero 0).mpr rfl]
  have htau_pos : 0 < tau d u x :=
    lt_of_le_of_ne (hnn x) (fun h => hx0 ((hzero x).mp h.symm))
  obtain ⟨L, hL_tend⟩ := ext.ott_thm12_tau_exists u hu x
  have htau_tend : Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)))
      atTop (𝓝 (tau d u x)) := by
    have heq : tau d u x = L := hL_tend.limUnder_eq
    rwa [heq]
  have hsum_real : Summable (fun z : ZLat d => G_inf d u z * Real.exp (dotR ζ (zToR z))) := by
    refine hconv.congr fun z => ?_
    rw [norm_mul, norm_exp_dotC_zToC, reVec_rToC, Complex.norm_real,
      Real.norm_of_nonneg (hG_nn z)]
  let S : ℝ := max 1 (∑' z : ZLat d, G_inf d u z * Real.exp (dotR ζ (zToR z)))
  have hev_pos : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 0 < G_inf d u (floorVec n x) := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      htau_tend.eventually (Ioi_mem_nhds (half_lt_self htau_pos))] with n hn1 hgt
    refine ⟨hn1, ?_⟩
    by_contra hnot
    have h0 : G_inf d u (floorVec n x) = 0 :=
      le_antisymm (not_lt.mp hnot) (hG_nn _)
    rw [h0, Real.log_zero, mul_zero] at hgt
    exact lt_irrefl (0 : ℝ) ((half_pos htau_pos).trans hgt)
  have hfloor_tend : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * dotR ζ (zToR (floorVec n x)))
      atTop (𝓝 (dotR ζ x)) := by
    have hcoord : ∀ i : Fin d,
        Tendsto (fun n : ℕ => ζ i * ((1 / (n : ℝ)) * ((floorVec n x i : ℤ) : ℝ)))
          atTop (𝓝 (ζ i * x i)) := fun i => by
      refine tendsto_const_nhds.mul ?_
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨max N 1, fun n hn => ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnN : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast (le_trans (le_max_left _ _) hn))
      rw [Real.dist_eq]
      have hfl1 : ((floorVec n x i : ℤ) : ℝ) ≤ (n : ℝ) * x i := Int.floor_le _
      have hfl2 : (n : ℝ) * x i - 1 < ((floorVec n x i : ℤ) : ℝ) := Int.sub_one_lt_floor _
      have hdiff : |(1 / (n : ℝ)) * ((floorVec n x i : ℤ) : ℝ) - x i| ≤ 1 / (n : ℝ) := by
        have h1 : (1 / (n : ℝ)) * ((floorVec n x i : ℤ) : ℝ) - x i ≤ 0 := by
          have := (div_le_iff₀ hn_pos).mpr (by linarith : ((floorVec n x i : ℤ) : ℝ) ≤ x i * (n : ℝ))
          linarith [show (1 / (n : ℝ)) * ((floorVec n x i : ℤ) : ℝ) = ((floorVec n x i : ℤ) : ℝ) / (n : ℝ) by ring]
        have h2 : -(1 / (n : ℝ)) ≤ (1 / (n : ℝ)) * ((floorVec n x i : ℤ) : ℝ) - x i := by
          have : (x i * (n : ℝ) - 1) / (n : ℝ) ≤ ((floorVec n x i : ℤ) : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hn_pos.le
          have hsplit : (x i * (n : ℝ) - 1) / (n : ℝ) = x i - 1 / (n : ℝ) := by
            field_simp [hn_pos.ne']
          linarith [show (1 / (n : ℝ)) * ((floorVec n x i : ℤ) : ℝ) = ((floorVec n x i : ℤ) : ℝ) / (n : ℝ) by ring]
        exact abs_le.mpr ⟨h2, by linarith [div_pos one_pos hn_pos]⟩
      have h1n_lt : 1 / (n : ℝ) < ε :=
        (div_lt_iff₀ hn_pos).mpr ((div_lt_iff₀ hε).mp hnN |>.trans_eq (mul_comm _ _))
      exact lt_of_le_of_lt hdiff h1n_lt
    have hsum_tend := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (fun i _ => hcoord i)
    refine hsum_tend.congr fun n => ?_
    unfold dotR zToR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hrhs_tend : Tendsto
      (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)) +
        (1 / (n : ℝ)) * Real.log S)
      atTop (𝓝 (tau d u x)) := by
    have h0 : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * Real.log S) atTop (𝓝 (0 * Real.log S)) :=
      tendsto_one_div_atTop_nhds_zero_nat.mul tendsto_const_nhds
    simpa using htau_tend.add h0
  refine le_of_tendsto_of_tendsto hfloor_tend hrhs_tend ?_
  filter_upwards [hev_pos] with n ⟨hn1, hG_pos⟩
  have hle_S : G_inf d u (floorVec n x) * Real.exp (dotR ζ (zToR (floorVec n x))) ≤ S :=
    (hsum_real.le_tsum (floorVec n x) fun z _ =>
      mul_nonneg (hG_nn z) (Real.exp_pos _).le).trans (le_max_right _ _)
  have hlog := Real.log_le_log (mul_pos hG_pos (Real.exp_pos _)) hle_S
  rw [Real.log_mul hG_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (n : ℝ))
  linarith

/-! ### Section 5: Renewal Identity, Positive-Field Continuation, and Main Theorem -/

/-- Renewal Laplace identity and `G_hat_abs_conv` equivalence on `l2NormC (ξ - rToC t_u) ≤ r₁`. -/
private lemma renewal_G_hat_identity {d : ℕ} (hd : 2 ≤ d)
    {u : ℝ × ℝ} {t_u : RVec d} {C_star ν_star c_star q₀ m₁ : ℝ}
    (hC : 0 < C_star) (hν : 0 < ν_star) (hc : 0 < c_star) (hq₀ : 0 < q₀) (hm₁ : 0 < m₁)
    {ρL_u ρR_u p_u E_u : ZLat d → ℝ}
    (hnn : ∀ y : ZLat d, 0 ≤ ρL_u y ∧ 0 ≤ ρR_u y ∧ 0 ≤ p_u y)
    (hp_sum1 : (∑' y : ZLat d, p_u y) = 1)
    (hrenew : ∀ x : ZLat d,
      Real.exp (dotR t_u (zToR x)) * G_inf d u x =
        (∑' M : ℕ, convZ (convZ ρL_u ρR_u) (iterConvZ p_u M) x) + E_u x ∧
      0 ≤ E_u x ∧ E_u x ≤ C_star * Real.exp (-c_star * l2NormR (zToR x)))
    (htails : ∀ y : ZLat d,
      max (max (ρL_u y) (ρR_u y)) (p_u y) ≤ C_star * Real.exp (-ν_star * l2NormR (zToR y)))
    (hqL : q₀ ≤ ∑' y : ZLat d, ρL_u y)
    (hqR : 1 ≤ ∑' y : ZLat d, ρR_u y)
    (hm₁_dot : m₁ ≤ dotR t_u (meanZ p_u)) :
    let r₁ : ℝ := (1 / 2 : ℝ) * min ν_star c_star
    (∀ x : ZLat d, 0 ≤ G_inf d u x) ∧
    (∀ ξ : CVec d, l2NormC (ξ - rToC t_u) ≤ r₁ →
      (G_hat_abs_conv d u ξ ↔ laplaceR p_u (reVec ξ - t_u) < 1) ∧
      (laplaceR p_u (reVec ξ - t_u) < 1 →
        ‖laplaceC p_u (ξ - rToC t_u)‖ < 1 ∧
        G_hat d u ξ =
          (laplaceC ρL_u (ξ - rToC t_u) * laplaceC ρR_u (ξ - rToC t_u)) /
            (1 - laplaceC p_u (ξ - rToC t_u)) +
          laplaceC E_u (ξ - rToC t_u))) := by
  intro r₁
  have hr₁_pos : 0 < r₁ := mul_pos (by norm_num) (lt_min hν hc)
  have h2r₁_ν : 2 * r₁ ≤ ν_star := by dsimp [r₁]; linarith [min_le_left ν_star c_star]
  have h2r₁_c : 2 * r₁ ≤ c_star := by dsimp [r₁]; linarith [min_le_right ν_star c_star]
  let c_term : ℕ → ZLat d → ℝ := fun M x => convZ (convZ ρL_u ρR_u) (iterConvZ p_u M) x
  have hc_nn : ∀ M : ℕ, ∀ x : ZLat d, 0 ≤ c_term M x := fun M x => by
    have h1 : ∀ z, 0 ≤ convZ ρL_u ρR_u z := fun z =>
      tsum_nonneg fun y => mul_nonneg (hnn y).1 (hnn (z - y)).2.1
    have h2 : ∀ k : ℕ, ∀ z : ZLat d, 0 ≤ iterConvZ p_u k z := by
      intro k; induction k with
      | zero => intro z; unfold iterConvZ; split_ifs <;> norm_num
      | succ k ih => intro z; exact tsum_nonneg fun y => mul_nonneg (ih y) (hnn (z - y)).2.2
    exact tsum_nonneg fun y => mul_nonneg (h1 y) (h2 M (x - y))
  have hG_nn : ∀ x : ZLat d, 0 ≤ G_inf d u x := fun x => by
    have hpos : 0 < Real.exp (dotR t_u (zToR x)) := Real.exp_pos _
    have hprod_nn : 0 ≤ Real.exp (dotR t_u (zToR x)) * G_inf d u x := by
      rw [(hrenew x).1]
      exact add_nonneg (tsum_nonneg fun M => hc_nn M x) (hrenew x).2.1
    exact nonneg_of_mul_nonneg_right hprod_nn hpos
  -- Helper: exponential summability of ρL_u, ρR_u, p_u, E_u for any ζ with l2NormC ζ ≤ r₁
  have hexp_sum : ∀ ζ : CVec d, l2NormC ζ ≤ r₁ →
      Summable (fun y : ZLat d => Real.exp (dotR (reVec ζ) (zToR y)) * ρL_u y) ∧
      Summable (fun y : ZLat d => Real.exp (dotR (reVec ζ) (zToR y)) * ρR_u y) ∧
      Summable (fun y : ZLat d => Real.exp (dotR (reVec ζ) (zToR y)) * p_u y) ∧
      Summable (fun x : ZLat d => Real.exp (dotR (reVec ζ) (zToR x)) * E_u x) := fun ζ hζ => by
    have hmaj := (summable_exp_neg_l2NormZ hd hr₁_pos).mul_left C_star
    have hdot_le : ∀ y : ZLat d, dotR (reVec ζ) (zToR y) ≤ r₁ * l2NormR (zToR y) := fun y =>
      (le_abs_self _).trans ((abs_dotR_le _ _).trans
        (mul_le_mul_of_nonneg_right ((l2NormR_reVec_le ζ).trans hζ) (l2NormR_nonneg' _)))
    have hmk : ∀ (f : ZLat d → ℝ) (α : ℝ), (∀ y, 0 ≤ f y) → 2 * r₁ ≤ α →
        (∀ y, f y ≤ C_star * Real.exp (-α * l2NormR (zToR y))) →
        Summable (fun y : ZLat d => Real.exp (dotR (reVec ζ) (zToR y)) * f y) := by
      intro f α hf0 hα htail
      refine Summable.of_nonneg_of_le (fun y => mul_nonneg (Real.exp_pos _).le (hf0 y))
        (fun y => ?_) hmaj
      calc Real.exp (dotR (reVec ζ) (zToR y)) * f y
          ≤ Real.exp (r₁ * l2NormR (zToR y)) * (C_star * Real.exp (-α * l2NormR (zToR y))) :=
            mul_le_mul (Real.exp_le_exp.mpr (hdot_le y)) (htail y) (hf0 y) (Real.exp_pos _).le
        _ ≤ C_star * Real.exp (-r₁ * l2NormR (zToR y)) := by
            rw [mul_left_comm, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by nlinarith [l2NormR_nonneg' (zToR y)])) hC.le
    exact ⟨hmk ρL_u ν_star (fun y => (hnn y).1) h2r₁_ν
            (fun y => ((le_max_left _ _).trans (le_max_left _ _)).trans (htails y)),
           hmk ρR_u ν_star (fun y => (hnn y).2.1) h2r₁_ν
            (fun y => ((le_max_right _ _).trans (le_max_left _ _)).trans (htails y)),
           hmk p_u ν_star (fun y => (hnn y).2.2) h2r₁_ν
            (fun y => (le_max_right _ _).trans (htails y)),
           hmk E_u c_star (fun x => (hrenew x).2.1) h2r₁_c (fun x => (hrenew x).2.2)⟩
  -- Prove ∀ x, Summable (fun M : ℕ => c_term M x) by evaluating at ζ₀ = rToC ((-s₀) • t_u) where laplaceR p_u < 1
  have hc_summable_M : ∀ x : ZLat d, Summable (fun M : ℕ => c_term M x) := by
    have hp_tail : ∀ y : ZLat d, p_u y ≤ C_star * Real.exp (-ν_star * l2NormR (zToR y)) :=
      fun y => (le_max_right _ _).trans (htails y)
    have hp_abs : ∀ y : ZLat d, |p_u y| ≤ C_star * Real.exp (-ν_star * l2NormR (zToR y)) :=
      fun y => by rw [abs_of_nonneg (hnn y).2.2]; exact hp_tail y
    have h0_lt : l2NormR (0 : RVec d) < 3 * ν_star / 4 := by rw [l2NormR_zero']; positivity
    have hfd0 := (hasFDerivAt_laplaceR hd hν hp_abs h0_lt).1
    have hmean0 := (laplaceR_moments_at_zero hd hC.le hν (fun y => (hnn y).2.2) hp_sum1 hp_tail).1 t_u
    have hfd_val : fderiv ℝ (laplaceR p_u) 0 t_u = dotR t_u (meanZ p_u) := hmean0
    have hlin : HasDerivAt (fun s : ℝ => (-s) • t_u) (-t_u) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => -s) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
      simpa using h1.smul_const t_u
    have hφ_deriv : HasDerivAt (fun s : ℝ => laplaceR p_u ((-s) • t_u))
        (-(dotR t_u (meanZ p_u))) 0 := by
      have hfd0' : HasFDerivAt (laplaceR p_u) (fderiv ℝ (laplaceR p_u) 0) (-(0 : ℝ) • t_u) := by
        have h0_smul : (-(0 : ℝ)) • t_u = (0 : RVec d) := by simp
        rw [h0_smul]
        exact hfd0.differentiableAt.hasFDerivAt
      have hcomp := hfd0'.comp_hasDerivAt 0 hlin
      refine hcomp.congr_deriv ?_
      rw [map_neg, hfd_val]
    have hslope := hφ_deriv.tendsto_slope_zero_right
    have hneg_deriv : -(dotR t_u (meanZ p_u)) < 0 := by linarith
    have hev_lt := hslope.eventually (Iio_mem_nhds hneg_deriv)
    have hr_nhds : Set.Ioo (0 : ℝ) (r₁ / (l2NormR t_u + 1)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (div_pos hr₁_pos (by linarith [l2NormR_nonneg' t_u]))
    obtain ⟨s₀, hs₀_lt, hs₀_ioo⟩ := (hev_lt.and hr_nhds).exists
    have hs₀_pos : 0 < s₀ := hs₀_ioo.1
    have hφ_lt1 : laplaceR p_u ((-s₀) • t_u) < 1 := by
      dsimp at hs₀_lt
      simp only [zero_add, neg_zero, zero_smul, laplaceR_zero, hp_sum1] at hs₀_lt
      have hmul := mul_lt_mul_of_pos_left hs₀_lt hs₀_pos
      rw [← mul_assoc, mul_inv_cancel₀ hs₀_pos.ne', one_mul, mul_zero] at hmul
      linarith
    let ζ₀ : CVec d := rToC ((-s₀) • t_u)
    have hζ₀_le : l2NormC ζ₀ ≤ r₁ := by
      rw [l2NormC_rToC', l2NormR_smul, abs_neg, abs_of_pos hs₀_pos]
      have : s₀ < r₁ / (l2NormR t_u + 1) := hs₀_ioo.2
      have h1 : s₀ * (l2NormR t_u + 1) < r₁ := (lt_div_iff₀ (by linarith [l2NormR_nonneg' t_u])).mp this
      nlinarith [l2NormR_nonneg' t_u]
    obtain ⟨hsL₀, hsR₀, hsp₀, _⟩ := hexp_sum ζ₀ hζ₀_le
    obtain ⟨hconvLR_nn, hsLR₀, htsumLR₀, _, _⟩ :=
      convZ_laplace (fun y => (hnn y).1) (fun y => (hnn y).2.1) ζ₀ hsL₀ hsR₀
    have hH₀_nn : 0 ≤ laplaceR p_u (reVec ζ₀) :=
      tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hnn y).2.2
    have hH₀_lt : laplaceR p_u (reVec ζ₀) < 1 := by
      simpa [ζ₀, reVec_rToC] using hφ_lt1
    have hjoint₀ : Summable (fun q : ℕ × ZLat d =>
        Real.exp (dotR (reVec ζ₀) (zToR q.2)) * c_term q.1 q.2) := by
      rw [summable_prod_of_nonneg (fun q => mul_nonneg (Real.exp_pos _).le (hc_nn q.1 q.2))]
      refine ⟨fun M => ?_, ?_⟩
      · obtain ⟨hiter_nn, hs_iter, _, _, _⟩ := iterConvZ_laplace (fun y => (hnn y).2.2) ζ₀ hsp₀ M
        exact (convZ_laplace hconvLR_nn hiter_nn ζ₀ hsLR₀ hs_iter).2.1
      · refine ((summable_geometric_of_lt_one hH₀_nn hH₀_lt).mul_left
          (∑' y : ZLat d, Real.exp (dotR (reVec ζ₀) (zToR y)) * convZ ρL_u ρR_u y)).congr fun M => ?_
        obtain ⟨hiter_nn, hs_iter, htsum_iter, _, _⟩ :=
          iterConvZ_laplace (fun y => (hnn y).2.2) ζ₀ hsp₀ M
        rw [(convZ_laplace hconvLR_nn hiter_nn ζ₀ hsLR₀ hs_iter).2.2.1, htsum_iter]
    intro x
    have hswap0 : Summable (fun q : ZLat d × ℕ =>
        Real.exp (dotR (reVec ζ₀) (zToR q.1)) * c_term q.2 q.1) :=
      (Equiv.prodComm (ZLat d) ℕ).summable_iff.mpr hjoint₀
    have hswap := hswap0.prod_factor x
    have hw_pos : 0 < Real.exp (dotR (reVec ζ₀) (zToR x)) := Real.exp_pos _
    refine (hswap.mul_left (Real.exp (dotR (reVec ζ₀) (zToR x)))⁻¹).congr fun M => ?_
    dsimp; rw [← mul_assoc, inv_mul_cancel₀ hw_pos.ne', one_mul]
  refine ⟨hG_nn, fun ξ hξ => ?_⟩
  let ζ : CVec d := ξ - rToC t_u
  have hre_ζ : reVec ζ = reVec ξ - t_u := by
    dsimp [ζ]; rw [reVec_sub, reVec_rToC]
  obtain ⟨hsL, hsR, hsp, hsE⟩ := hexp_sum ζ hξ
  obtain ⟨hconvLR_nn, hsLR, htsumLR, _, hlapC_LR⟩ :=
    convZ_laplace (fun y => (hnn y).1) (fun y => (hnn y).2.1) ζ hsL hsR
  -- Strict positivity of A_re = ∑' y, exp(reVec ζ · y) * convZ ρL_u ρR_u y
  have hL_pos : 0 < ∑' y : ZLat d, Real.exp (dotR (reVec ζ) (zToR y)) * ρL_u y := by
    have hex_y : ∃ y₀ : ZLat d, 0 < ρL_u y₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∀ y, ρL_u y = 0 := fun y => le_antisymm (hall y) (hnn y).1
      simp [h0] at hqL
      linarith
    obtain ⟨y₀, hy₀⟩ := hex_y
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hy₀)
      (hsL.le_tsum y₀ fun y _ => mul_nonneg (Real.exp_pos _).le (hnn y).1)
  have hR_pos : 0 < ∑' y : ZLat d, Real.exp (dotR (reVec ζ) (zToR y)) * ρR_u y := by
    have hex_y : ∃ y₀ : ZLat d, 0 < ρR_u y₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∀ y, ρR_u y = 0 := fun y => le_antisymm (hall y) (hnn y).2.1
      simp [h0] at hqR
      linarith
    obtain ⟨y₀, hy₀⟩ := hex_y
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hy₀)
      (hsR.le_tsum y₀ fun y _ => mul_nonneg (Real.exp_pos _).le (hnn y).2.1)
  let A_re : ℝ := ∑' y : ZLat d, Real.exp (dotR (reVec ζ) (zToR y)) * convZ ρL_u ρR_u y
  have hA_re_pos : 0 < A_re := by dsimp [A_re]; rw [htsumLR]; exact mul_pos hL_pos hR_pos
  let H_re : ℝ := laplaceR p_u (reVec ζ)
  have hH_re_nn : 0 ≤ H_re := tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hnn y).2.2
  have hcM_ident : ∀ M : ℕ,
      Summable (fun x : ZLat d => Real.exp (dotR (reVec ζ) (zToR x)) * c_term M x) ∧
      (∑' x : ZLat d, Real.exp (dotR (reVec ζ) (zToR x)) * c_term M x) = A_re * H_re ^ M ∧
      Summable (fun x : ZLat d => Complex.exp (dotC ζ (zToC x)) * (c_term M x : ℂ)) ∧
      laplaceC (c_term M) ζ = (laplaceC ρL_u ζ * laplaceC ρR_u ζ) * (laplaceC p_u ζ) ^ M := fun M => by
    obtain ⟨hiter_nn, hs_iter, htsum_iter, _, hlapC_iter⟩ :=
      iterConvZ_laplace (fun y => (hnn y).2.2) ζ hsp M
    obtain ⟨_, hs_cR, htsum_cR, hs_cC, hlapC_c⟩ :=
      convZ_laplace hconvLR_nn hiter_nn ζ hsLR hs_iter
    refine ⟨hs_cR, ?_, hs_cC, ?_⟩
    · rw [htsum_cR, htsum_iter]
    · rw [hlapC_c, hlapC_LR, hlapC_iter]
  have hw_G_eq : ∀ x : ZLat d,
      ‖(G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x))‖ =
        Real.exp (dotR (reVec ζ) (zToR x)) * ((∑' M : ℕ, c_term M x) + E_u x) := fun x => by
    rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_of_nonneg (hG_nn x),
      ← (hrenew x).1, ← mul_assoc, ← Real.exp_add]
    have hdot : dotR (reVec ζ) (zToR x) + dotR t_u (zToR x) = dotR (reVec ξ) (zToR x) := by
      rw [hre_ζ]; unfold dotR; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp; ring
    rw [hdot, mul_comm]
  have hH_lt_imp : H_re < 1 →
      G_hat_abs_conv d u ξ ∧
      ‖laplaceC p_u ζ‖ < 1 ∧
      G_hat d u ξ =
        (laplaceC ρL_u ζ * laplaceC ρR_u ζ) / (1 - laplaceC p_u ζ) + laplaceC E_u ζ := by
    intro hH_lt
    have hnorm_p_lt : ‖laplaceC p_u ζ‖ < 1 := by
      have hnorm_p_sum : Summable (fun y : ZLat d => ‖Complex.exp (dotC ζ (zToC y)) * (p_u y : ℂ)‖) := by
        refine hsp.congr fun y => ?_
        rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_of_nonneg (hnn y).2.2]
      calc ‖laplaceC p_u ζ‖
          ≤ ∑' y : ZLat d, ‖Complex.exp (dotC ζ (zToC y)) * (p_u y : ℂ)‖ :=
            norm_tsum_le_tsum_norm hnorm_p_sum
        _ = H_re := tsum_congr fun y => by
            rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_of_nonneg (hnn y).2.2]
        _ < 1 := hH_lt
    have hjoint_R : Summable (fun q : ℕ × ZLat d =>
        Real.exp (dotR (reVec ζ) (zToR q.2)) * c_term q.1 q.2) := by
      rw [summable_prod_of_nonneg (fun q => mul_nonneg (Real.exp_pos _).le (hc_nn q.1 q.2))]
      refine ⟨fun M => (hcM_ident M).1, ?_⟩
      refine ((summable_geometric_of_lt_one hH_re_nn hH_lt).mul_left A_re).congr fun M =>
        (hcM_ident M).2.1.symm
    have hswap_R : Summable (fun q : ZLat d × ℕ =>
        Real.exp (dotR (reVec ζ) (zToR q.1)) * c_term q.2 q.1) :=
      (Equiv.prodComm (ZLat d) ℕ).summable_iff.mpr hjoint_R
    have hsum_cR : Summable (fun x : ZLat d =>
        Real.exp (dotR (reVec ζ) (zToR x)) * ∑' M : ℕ, c_term M x) :=
      hswap_R.prod.congr fun x => by dsimp; exact tsum_mul_left
    have habs_conv : G_hat_abs_conv d u ξ := by
      unfold G_hat_abs_conv
      refine (hsum_cR.add hsE).congr fun x => ?_
      rw [hw_G_eq x, mul_add]
    -- Complex Fubini for G_hat
    have hjoint_C_norm : Summable (fun q : ℕ × ZLat d =>
        ‖Complex.exp (dotC ζ (zToC q.2)) * (c_term q.1 q.2 : ℂ)‖) := by
      refine hjoint_R.congr fun ⟨M, x⟩ => ?_
      rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_of_nonneg (hc_nn M x)]
    have hjoint_C : Summable (fun q : ℕ × ZLat d =>
        Complex.exp (dotC ζ (zToC q.2)) * (c_term q.1 q.2 : ℂ)) :=
      Summable.of_norm hjoint_C_norm
    have hswap_C : Summable (fun q : ZLat d × ℕ =>
        Complex.exp (dotC ζ (zToC q.1)) * (c_term q.2 q.1 : ℂ)) :=
      (Equiv.prodComm (ZLat d) ℕ).summable_iff.mpr hjoint_C
    have hsE_C : Summable (fun x : ZLat d => Complex.exp (dotC ζ (zToC x)) * (E_u x : ℂ)) := by
      refine Summable.of_norm_bounded hsE fun x => ?_
      rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_of_nonneg (hrenew x).2.1]
    have hG_term_C : ∀ x : ZLat d,
        (G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x)) =
          (∑' M : ℕ, Complex.exp (dotC ζ (zToC x)) * (c_term M x : ℂ)) +
          Complex.exp (dotC ζ (zToC x)) * (E_u x : ℂ) := fun x => by
      have hexp_split : Complex.exp (dotC ξ (zToC x)) =
          Complex.exp (dotC ζ (zToC x)) * (Real.exp (dotR t_u (zToR x)) : ℂ) := by
        rw [Complex.ofReal_exp, ← dotC_rToC_zToC, ← Complex.exp_add]
        congr 1; dsimp [ζ]; rw [dotC_sub_left, sub_add_cancel]
      rw [hexp_split]
      have h1 : (G_inf d u x : ℂ) * (Complex.exp (dotC ζ (zToC x)) * (Real.exp (dotR t_u (zToR x)) : ℂ)) =
          Complex.exp (dotC ζ (zToC x)) * ((Real.exp (dotR t_u (zToR x)) * G_inf d u x : ℝ) : ℂ) := by
        push_cast; ring
      rw [h1, (hrenew x).1, Complex.ofReal_add, mul_add, Complex.ofReal_tsum, ← tsum_mul_left]
    have hG_eq : G_hat d u ξ =
        (laplaceC ρL_u ζ * laplaceC ρR_u ζ) / (1 - laplaceC p_u ζ) + laplaceC E_u ζ := by
      unfold G_hat
      simp_rw [hG_term_C]
      rw [hswap_C.prod.tsum_add hsE_C]
      congr 1
      have hcomm : (∑' x : ZLat d, ∑' M : ℕ, Complex.exp (dotC ζ (zToC x)) * (c_term M x : ℂ)) =
          ∑' M : ℕ, ∑' x : ZLat d, Complex.exp (dotC ζ (zToC x)) * (c_term M x : ℂ) :=
        hjoint_C.tsum_comm
      rw [hcomm]
      have hinner_eq : ∀ M : ℕ,
          (∑' x : ZLat d, Complex.exp (dotC ζ (zToC x)) * (c_term M x : ℂ)) =
            (laplaceC ρL_u ζ * laplaceC ρR_u ζ) * (laplaceC p_u ζ) ^ M :=
        fun M => (hcM_ident M).2.2.2
      simp_rw [hinner_eq]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm_p_lt, div_eq_mul_inv]
    exact ⟨habs_conv, hnorm_p_lt, hG_eq⟩
  refine ⟨⟨?_, fun hlt => (hH_lt_imp (by simpa [H_re, hre_ζ] using hlt)).1⟩,
    fun hlt => ⟨(hH_lt_imp (by simpa [H_re, hre_ζ] using hlt)).2.1,
      (hH_lt_imp (by simpa [H_re, hre_ζ] using hlt)).2.2⟩⟩
  -- G_hat_abs_conv → H_re < 1
  intro habs
  rw [← hre_ζ]
  change H_re < 1
  by_contra hge1
  have h1_le : 1 ≤ H_re := not_lt.mp hge1
  let S_G : ℝ := ∑' x : ZLat d, ‖(G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x))‖
  obtain ⟨N, hN⟩ := exists_nat_gt (S_G / A_re)
  have hSG_lt : S_G < (N : ℝ) * A_re := (div_lt_iff₀ hA_re_pos).mp hN
  have hN_le : (N : ℝ) * A_re ≤ S_G := by
    have hpow1 : ∀ M : ℕ, A_re ≤ A_re * H_re ^ M := fun M => by
      have : 1 ≤ H_re ^ M := one_le_pow₀ h1_le
      nlinarith
    calc (N : ℝ) * A_re
        = ∑ _M ∈ Finset.range N, A_re := by simp
      _ ≤ ∑ M ∈ Finset.range N, A_re * H_re ^ M :=
          Finset.sum_le_sum fun M _ => hpow1 M
      _ = ∑ M ∈ Finset.range N, ∑' x : ZLat d, Real.exp (dotR (reVec ζ) (zToR x)) * c_term M x :=
          Finset.sum_congr rfl fun M _ => (hcM_ident M).2.1.symm
      _ = ∑' x : ZLat d, ∑ M ∈ Finset.range N, Real.exp (dotR (reVec ζ) (zToR x)) * c_term M x :=
          (Summable.tsum_finsetSum fun M _ => (hcM_ident M).1).symm
      _ ≤ S_G := by
          have hfin_le : ∀ x : ZLat d,
              (∑ M ∈ Finset.range N, Real.exp (dotR (reVec ζ) (zToR x)) * c_term M x) ≤
                ‖(G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x))‖ := fun x => by
            rw [← Finset.mul_sum, hw_G_eq x]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact ((hc_summable_M x).sum_le_tsum (Finset.range N) fun M _ => hc_nn M x).trans
              (le_add_of_nonneg_right (hrenew x).2.1)
          have hfin_sum : Summable (fun x : ZLat d =>
              ∑ M ∈ Finset.range N, Real.exp (dotR (reVec ζ) (zToR x)) * c_term M x) :=
            Summable.of_nonneg_of_le
              (fun x => Finset.sum_nonneg fun M _ => mul_nonneg (Real.exp_pos _).le (hc_nn M x))
              hfin_le habs
          exact hfin_sum.tsum_le_tsum hfin_le habs
  linarith

/-- Uniform positive lower bound on `G_inf d u 0` near `u₀ ∈ posFieldDomain` via Lemma 3.2. -/
private lemma exists_G_inf_zero_lower_bound {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ posFieldDomain) :
    ∃ (r_G0 q_seg : ℝ), 0 < r_G0 ∧ 0 < q_seg ∧
      ∀ u : ℝ × ℝ, paramDist u u₀ < r_G0 → q_seg ≤ G_inf d u 0 := by
  let β_min : ℝ := u₀.1 / 2
  let β_max : ℝ := u₀.1 + u₀.1 / 2
  let h_min : ℝ := u₀.2 / 2
  let h_max : ℝ := u₀.2 + u₀.2 / 2
  have hβ0 : 0 < β_min := half_pos hu₀.1
  have hβ : β_min ≤ β_max := by dsimp [β_min, β_max]; linarith [hu₀.1]
  have hh0 : 0 < h_min := half_pos hu₀.2
  have hh : h_min ≤ h_max := by dsimp [h_min, h_max]; linarith [hu₀.2]
  obtain ⟨L, hL_nn, hq_part, hG_part, hcomp_part⟩ :=
    lemma_3_2_cluster_comparison hd ext hβ0 hβ hh0 hh
  let r_G0 : ℝ := min (u₀.1 / 2) (u₀.2 / 2)
  have hr_G0 : 0 < r_G0 := lt_min hβ0 hh0
  let Q : Set (ℝ × ℝ) := {u | β_min ≤ u.1 ∧ u.1 ≤ β_max ∧ h_min ≤ u.2 ∧ u.2 ≤ h_max}
  have hu₀_Q : u₀ ∈ Q := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [β_min, β_max, h_min, h_max] <;> linarith [hu₀.1, hu₀.2]
  have hball_Q : ∀ u : ℝ × ℝ, paramDist u u₀ < r_G0 → u ∈ Q := fun u hu => by
    have h1 : |u.1 - u₀.1| < u₀.1 / 2 :=
      lt_of_le_of_lt (abs_fst_sub_le_paramDist u u₀) (lt_of_lt_of_le hu (min_le_left _ _))
    have h2 : |u.2 - u₀.2| < u₀.2 / 2 :=
      lt_of_le_of_lt (abs_snd_sub_le_paramDist u u₀) (lt_of_lt_of_le hu (min_le_right _ _))
    rw [abs_lt] at h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [β_min, β_max, h_min, h_max] <;> linarith
  -- Construct singleton cluster C₀ = ({0}, ∅)
  let C₀ : SpatialCluster d :=
    { verts := {(0 : ZLat d)}
      edges := ∅
      verts_nonempty := Finset.singleton_nonempty 0
      edges_valid := fun _ he => absurd he (Finset.notMem_empty _)
      connected := fun x hx y hy =>
        ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) ▸
          Relation.ReflTransGen.refl }
  have hep_nn : ∀ (β : ℝ), 0 < β → ∀ k : Fin 3, 0 ≤ edgeParityWeight β k := by
    intro β hβpos k
    fin_cases k
    · change (0 : ℝ) ≤ 1; norm_num
    · change (0 : ℝ) ≤ Real.sinh β
      rw [Real.sinh_eq]
      have h1 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : 1 ≤ Real.exp β := Real.one_le_exp hβpos.le
      linarith
    · change (0 : ℝ) ≤ Real.cosh β - 1
      linarith [Real.one_le_cosh β]
  have hw_nn : ∀ u ∈ Q, ∀ C : SpatialCluster d, 0 ≤ w_cluster d u C 0 := fun u hu C => by
    have hu1_pos : 0 < u.1 := lt_of_lt_of_le hβ0 hu.1
    unfold w_cluster
    refine mul_nonneg ?_ (hq_part C.verts u hu).2.1.le
    classical
    unfold a_cluster
    by_cases h0mem : (0 : ZLat d) ∈ C.verts ∧ (0 : ZLat d) ∈ C.verts
    · rw [ite_eq_left h0mem]
      refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
      by_cases hcond : paritySources C n = ∅ ∧
          paritySources C m = (if (0 : ZLat d) = 0 then ∅ else {0, 0}) ∧
          (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0)
      · rw [ite_eq_left hcond]
        exact Finset.prod_nonneg fun e _ =>
          mul_nonneg (hep_nn u.1 hu1_pos (n e)) (hep_nn u.1 hu1_pos (m e))
      · rw [ite_eq_right hcond]
    · rw [ite_eq_right h0mem]
  have ha_C₀_ge : 1 ≤ a_cluster d u₀.1 C₀ 0 := by
    classical
    unfold a_cluster
    have h0mem : (0 : ZLat d) ∈ C₀.verts ∧ (0 : ZLat d) ∈ C₀.verts := by simp [C₀]
    rw [ite_eq_left h0mem]
    let f0 : C₀.edges → Fin 3 := fun e => (Finset.notMem_empty e.1 e.2).elim
    have hinner_nn : ∀ n m : C₀.edges → Fin 3,
        0 ≤ (if paritySources C₀ n = ∅ ∧
                paritySources C₀ m = (if (0 : ZLat d) = 0 then ∅ else {0, 0}) ∧
                (∀ e : C₀.edges, n e ≠ 0 ∨ m e ≠ 0) then
               ∏ e : C₀.edges, edgeParityWeight u₀.1 (n e) * edgeParityWeight u₀.1 (m e)
             else 0) := fun n m => by
      by_cases hcond : paritySources C₀ n = ∅ ∧
          paritySources C₀ m = (if (0 : ZLat d) = 0 then ∅ else {0, 0}) ∧
          (∀ e : C₀.edges, n e ≠ 0 ∨ m e ≠ 0)
      · rw [ite_eq_left hcond]
        exact Finset.prod_nonneg fun e _ =>
          mul_nonneg (hep_nn u₀.1 hu₀.1 (n e)) (hep_nn u₀.1 hu₀.1 (m e))
      · rw [ite_eq_right hcond]
    have hle1 := Finset.single_le_sum
      (f := fun n : C₀.edges → Fin 3 => ∑ m : C₀.edges → Fin 3,
        if paritySources C₀ n = ∅ ∧
           paritySources C₀ m = (if (0 : ZLat d) = 0 then ∅ else {0, 0}) ∧
           (∀ e : C₀.edges, n e ≠ 0 ∨ m e ≠ 0) then
          ∏ e : C₀.edges, edgeParityWeight u₀.1 (n e) * edgeParityWeight u₀.1 (m e)
        else 0)
      (fun n _ => Finset.sum_nonneg fun m _ => hinner_nn n m)
      (Finset.mem_univ f0)
    have hle2 := Finset.single_le_sum
      (f := fun m : C₀.edges → Fin 3 =>
        if paritySources C₀ f0 = ∅ ∧
           paritySources C₀ m = (if (0 : ZLat d) = 0 then ∅ else {0, 0}) ∧
           (∀ e : C₀.edges, f0 e ≠ 0 ∨ m e ≠ 0) then
          ∏ e : C₀.edges, edgeParityWeight u₀.1 (f0 e) * edgeParityWeight u₀.1 (m e)
        else 0)
      (fun m _ => hinner_nn f0 m)
      (Finset.mem_univ f0)
    have hps_empty : paritySources C₀ f0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rw [paritySources, Finset.mem_filter] at hv
      unfold hasOddDegree at hv
      have hempty_e : (Finset.univ.filter (fun e : C₀.edges => v ∈ e.1 ∧ f0 e = 1)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e _; exact Finset.notMem_empty e.1 e.2
      rw [hempty_e, Finset.card_empty] at hv
      exact Nat.not_odd_zero hv.2
    have hcond : paritySources C₀ f0 = ∅ ∧
        paritySources C₀ f0 = (if (0 : ZLat d) = 0 then ∅ else {0, 0}) ∧
        (∀ e : C₀.edges, f0 e ≠ 0 ∨ f0 e ≠ 0) :=
      ⟨hps_empty, by simp [hps_empty], fun e => (Finset.notMem_empty e.1 e.2).elim⟩
    have hprod_one : (∏ e : C₀.edges, edgeParityWeight u₀.1 (f0 e) * edgeParityWeight u₀.1 (f0 e)) = 1 :=
      Finset.prod_eq_one fun e _ => (Finset.notMem_empty e.1 e.2).elim
    rw [ite_eq_left hcond, hprod_one] at hle2
    exact hle2.trans hle1
  have hq0_pos : 0 < q_inf d u₀ C₀.verts := (hq_part C₀.verts u₀ hu₀_Q).2.1
  have hw0_ge : q_inf d u₀ C₀.verts ≤ w_cluster d u₀ C₀ 0 := by
    unfold w_cluster
    nlinarith
  let q_seg : ℝ := Real.exp (-L * r_G0) * q_inf d u₀ C₀.verts
  refine ⟨r_G0, q_seg, hr_G0, mul_pos (Real.exp_pos _) hq0_pos, fun u hu => ?_⟩
  have hu_Q : u ∈ Q := hball_Q u hu
  have hG_ge_w : w_cluster d u C₀ 0 ≤ G_inf d u 0 :=
    (hG_part u hu_Q 0).1.summable.le_tsum C₀ (fun C _ => hw_nn u hu_Q C)
      |>.trans_eq (hG_part u hu_Q 0).1.tsum_eq
  have hw_comp := (hcomp_part u hu_Q u₀ hu₀_Q 0 C₀ (by simp [C₀]) (by simp [C₀])).1
  have hcard1 : (C₀.verts.card : ℝ) = 1 := by simp [C₀]
  rw [hcard1, mul_one] at hw_comp
  have hexp_le : Real.exp (-L * r_G0) ≤ Real.exp (-L * paramDist u u₀) :=
    Real.exp_le_exp.mpr (by nlinarith [hu.le])
  calc q_seg
      = Real.exp (-L * r_G0) * q_inf d u₀ C₀.verts := rfl
    _ ≤ Real.exp (-L * paramDist u u₀) * w_cluster d u₀ C₀ 0 :=
        mul_le_mul hexp_le hw0_ge hq0_pos.le (Real.exp_pos _).le
    _ ≤ w_cluster d u C₀ 0 := hw_comp
    _ ≤ G_inf d u 0 := hG_ge_w

set_option maxHeartbeats 800000 in
/-- Proposition 3.5 in the positive-field domain `u₀ ∈ posFieldDomain`. -/
private lemma prop_3_5_pos {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ posFieldDomain)
    {ξ₀ : RVec d} (hξ₀ : ξ₀ ∈ frontier (polarBody d u₀)) :
    ∃ (I : Set (ℝ × ℝ)) (D : Set (CVec d)) (M : ℝ) (F : (ℝ × ℝ) → CVec d → ℂ),
      IsOpen I ∧ u₀ ∈ I ∧ I ⊆ nonzeroFieldDomain ∧
      IsOpen D ∧ IsConnected D ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → rToC (t • ξ₀) ∈ D) ∧
      0 ≤ M ∧
      HasPropertyR1 d I D M F ∧
      HasPropertyR2 d u₀ ξ₀ I D F := by
  have hu₀_nz : u₀ ∈ nonzeroFieldDomain := ⟨hu₀.1, hu₀.2.ne'⟩
  obtain ⟨ht_u0, hξ₀_norm_pos, ht_cont⟩ := continuousAt_rescaledBoundaryPt hd ext hu₀_nz hξ₀
  -- Step 1: Apply Proposition 3.4
  obtain ⟨δ, c_star, ν_star, C_star, q₀, m₀, m₁, c_curv,
    ρL, ρR, p, E,
    hδ, hc_star, hν_star, hC_star, hq₀, hm₀, hm₁, hc_curv,
    hI₀_pos, hprop34⟩ := prop_3_4_uniform_renewal hd ext hu₀ hξ₀
  let I₀ : Set (ℝ × ℝ) := {u | paramDist u u₀ ≤ δ}
  let t_pt : (ℝ × ℝ) → RVec d := fun u => rescaledBoundaryPt d u ξ₀
  let r₁ : ℝ := (1 / 2 : ℝ) * min ν_star c_star
  have hr₁_pos : 0 < r₁ := mul_pos (by norm_num) (lt_min hν_star hc_star)
  let α : ℝ := 2 * r₁
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_le_ν : α ≤ ν_star := by dsimp [α, r₁]; linarith [min_le_left ν_star c_star]
  have hα_le_c : α ≤ c_star := by dsimp [α, r₁]; linarith [min_le_right ν_star c_star]
  -- Uniform exponential tail with exponent α = 2 * r₁ for ρL u, ρR u, p u, E u (u ∈ I₀)
  have htail_α : ∀ u ∈ I₀,
      (∀ y : ZLat d, |ρL u y| ≤ C_star * Real.exp (-α * l2NormR (zToR y))) ∧
      (∀ y : ZLat d, |ρR u y| ≤ C_star * Real.exp (-α * l2NormR (zToR y))) ∧
      (∀ y : ZLat d, |p u y| ≤ C_star * Real.exp (-α * l2NormR (zToR y))) ∧
      (∀ x : ZLat d, |E u x| ≤ C_star * Real.exp (-α * l2NormR (zToR x))) := fun u hu => by
    obtain ⟨hnn, _, hren, htails, _⟩ := hprop34 u hu
    have hexp_ν : ∀ y : ZLat d, Real.exp (-ν_star * l2NormR (zToR y)) ≤ Real.exp (-α * l2NormR (zToR y)) :=
      fun y => Real.exp_le_exp.mpr (by nlinarith [l2NormR_nonneg' (zToR y)])
    have hexp_c : ∀ x : ZLat d, Real.exp (-c_star * l2NormR (zToR x)) ≤ Real.exp (-α * l2NormR (zToR x)) :=
      fun x => Real.exp_le_exp.mpr (by nlinarith [l2NormR_nonneg' (zToR x)])
    refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun x => ?_⟩
    · rw [abs_of_nonneg (hnn y).1]
      exact (((le_max_left _ _).trans (le_max_left _ _)).trans (htails y)).trans
        (mul_le_mul_of_nonneg_left (hexp_ν y) hC_star.le)
    · rw [abs_of_nonneg (hnn y).2.1]
      exact (((le_max_right _ _).trans (le_max_left _ _)).trans (htails y)).trans
        (mul_le_mul_of_nonneg_left (hexp_ν y) hC_star.le)
    · rw [abs_of_nonneg (hnn y).2.2]
      exact ((le_max_right _ _).trans (htails y)).trans
        (mul_le_mul_of_nonneg_left (hexp_ν y) hC_star.le)
    · rw [abs_of_nonneg (hren x).2.1]
      exact ((hren x).2.2).trans (mul_le_mul_of_nonneg_left (hexp_c x) hC_star.le)
  -- Uniform series constants at radius α / 2 = r₁
  let S₀ : ℝ := C_star * ∑' y : ZLat d, Real.exp (-(α / 2) * l2NormR (zToR y))
  let S₁ : ℝ := C_star * ∑' y : ZLat d, l2NormR (zToR y) * Real.exp (-(α / 2) * l2NormR (zToR y))
  let S₂ : ℝ := C_star * ∑' y : ZLat d, (l2NormR (zToR y)) ^ 2 * Real.exp (-(α / 2) * l2NormR (zToR y))
  have hS₀_nn : 0 ≤ S₀ := mul_nonneg hC_star.le (tsum_nonneg fun _ => (Real.exp_pos _).le)
  have hS₁_nn : 0 ≤ S₁ := mul_nonneg hC_star.le
    (tsum_nonneg fun _ => mul_nonneg (l2NormR_nonneg' _) (Real.exp_pos _).le)
  have hS₂_nn : 0 ≤ S₂ := mul_nonneg hC_star.le
    (tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  -- Define H u, A u, B u, D_den u, and F_local u
  let H_fn : (ℝ × ℝ) → CVec d → ℂ := fun u ξ => laplaceC (p u) (ξ - rToC (t_pt u))
  let A_fn : (ℝ × ℝ) → CVec d → ℂ := fun u ξ =>
    laplaceC (ρL u) (ξ - rToC (t_pt u)) * laplaceC (ρR u) (ξ - rToC (t_pt u))
  let B_fn : (ℝ × ℝ) → CVec d → ℂ := fun u ξ => laplaceC (E u) (ξ - rToC (t_pt u))
  let D_den : (ℝ × ℝ) → CVec d → ℂ := fun u ξ => A_fn u ξ + B_fn u ξ * (1 - H_fn u ξ)
  let F_local : (ℝ × ℝ) → CVec d → ℂ := fun u ξ => (1 - H_fn u ξ) / D_den u ξ
  -- Uniform Lipschitz constant for D_den around ζ = 0 (ξ = rToC t_u)
  let L_den : ℝ := 3 * S₀ * S₁ + 1
  have hL_den_pos : 0 < L_den := by dsimp [L_den]; positivity
  let r_den : ℝ := min (r₁ / 2) (min (q₀ / (2 * L_den)) (m₀ / (2 * (S₂ + 1))))
  have hr_den_pos : 0 < r_den :=
    lt_min (half_pos hr₁_pos) (lt_min (div_pos hq₀ (by positivity)) (div_pos hm₀ (by positivity)))
  let r' : ℝ := min (r_den / 2) ((1 / 2 : ℝ) * l2NormR ξ₀)
  have hr'_pos : 0 < r' := lt_min (half_pos hr_den_pos) (mul_pos (by norm_num) hξ₀_norm_pos)
  have h2r'_le_rden : 2 * r' ≤ r_den := by dsimp [r']; linarith [min_le_left (r_den / 2) ((1 / 2 : ℝ) * l2NormR ξ₀)]
  have hrden_le_r1_2 : r_den ≤ r₁ / 2 := min_le_left _ _
  -- Key properties on l2NormC (ξ - rToC (t_pt u)) ≤ r_den for u ∈ I₀
  have hD_den_lb : ∀ u ∈ I₀, ∀ ξ : CVec d, l2NormC (ξ - rToC (t_pt u)) ≤ r_den →
      q₀ / 2 ≤ ‖D_den u ξ‖ ∧ ‖1 - H_fn u ξ‖ ≤ 1 + S₀ := fun u hu ξ hξ_den => by
    let ζ : CVec d := ξ - rToC (t_pt u)
    have hζ_le : l2NormC ζ ≤ α / 2 := by
      have : α / 2 = r₁ := by dsimp [α]; ring
      rw [this]; exact hξ_den.trans (hrden_le_r1_2.trans (half_le_self hr₁_pos.le))
    obtain ⟨hwL, hwR, hwp, hwE⟩ := htail_α u hu
    obtain ⟨_, hbdL, hlipL⟩ := laplaceC_bounds_and_holo hd hα_pos hwL
    obtain ⟨_, hbdR, hlipR⟩ := laplaceC_bounds_and_holo hd hα_pos hwR
    obtain ⟨_, hbdp, hlipp⟩ := laplaceC_bounds_and_holo hd hα_pos hwp
    obtain ⟨_, hbdE, _⟩ := laplaceC_bounds_and_holo hd hα_pos hwE
    obtain ⟨_, hp_sum1, _, _, hqL, hqR, _⟩ := hprop34 u hu
    have hH0 : laplaceC (p u) 0 = 1 := by rw [laplaceC_zero, hp_sum1, Complex.ofReal_one]
    have hA0_eq : laplaceC (ρL u) 0 * laplaceC (ρR u) 0 =
        (((∑' y, ρL u y) * (∑' y, ρR u y) : ℝ) : ℂ) := by
      rw [laplaceC_zero, laplaceC_zero, Complex.ofReal_mul]
    have hD0_norm : q₀ ≤ ‖laplaceC (ρL u) 0 * laplaceC (ρR u) 0‖ := by
      rw [hA0_eq, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (hq₀.le.trans hqL) (zero_le_one.trans hqR))]
      exact (mul_one q₀).symm.trans_le (mul_le_mul hqL hqR zero_le_one (hq₀.le.trans hqL))
    have hL0_le : ‖laplaceC (ρL u) 0‖ ≤ S₀ := hbdL 0 (by rw [l2NormC_zero']; positivity)
    have hD_diff : D_den u ξ - laplaceC (ρL u) 0 * laplaceC (ρR u) 0 =
        (laplaceC (ρL u) ζ - laplaceC (ρL u) 0) * laplaceC (ρR u) ζ +
        laplaceC (ρL u) 0 * (laplaceC (ρR u) ζ - laplaceC (ρR u) 0) +
        laplaceC (E u) ζ * (laplaceC (p u) 0 - laplaceC (p u) ζ) := by
      dsimp [D_den, A_fn, B_fn, H_fn, ζ]
      rw [hH0]; ring
    have hdiff_norm : ‖D_den u ξ - laplaceC (ρL u) 0 * laplaceC (ρR u) 0‖ ≤ L_den * l2NormC ζ := by
      rw [hD_diff]
      have h1 : ‖(laplaceC (ρL u) ζ - laplaceC (ρL u) 0) * laplaceC (ρR u) ζ‖ ≤
          (l2NormC ζ * S₁) * S₀ := by
        rw [norm_mul]
        exact mul_le_mul (hlipL ζ hζ_le) (hbdR ζ hζ_le) (norm_nonneg _)
          (mul_nonneg (l2NormC_nonneg' _) hS₁_nn)
      have h2 : ‖laplaceC (ρL u) 0 * (laplaceC (ρR u) ζ - laplaceC (ρR u) 0)‖ ≤
          S₀ * (l2NormC ζ * S₁) := by
        rw [norm_mul]
        exact mul_le_mul hL0_le (hlipR ζ hζ_le) (norm_nonneg _) hS₀_nn
      have h3 : ‖laplaceC (E u) ζ * (laplaceC (p u) 0 - laplaceC (p u) ζ)‖ ≤
          S₀ * (l2NormC ζ * S₁) := by
        rw [norm_mul, norm_sub_rev]
        exact mul_le_mul (hbdE ζ hζ_le) (hlipp ζ hζ_le) (norm_nonneg _) hS₀_nn
      calc ‖(laplaceC (ρL u) ζ - laplaceC (ρL u) 0) * laplaceC (ρR u) ζ +
            laplaceC (ρL u) 0 * (laplaceC (ρR u) ζ - laplaceC (ρR u) 0) +
            laplaceC (E u) ζ * (laplaceC (p u) 0 - laplaceC (p u) ζ)‖
          ≤ ‖(laplaceC (ρL u) ζ - laplaceC (ρL u) 0) * laplaceC (ρR u) ζ +
              laplaceC (ρL u) 0 * (laplaceC (ρR u) ζ - laplaceC (ρR u) 0)‖ +
            ‖laplaceC (E u) ζ * (laplaceC (p u) 0 - laplaceC (p u) ζ)‖ := norm_add_le _ _
        _ ≤ (‖(laplaceC (ρL u) ζ - laplaceC (ρL u) 0) * laplaceC (ρR u) ζ‖ +
              ‖laplaceC (ρL u) 0 * (laplaceC (ρR u) ζ - laplaceC (ρR u) 0)‖) +
            ‖laplaceC (E u) ζ * (laplaceC (p u) 0 - laplaceC (p u) ζ)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ((l2NormC ζ * S₁) * S₀ + S₀ * (l2NormC ζ * S₁)) + S₀ * (l2NormC ζ * S₁) :=
            add_le_add (add_le_add h1 h2) h3
        _ ≤ L_den * l2NormC ζ := by
            dsimp [L_den]
            have hnn := l2NormC_nonneg' ζ
            have hring : ((l2NormC ζ * S₁) * S₀ + S₀ * (l2NormC ζ * S₁)) + S₀ * (l2NormC ζ * S₁) =
                (3 * S₀ * S₁ + 1) * l2NormC ζ - l2NormC ζ := by ring
            linarith only [hnn, hring]
    have hL_le_q : L_den * l2NormC ζ ≤ q₀ / 2 := by
      have h1 : l2NormC ζ ≤ q₀ / (2 * L_den) :=
        hξ_den.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc L_den * l2NormC ζ
          ≤ L_den * (q₀ / (2 * L_den)) := mul_le_mul_of_nonneg_left h1 hL_den_pos.le
        _ = q₀ / 2 := by field_simp [hL_den_pos.ne']
    have hrev : ‖laplaceC (ρL u) 0 * laplaceC (ρR u) 0‖ -
        ‖D_den u ξ - laplaceC (ρL u) 0 * laplaceC (ρR u) 0‖ ≤ ‖D_den u ξ‖ := by
      have := norm_add_le (D_den u ξ) (laplaceC (ρL u) 0 * laplaceC (ρR u) 0 - D_den u ξ)
      rw [add_sub_cancel, norm_sub_rev] at this
      linarith
    refine ⟨by linarith, ?_⟩
    calc ‖1 - H_fn u ξ‖
        ≤ ‖(1 : ℂ)‖ + ‖laplaceC (p u) ζ‖ := norm_sub_le _ _
      _ ≤ 1 + S₀ := by rw [norm_one]; have h := hbdp ζ hζ_le; dsimp [S₀]; linarith
  -- Step 4 setup: segment K_seg = {t • ξ₀ | 0 ≤ t ≤ t_end}
  let α_seg : ℝ := r' / (2 * l2NormR ξ₀)
  have hα_seg_pos : 0 < α_seg := div_pos hr'_pos (by positivity)
  have hα_seg_le : α_seg ≤ 1 / 4 := by
    dsimp [α_seg]
    have hr'_le : r' ≤ (1 / 2 : ℝ) * l2NormR ξ₀ := min_le_right _ _
    rw [div_le_iff₀ (by positivity)]
    linarith
  let t_end : ℝ := 1 - α_seg
  have ht_end_pos : 0 < t_end := by dsimp [t_end]; linarith
  let K_seg : Set (RVec d) := (fun t : ℝ => t • ξ₀) '' Set.Icc 0 t_end
  have hK_seg_convex : Convex ℝ K_seg := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, (convex_Icc 0 t_end) ht₁ ht₂ ha hb hab, ?_⟩
    dsimp only
    rw [add_smul, mul_smul, mul_smul]
  obtain ⟨c_tau0, hc_tau0, htau0_lb⟩ := exists_tau_lower_bound hd ext hu₀_nz
  obtain ⟨r_lip, C_lip, hr_lip, hC_lip, htau_lip, _, _⟩ :=
    lemma_3_3_tau_locally_lipschitz hd ext hu₀_nz
  obtain ⟨r_G0, q_seg, hr_G0, hq_seg, hG0_lb⟩ := exists_G_inf_zero_lower_bound hd ext hu₀
  let η₁ : ℝ := (α_seg * c_tau0) / 3
  have hη₁_pos : 0 < η₁ := by dsimp [η₁]; positivity
  let C_seg : ℝ := ∑' x : ZLat d, l2NormR (zToR x) * Real.exp (-η₁ * l2NormR (zToR x))
  have hC_seg_nn : 0 ≤ C_seg :=
    tsum_nonneg fun x => mul_nonneg (l2NormR_nonneg' _) (Real.exp_pos _).le
  let η₂ : ℝ := min (η₁ / 2) (min (q_seg / (2 * (C_seg + 1))) (r' / 2))
  have hη₂_pos : 0 < η₂ :=
    lt_min (half_pos hη₁_pos) (lt_min (div_pos hq_seg (by positivity)) (half_pos hr'_pos))
  -- Choose open neighborhood I ∋ u₀ where paramDist < min(δ, r_lip, η₁/(C_lip+1), r_G0) and l2NormR (t_pt u - ξ₀) < r' / 2
  have ht_ev : ∀ᶠ u : ℝ × ℝ in 𝓝 u₀, l2NormR (t_pt u - ξ₀) < r' / 2 := by
    have hcont_dist : ContinuousAt (fun u : ℝ × ℝ => l2NormR (t_pt u - ξ₀)) u₀ :=
      continuous_l2NormR.continuousAt.comp (ht_cont.sub continuousAt_const)
    have h0 : l2NormR (t_pt u₀ - ξ₀) < r' / 2 := by
      dsimp [t_pt]; rw [ht_u0, sub_self, l2NormR_zero']; exact half_pos hr'_pos
    exact hcont_dist.eventually (Iio_mem_nhds h0)
  obtain ⟨r_t, hr_t, hball_t⟩ := Metric.eventually_nhds_iff.mp ht_ev
  -- Note dist u u₀ ≤ paramDist u u₀ on ℝ × ℝ
  have hdist_le_paramDist : ∀ u : ℝ × ℝ, dist u u₀ ≤ paramDist u u₀ := fun u => by
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨(Real.dist_eq _ _).trans_le (abs_fst_sub_le_paramDist u u₀),
           (Real.dist_eq _ _).trans_le (abs_snd_sub_le_paramDist u u₀)⟩
  let r_I : ℝ := min δ (min r_t (min r_lip (min (η₁ / (C_lip + 1)) r_G0)))
  have hr_I_pos : 0 < r_I :=
    lt_min hδ (lt_min hr_t (lt_min hr_lip (lt_min (div_pos hη₁_pos (by linarith)) hr_G0)))
  let I : Set (ℝ × ℝ) := {u : ℝ × ℝ | paramDist u u₀ < r_I}
  have hI_open : IsOpen I := isOpen_paramDist_lt u₀ r_I
  have hu₀_I : u₀ ∈ I := by change paramDist u₀ u₀ < r_I; simp [paramDist, hr_I_pos]
  have hI_sub_I₀ : I ⊆ I₀ := fun u (hu : paramDist u u₀ < r_I) =>
    show paramDist u u₀ ≤ δ from le_of_lt (lt_of_lt_of_le hu (min_le_left _ _))
  have hI_pos : I ⊆ posFieldDomain := hI_sub_I₀.trans hI₀_pos
  have hI_nz : I ⊆ nonzeroFieldDomain := fun u hu => ⟨(hI_pos hu).1, (hI_pos hu).2.ne'⟩
  have hI_t_close : ∀ u ∈ I, l2NormR (t_pt u - ξ₀) < r' / 2 := fun u hu =>
    hball_t (lt_of_le_of_lt (hdist_le_paramDist u)
      (lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_left _ _))))
  -- Define domains T₁, T, B_loc, D, and F
  let T₁ : Set (CVec d) := {ξ : CVec d | ∃ p_pt ∈ K_seg, l2NormC (ξ - rToC p_pt) < η₁}
  let T : Set (CVec d) := {ξ : CVec d | ∃ p_pt ∈ K_seg, l2NormC (ξ - rToC p_pt) < η₂}
  let B_loc : Set (CVec d) := {ξ : CVec d | l2NormC (ξ - rToC ξ₀) < r'}
  let D : Set (CVec d) := T ∪ B_loc
  have hT₁_open : IsOpen T₁ := by
    have heq : T₁ = ⋃ p_pt ∈ K_seg, {ξ : CVec d | l2NormC (ξ - rToC p_pt) < η₁} := by
      ext ξ; simp [T₁]
    rw [heq]; exact isOpen_biUnion fun p_pt _ => isOpen_l2BallC' (rToC p_pt) η₁
  have hT_open : IsOpen T := by
    have heq : T = ⋃ p_pt ∈ K_seg, {ξ : CVec d | l2NormC (ξ - rToC p_pt) < η₂} := by
      ext ξ; simp [T]
    rw [heq]; exact isOpen_biUnion fun p_pt _ => isOpen_l2BallC' (rToC p_pt) η₂
  have hB_open : IsOpen B_loc := isOpen_l2BallC' (rToC ξ₀) r'
  have hD_open : IsOpen D := hT_open.union hB_open
  -- Show T and B_loc are convex and share ξ_mid = rToC (t_end • ξ₀), so D is connected
  have hT_convex : Convex ℝ T := by
    rintro ξ₁ ⟨p₁, hp₁, hξ₁⟩ ξ₂ ⟨p₂, hp₂, hξ₂⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, hK_seg_convex hp₁ hp₂ ha hb hab, ?_⟩
    have hsplit : (a • ξ₁ + b • ξ₂) - rToC (a • p₁ + b • p₂) =
        a • (ξ₁ - rToC p₁) + b • (ξ₂ - rToC p₂) := by
      rw [rToC_add, rToC_smul, rToC_smul]
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      ring
    rw [hsplit]
    have htri := l2NormC_add_le' (a • (ξ₁ - rToC p₁)) (b • (ξ₂ - rToC p₂))
    rw [l2NormC_real_smul, l2NormC_real_smul, abs_of_nonneg ha, abs_of_nonneg hb] at htri
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hξ₂
    · have h1 : a * l2NormC (ξ₁ - rToC p₁) < a * η₂ := mul_lt_mul_of_pos_left hξ₁ ha'
      have h2 : b * l2NormC (ξ₂ - rToC p₂) ≤ b * η₂ := mul_le_mul_of_nonneg_left hξ₂.le hb
      have hab_r : a * η₂ + b * η₂ = η₂ := by rw [← add_mul, hab, one_mul]
      linarith
  let ξ_mid : CVec d := rToC (t_end • ξ₀)
  have hmid_T : ξ_mid ∈ T :=
    ⟨t_end • ξ₀, ⟨t_end, ⟨ht_end_pos.le, le_rfl⟩, rfl⟩, by simp [ξ_mid, l2NormC_zero', hη₂_pos]⟩
  have hmid_B : ξ_mid ∈ B_loc := by
    change l2NormC (rToC (t_end • ξ₀) - rToC ξ₀) < r'
    rw [← rToC_sub, l2NormC_rToC']
    have heq : t_end • ξ₀ - ξ₀ = (-α_seg) • ξ₀ := by
      dsimp [t_end]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq, l2NormR_smul, abs_neg, abs_of_pos hα_seg_pos]
    dsimp [α_seg]
    have : r' / (2 * l2NormR ξ₀) * l2NormR ξ₀ = r' / 2 := by
      field_simp [hξ₀_norm_pos.ne']
    rw [this]; exact half_lt_self hr'_pos
  have hD_conn : IsConnected D :=
    IsConnected.union ⟨ξ_mid, hmid_T, hmid_B⟩
      (hT_convex.isConnected ⟨ξ_mid, hmid_T⟩)
      ((convex_l2BallC (rToC ξ₀) r').isConnected ⟨ξ_mid, hmid_B⟩)
  -- Show segment [0, ξ₀] is contained in D
  have hseg_in_D : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → rToC (t • ξ₀) ∈ D := fun t ht0 ht1 => by
    rcases le_or_gt t t_end with hle | hgt
    · left
      exact ⟨t • ξ₀, ⟨t, ⟨ht0, hle⟩, rfl⟩, by simp [l2NormC_zero', hη₂_pos]⟩
    · right
      change l2NormC (rToC (t • ξ₀) - rToC ξ₀) < r'
      rw [← rToC_sub, l2NormC_rToC']
      have heq : t • ξ₀ - ξ₀ = (t - 1) • ξ₀ := by rw [sub_smul, one_smul]
      rw [heq, l2NormR_smul]
      have habs : |t - 1| < α_seg := by
        rw [abs_of_nonpos (by linarith)]
        dsimp [t_end] at hgt; linarith
      calc |t - 1| * l2NormR ξ₀
          < α_seg * l2NormR ξ₀ := mul_lt_mul_of_pos_right habs hξ₀_norm_pos
        _ = r' / 2 := by dsimp [α_seg]; field_simp [hξ₀_norm_pos.ne']
        _ < r' := half_lt_self hr'_pos
  -- Uniform decay margin and G_hat estimates on T₁ and T
  have hξ₀_polar : ξ₀ ∈ polarBody d u₀ := by
    rw [← (isClosed_polarBody u₀).closure_eq]; exact hξ₀.1
  have hK_margin : ∀ u ∈ I, ∀ p_pt ∈ K_seg, ∀ x : RVec d,
      2 * η₁ * l2NormR x ≤ tau d u x - dotR p_pt x := fun u hu p_pt hp x => by
    rcases hp with ⟨t, ⟨ht0, ht_le⟩, rfl⟩
    have hdot_t : dotR (t • ξ₀) x ≤ (1 - α_seg) * tau d u₀ x := by
      have h1 : dotR (t • ξ₀) x = t * dotR ξ₀ x := by
        unfold dotR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp; ring
      rw [h1]
      calc t * dotR ξ₀ x
          ≤ t * tau d u₀ x := mul_le_mul_of_nonneg_left (hξ₀_polar x) ht0
        _ ≤ (1 - α_seg) * tau d u₀ x :=
            mul_le_mul_of_nonneg_right ht_le ((ext.ott_thm12_tau_norm u₀ hu₀_nz).1 x)
    have htau0_margin : 3 * η₁ * l2NormR x ≤ tau d u₀ x - dotR (t • ξ₀) x := by
      have h1 : α_seg * (c_tau0 * l2NormR x) ≤ α_seg * tau d u₀ x :=
        mul_le_mul_of_nonneg_left (htau0_lb x) hα_seg_pos.le
      dsimp [η₁]; linarith
    have hu_rlip : paramDist u u₀ < r_lip :=
      lt_of_lt_of_le hu ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hu_eta : paramDist u u₀ < η₁ / (C_lip + 1) :=
      lt_of_lt_of_le hu ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hlip_x := htau_lip u (hI_nz hu) u₀ hu₀_nz hu_rlip (by simp [paramDist, hr_lip]) x x
    rw [sub_self, l2NormR_zero', add_zero] at hlip_x
    have hC_eta : C_lip * paramDist u u₀ ≤ η₁ := by
      have : (C_lip + 1) * paramDist u u₀ < η₁ := by
        have := (lt_div_iff₀ (by linarith : 0 < C_lip + 1)).mp hu_eta; linarith
      nlinarith [show 0 ≤ paramDist u u₀ from Real.sqrt_nonneg _]
    have htau_diff : tau d u₀ x - tau d u x ≤ η₁ * l2NormR x := by
      have h2 := (abs_sub_le_iff.mp hlip_x).2
      calc tau d u₀ x - tau d u x
          ≤ (C_lip * paramDist u u₀) * l2NormR x := by linarith
        _ ≤ η₁ * l2NormR x := mul_le_mul_of_nonneg_right hC_eta (l2NormR_nonneg' x)
    linarith
  have hT₁_G_bdd : ∀ u ∈ I, ∀ ξ ∈ T₁, ∀ x : ZLat d,
      ‖(G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x))‖ ≤
        Real.exp (-η₁ * l2NormR (zToR x)) := fun u hu ξ ⟨p_pt, hp, hξp⟩ x => by
    obtain ⟨hnn, hp1, hren, htails, hqL, hqR, hm1d, _⟩ := hprop34 u (hI_sub_I₀ hu)
    have hG_nn := (renewal_G_hat_identity hd hC_star hν_star hc_star hq₀ hm₁
      hnn hp1 hren htails hqL hqR hm1d).1
    rw [norm_mul, norm_exp_dotC_zToC, Complex.norm_real, Real.norm_of_nonneg (hG_nn x)]
    have hup := ext.ott_thm12_upper u (hI_nz hu) x
    have hdot_split : dotR (reVec ξ) (zToR x) ≤ dotR p_pt (zToR x) + η₁ * l2NormR (zToR x) := by
      have h1 : dotR (reVec ξ) (zToR x) = dotR p_pt (zToR x) + dotR (reVec (ξ - rToC p_pt)) (zToR x) := by
        rw [reVec_sub, reVec_rToC]; unfold dotR; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp; ring
      rw [h1]
      have h2 : dotR (reVec (ξ - rToC p_pt)) (zToR x) ≤ η₁ * l2NormR (zToR x) :=
        (le_abs_self _).trans ((abs_dotR_le _ _).trans
          (mul_le_mul_of_nonneg_right ((l2NormR_reVec_le _).trans hξp.le) (l2NormR_nonneg' _)))
      linarith
    have hmarg := hK_margin u hu p_pt hp (zToR x)
    calc G_inf d u x * Real.exp (dotR (reVec ξ) (zToR x))
        ≤ Real.exp (-tau d u (zToR x)) * Real.exp (dotR (reVec ξ) (zToR x)) :=
          mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le
      _ = Real.exp (dotR (reVec ξ) (zToR x) - tau d u (zToR x)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-η₁ * l2NormR (zToR x)) :=
          Real.exp_le_exp.mpr (by linarith)
  have hT_sub_T₁ : T ⊆ T₁ := fun ξ ⟨p_pt, hp, hξ⟩ =>
    ⟨p_pt, hp, lt_trans hξ (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₁_pos))⟩
  have hT_G_holo : ∀ u ∈ I, DifferentiableOn ℂ (G_hat d u) T := fun u hu => by
    have hT₁_holo : DifferentiableOn ℂ (G_hat d u) T₁ := by
      have heq : G_hat d u = fun ξ => ∑' x : ZLat d, Complex.exp (dotC ξ (zToC x)) * (G_inf d u x : ℂ) := by
        funext ξ; unfold G_hat; exact tsum_congr fun x => mul_comm _ _
      rw [heq]
      refine differentiableOn_complex_exp_tsum hT₁_open
        (summable_exp_neg_l2NormZ hd hη₁_pos)
        ((summable_pow_mul_exp_neg_l2NormZ hd 1 hη₁_pos).congr fun x => by simp [pow_one, mul_comm])
        (fun x ξ hξ => by rw [mul_comm]; exact hT₁_G_bdd u hu ξ hξ x)
    exact hT₁_holo.mono hT_sub_T₁
  have hT_G_lb : ∀ u ∈ I, ∀ ξ ∈ T,
      G_hat_abs_conv d u ξ ∧ q_seg / 2 ≤ ‖G_hat d u ξ‖ := fun u hu ξ hξ => by
    have habs : G_hat_abs_conv d u ξ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun x => hT₁_G_bdd u hu ξ (hT_sub_T₁ hξ) x)
        (summable_exp_neg_l2NormZ hd hη₁_pos)
    rcases hξ with ⟨p_pt, hp, hξp⟩
    obtain ⟨hnn, hp1, hren, htails, hqL, hqR, hm1d, _⟩ := hprop34 u (hI_sub_I₀ hu)
    have hG_nn := (renewal_G_hat_identity hd hC_star hν_star hc_star hq₀ hm₁
      hnn hp1 hren htails hqL hqR hm1d).1
    -- Lower bound at real point rToC p_pt
    have hp_T₁ : rToC p_pt ∈ T₁ := ⟨p_pt, hp, by simp [l2NormC_zero', hη₁_pos]⟩
    have hp_sum_real : Summable (fun x : ZLat d => G_inf d u x * Real.exp (dotR p_pt (zToR x))) := by
      refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hG_nn x) (Real.exp_pos _).le)
        (fun x => ?_) (summable_exp_neg_l2NormZ hd hη₁_pos)
      have := hT₁_G_bdd u hu (rToC p_pt) hp_T₁ x
      rwa [norm_mul, norm_exp_dotC_zToC, reVec_rToC, Complex.norm_real,
        Real.norm_of_nonneg (hG_nn x)] at this
    have hu_G0 : paramDist u u₀ < r_G0 :=
      lt_of_lt_of_le hu ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hGp_ge : q_seg ≤ ‖G_hat d u (rToC p_pt)‖ := by
      have hGp_eq : G_hat d u (rToC p_pt) =
          ((∑' x : ZLat d, G_inf d u x * Real.exp (dotR p_pt (zToR x)) : ℝ) : ℂ) := by
        unfold G_hat
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun x => by rw [dotC_rToC_zToC, Complex.ofReal_mul, Complex.ofReal_exp]
      rw [hGp_eq, Complex.norm_real, Real.norm_of_nonneg
        (tsum_nonneg fun x => mul_nonneg (hG_nn x) (Real.exp_pos _).le)]
      have h0_term : G_inf d u 0 * Real.exp (dotR p_pt (zToR 0)) = G_inf d u 0 := by
        simp [zToR, dotR]
      exact (hG0_lb u hu_G0).trans
        (h0_term ▸ hp_sum_real.le_tsum 0 fun x _ => mul_nonneg (hG_nn x) (Real.exp_pos _).le)
    -- Bound ‖G_hat d u ξ - G_hat d u (rToC p_pt)‖ ≤ C_seg * l2NormC (ξ - rToC p_pt)
    have hξ_sum : Summable (fun x : ZLat d => (G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x))) :=
      Summable.of_norm habs
    have hp_sum_C : Summable (fun x : ZLat d => (G_inf d u x : ℂ) * Complex.exp (dotC (rToC p_pt) (zToC x))) :=
      Summable.of_norm_bounded (summable_exp_neg_l2NormZ hd hη₁_pos)
        (fun x => hT₁_G_bdd u hu (rToC p_pt) hp_T₁ x)
    have hdiff_le : ‖G_hat d u ξ - G_hat d u (rToC p_pt)‖ ≤ C_seg * l2NormC (ξ - rToC p_pt) := by
      unfold G_hat
      rw [← hξ_sum.tsum_sub hp_sum_C]
      let g_maj : ZLat d → ℝ := fun x =>
        l2NormC (ξ - rToC p_pt) * (l2NormR (zToR x) * Real.exp (-η₁ * l2NormR (zToR x)))
      have hg_sum : Summable g_maj :=
        ((summable_pow_mul_exp_neg_l2NormZ hd 1 hη₁_pos).congr fun x => by simp [pow_one]).mul_left
          (l2NormC (ξ - rToC p_pt))
      have hterm : ∀ x : ZLat d,
          ‖(G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x)) -
            (G_inf d u x : ℂ) * Complex.exp (dotC (rToC p_pt) (zToC x))‖ ≤ g_maj x := fun x => by
        have hfac : (G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x)) -
            (G_inf d u x : ℂ) * Complex.exp (dotC (rToC p_pt) (zToC x)) =
            ((G_inf d u x : ℂ) * Complex.exp (dotC (rToC p_pt) (zToC x))) *
              (Complex.exp (dotC (ξ - rToC p_pt) (zToC x)) - 1) := by
          rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
          congr 3; rw [dotC_sub_left, add_sub_cancel]
        rw [hfac, norm_mul, norm_mul, norm_exp_dotC_zToC, reVec_rToC,
          Complex.norm_real, Real.norm_of_nonneg (hG_nn x)]
        have hp_exp_le : G_inf d u x * Real.exp (dotR p_pt (zToR x)) ≤
            Real.exp (-2 * η₁ * l2NormR (zToR x)) := by
          have hup := ext.ott_thm12_upper u (hI_nz hu) x
          have hmarg := hK_margin u hu p_pt hp (zToR x)
          calc G_inf d u x * Real.exp (dotR p_pt (zToR x))
              ≤ Real.exp (-tau d u (zToR x)) * Real.exp (dotR p_pt (zToR x)) :=
                mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le
            _ = Real.exp (dotR p_pt (zToR x) - tau d u (zToR x)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-2 * η₁ * l2NormR (zToR x)) := Real.exp_le_exp.mpr (by linarith)
        have hndot : ‖dotC (ξ - rToC p_pt) (zToC x)‖ ≤ l2NormC (ξ - rToC p_pt) * l2NormR (zToR x) := by
          simpa [l2NormC_zToC] using norm_dotC_le (ξ - rToC p_pt) (zToC x)
        have hη₂_le_η₁ : l2NormC (ξ - rToC p_pt) ≤ η₁ :=
          hξp.le.trans ((min_le_left _ _).trans (half_le_self hη₁_pos.le))
        have hndot_η₁ : ‖dotC (ξ - rToC p_pt) (zToC x)‖ ≤ η₁ * l2NormR (zToR x) :=
          hndot.trans (mul_le_mul_of_nonneg_right hη₂_le_η₁ (l2NormR_nonneg' _))
        have hexp1 : ‖Complex.exp (dotC (ξ - rToC p_pt) (zToC x)) - 1‖ ≤
            (l2NormC (ξ - rToC p_pt) * l2NormR (zToR x)) * Real.exp (η₁ * l2NormR (zToR x)) :=
          (norm_complex_exp_sub_one_le _).trans
            (mul_le_mul hndot (Real.exp_le_exp.mpr hndot_η₁) (Real.exp_pos _).le
              (mul_nonneg (l2NormC_nonneg' _) (l2NormR_nonneg' _)))
        calc (G_inf d u x * Real.exp (dotR p_pt (zToR x))) *
              ‖Complex.exp (dotC (ξ - rToC p_pt) (zToC x)) - 1‖
            ≤ Real.exp (-2 * η₁ * l2NormR (zToR x)) *
                ((l2NormC (ξ - rToC p_pt) * l2NormR (zToR x)) * Real.exp (η₁ * l2NormR (zToR x))) :=
              mul_le_mul hp_exp_le hexp1 (norm_nonneg _) (Real.exp_pos _).le
          _ = g_maj x := by
              dsimp [g_maj]
              have hexp_mul : Real.exp (-2 * η₁ * l2NormR (zToR x)) * Real.exp (η₁ * l2NormR (zToR x)) =
                  Real.exp (-η₁ * l2NormR (zToR x)) := by
                rw [← Real.exp_add]; congr 1; ring
              calc Real.exp (-2 * η₁ * l2NormR (zToR x)) *
                    (l2NormC (ξ - rToC p_pt) * l2NormR (zToR x) * Real.exp (η₁ * l2NormR (zToR x)))
                  = l2NormC (ξ - rToC p_pt) * l2NormR (zToR x) *
                      (Real.exp (-2 * η₁ * l2NormR (zToR x)) * Real.exp (η₁ * l2NormR (zToR x))) := by ring
                _ = _ := by rw [hexp_mul]; ring
      have hnorm_sum : Summable (fun x : ZLat d =>
          ‖(G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x)) -
            (G_inf d u x : ℂ) * Complex.exp (dotC (rToC p_pt) (zToC x))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hg_sum
      calc ‖∑' x : ZLat d, ((G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x)) -
              (G_inf d u x : ℂ) * Complex.exp (dotC (rToC p_pt) (zToC x)))‖
          ≤ ∑' x : ZLat d, ‖(G_inf d u x : ℂ) * Complex.exp (dotC ξ (zToC x)) -
              (G_inf d u x : ℂ) * Complex.exp (dotC (rToC p_pt) (zToC x))‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' x : ZLat d, g_maj x := hnorm_sum.tsum_le_tsum hterm hg_sum
        _ = C_seg * l2NormC (ξ - rToC p_pt) := by
            dsimp [g_maj, C_seg]; rw [tsum_mul_left, mul_comm]
    have hC_lt : C_seg * l2NormC (ξ - rToC p_pt) ≤ q_seg / 2 := by
      have h1 : l2NormC (ξ - rToC p_pt) ≤ q_seg / (2 * (C_seg + 1)) :=
        hξp.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc C_seg * l2NormC (ξ - rToC p_pt)
          ≤ (C_seg + 1) * (q_seg / (2 * (C_seg + 1))) :=
            mul_le_mul (by linarith) h1 (l2NormC_nonneg' _) (by linarith)
        _ = q_seg / 2 := by field_simp [(show C_seg + 1 ≠ 0 by linarith)]
    have hrev : ‖G_hat d u (rToC p_pt)‖ - ‖G_hat d u ξ - G_hat d u (rToC p_pt)‖ ≤ ‖G_hat d u ξ‖ := by
      have := norm_add_le (G_hat d u ξ) (G_hat d u (rToC p_pt) - G_hat d u ξ)
      rw [add_sub_cancel, norm_sub_rev] at this; linarith
    exact ⟨habs, by linarith⟩
  -- For u ∈ I and ξ ∈ B_loc, l2NormC (ξ - rToC (t_pt u)) < r_den
  have hB_in_rden : ∀ u ∈ I, ∀ ξ ∈ B_loc, l2NormC (ξ - rToC (t_pt u)) < r_den := fun u hu ξ hξ => by
    have hsplit : ξ - rToC (t_pt u) = (ξ - rToC ξ₀) + rToC (ξ₀ - t_pt u) := by
      rw [rToC_sub, sub_add_sub_cancel]
    rw [hsplit]
    have htri := l2NormC_add_le' (ξ - rToC ξ₀) (rToC (ξ₀ - t_pt u))
    rw [l2NormC_rToC'] at htri
    have ht_lt : l2NormR (ξ₀ - t_pt u) < r' / 2 := by
      rw [← l2NormR_neg, neg_sub]; exact hI_t_close u hu
    calc l2NormC (ξ - rToC ξ₀ + rToC (ξ₀ - t_pt u))
        ≤ l2NormC (ξ - rToC ξ₀) + l2NormR (ξ₀ - t_pt u) := htri
      _ < r' + r' / 2 := add_lt_add hξ ht_lt
      _ < 2 * r' := by linarith
      _ ≤ r_den := h2r'_le_rden
  -- Holomorphy, bound, and G_hat_abs_conv agreement of F_local on B_loc
  have hB_F_holo : ∀ u ∈ I, DifferentiableOn ℂ (F_local u) B_loc := fun u hu ξ hξ => by
    obtain ⟨hwL, hwR, hwp, hwE⟩ := htail_α u (hI_sub_I₀ hu)
    have hζ_lt : l2NormC (ξ - rToC (t_pt u)) < 3 * α / 4 := by
      have : r_den < 3 * α / 4 := by dsimp [α]; linarith [hrden_le_r1_2]
      exact lt_trans (hB_in_rden u hu ξ hξ) this
    have hU34 : IsOpen {ζ : CVec d | l2NormC ζ < 3 * α / 4} :=
      isOpen_lt continuous_l2NormC continuous_const
    have hshift : DifferentiableAt ℂ (fun w : CVec d => w - rToC (t_pt u)) ξ :=
      differentiableAt_id.sub (differentiableAt_const _)
    have hdL : DifferentiableAt ℂ (fun w => laplaceC (ρL u) (w - rToC (t_pt u))) ξ := by
      simpa only [Function.comp_def] using
        ((laplaceC_bounds_and_holo hd hα_pos hwL).1.differentiableAt (hU34.mem_nhds hζ_lt)).comp ξ hshift
    have hdR : DifferentiableAt ℂ (fun w => laplaceC (ρR u) (w - rToC (t_pt u))) ξ := by
      simpa only [Function.comp_def] using
        ((laplaceC_bounds_and_holo hd hα_pos hwR).1.differentiableAt (hU34.mem_nhds hζ_lt)).comp ξ hshift
    have hdp : DifferentiableAt ℂ (fun w => laplaceC (p u) (w - rToC (t_pt u))) ξ := by
      simpa only [Function.comp_def] using
        ((laplaceC_bounds_and_holo hd hα_pos hwp).1.differentiableAt (hU34.mem_nhds hζ_lt)).comp ξ hshift
    have hdE : DifferentiableAt ℂ (fun w => laplaceC (E u) (w - rToC (t_pt u))) ξ := by
      simpa only [Function.comp_def] using
        ((laplaceC_bounds_and_holo hd hα_pos hwE).1.differentiableAt (hU34.mem_nhds hζ_lt)).comp ξ hshift
    have hd_num : DifferentiableAt ℂ (fun w => 1 - H_fn u w) ξ :=
      (differentiableAt_const 1).sub hdp
    have hd_den : DifferentiableAt ℂ (D_den u) ξ :=
      (hdL.mul hdR).add (hdE.mul hd_num)
    have hden_ne : D_den u ξ ≠ 0 := by
      have hlb := (hD_den_lb u (hI_sub_I₀ hu) ξ (hB_in_rden u hu ξ hξ).le).1
      intro h0; rw [h0, norm_zero] at hlb; linarith
    exact (differentiableAt_div_field hd_num hd_den hden_ne).differentiableWithinAt
  have hB_F_abs_conv : ∀ u ∈ I, ∀ ξ ∈ B_loc,
      G_hat_abs_conv d u ξ → G_hat d u ξ ≠ 0 ∧ F_local u ξ = (G_hat d u ξ)⁻¹ := fun u hu ξ hξ habs => by
    obtain ⟨hnn, hp1, hren, htails, hqL, hqR, hm1d, _⟩ := hprop34 u (hI_sub_I₀ hu)
    have hζ_r1 : l2NormC (ξ - rToC (t_pt u)) ≤ r₁ :=
      (hB_in_rden u hu ξ hξ).le.trans (hrden_le_r1_2.trans (half_le_self hr₁_pos.le))
    have hren_id := (renewal_G_hat_identity hd hC_star hν_star hc_star hq₀ hm₁
      hnn hp1 hren htails hqL hqR hm1d).2 ξ hζ_r1
    have hH_lt : laplaceR (p u) (reVec ξ - t_pt u) < 1 := hren_id.1.mp habs
    obtain ⟨hnorm_H, hG_eq⟩ := hren_id.2 hH_lt
    have h1H_ne : 1 - H_fn u ξ ≠ 0 := by
      intro h0
      have heq1 : H_fn u ξ = 1 := (sub_eq_zero.mp h0).symm
      dsimp [H_fn] at heq1
      rw [heq1, norm_one] at hnorm_H
      exact lt_irrefl (1 : ℝ) hnorm_H
    have hden_ne : D_den u ξ ≠ 0 := by
      have hlb := (hD_den_lb u (hI_sub_I₀ hu) ξ (hB_in_rden u hu ξ hξ).le).1
      intro h0; rw [h0, norm_zero] at hlb; linarith
    have hG_frac : G_hat d u ξ = D_den u ξ / (1 - H_fn u ξ) := by
      rw [hG_eq]
      have h1H_ne' : 1 - laplaceC (p u) (ξ - rToC (rescaledBoundaryPt d u ξ₀)) ≠ 0 := h1H_ne
      dsimp [D_den, A_fn, B_fn, H_fn, t_pt]
      field_simp [h1H_ne']
    rw [hG_frac]
    exact ⟨div_ne_zero hden_ne h1H_ne, by dsimp [F_local]; rw [inv_div]⟩
  -- Define F globally by gluing F_local on B_loc and (G_hat)⁻¹ on T
  classical
  let F : (ℝ × ℝ) → CVec d → ℂ := fun u ξ =>
    if ξ ∈ B_loc then F_local u ξ else (G_hat d u ξ)⁻¹
  let M : ℝ := max ((1 + S₀) / (q₀ / 2)) (2 / q_seg)
  have hM_nn : 0 ≤ M := le_trans (div_nonneg (by positivity) hq_seg.le) (le_max_right _ _)
  have hF_on_B : ∀ u : ℝ × ℝ, ∀ ξ ∈ B_loc, F u ξ = F_local u ξ := fun u ξ hξ => by
    dsimp [F]; exact ite_eq_left hξ
  have hF_on_T : ∀ u ∈ I, ∀ ξ ∈ T, F u ξ = (G_hat d u ξ)⁻¹ := fun u hu ξ hξ => by
    dsimp [F]
    by_cases hB : ξ ∈ B_loc
    · rw [ite_eq_left hB]
      exact (hB_F_abs_conv u hu ξ hB (hT_G_lb u hu ξ hξ).1).2
    · exact ite_eq_right hB
  -- Verify HasPropertyR1
  have hR1 : HasPropertyR1 d I D M F := by
    refine ⟨fun u hu ξ hξ => ?_, fun u hu ξ hξ => ?_, fun u hu ξ hξ habs => ?_⟩
    · rcases hξ with hξT | hξB
      · have hG_ne : ∀ ζ ∈ T, G_hat d u ζ ≠ 0 := fun ζ hζ h0 => by
          have := (hT_G_lb u hu ζ hζ).2; rw [h0, norm_zero] at this; linarith
        have hinv_diff : DifferentiableAt ℂ (fun ζ => (G_hat d u ζ)⁻¹) ξ :=
          ((hT_G_holo u hu).differentiableAt (hT_open.mem_nhds hξT)).inv (hG_ne ξ hξT)
        have hev : F u =ᶠ[𝓝 ξ] (fun ζ => (G_hat d u ζ)⁻¹) := by
          filter_upwards [hT_open.mem_nhds hξT] with ζ hζ
          exact hF_on_T u hu ζ hζ
        exact (hinv_diff.congr_of_eventuallyEq hev).differentiableWithinAt
      · have hloc_diff : DifferentiableAt ℂ (F_local u) ξ :=
          (hB_F_holo u hu).differentiableAt (hB_open.mem_nhds hξB)
        have hev : F u =ᶠ[𝓝 ξ] F_local u := by
          filter_upwards [hB_open.mem_nhds hξB] with ζ hζ
          exact hF_on_B u ζ hζ
        exact (hloc_diff.congr_of_eventuallyEq hev).differentiableWithinAt
    · rcases hξ with hξT | hξB
      · rw [hF_on_T u hu ξ hξT, norm_inv]
        have hlb := (hT_G_lb u hu ξ hξT).2
        have h1 : (‖G_hat d u ξ‖)⁻¹ ≤ (q_seg / 2)⁻¹ :=
          inv_anti₀ (half_pos hq_seg) hlb
        have h2 : (q_seg / 2)⁻¹ = 2 / q_seg := by field_simp [hq_seg.ne']
        exact (h1.trans_eq h2).trans (le_max_right _ _)
      · rw [hF_on_B u ξ hξB]
        dsimp [F_local]
        rw [norm_div]
        obtain ⟨hden_ge, hnum_le⟩ := hD_den_lb u (hI_sub_I₀ hu) ξ (hB_in_rden u hu ξ hξB).le
        have h1 : ‖1 - H_fn u ξ‖ / ‖D_den u ξ‖ ≤ (1 + S₀) / (q₀ / 2) :=
          (div_le_div_of_nonneg_right hnum_le (lt_of_lt_of_le (half_pos hq₀) hden_ge).le).trans
            (div_le_div_of_nonneg_left (by linarith) (half_pos hq₀) hden_ge)
        exact h1.trans (le_max_left _ _)
    · rcases hξ with hξT | hξB
      · refine ⟨?_, hF_on_T u hu ξ hξT⟩
        have hlb := (hT_G_lb u hu ξ hξT).2
        intro h0; rw [h0, norm_zero] at hlb; linarith
      · rw [hF_on_B u ξ hξB]
        exact hB_F_abs_conv u hu ξ hξB habs
  -- Verify HasPropertyR2
  have hR2 : HasPropertyR2 d u₀ ξ₀ I D F := by
    let B_R : Set (RVec d) := {ξ : RVec d | l2NormR (ξ - ξ₀) < r'}
    have hB_R_open : IsOpen B_R := isOpen_l2BallR ξ₀ r'
    have hBR_in_B : ∀ ξ ∈ B_R, rToC ξ ∈ B_loc := fun ξ hξ => by
      change l2NormC (rToC ξ - rToC ξ₀) < r'
      rw [← rToC_sub, l2NormC_rToC']; exact hξ
    -- Real-valued formula for F u (rToC ξ) on B_R
    let denR : (ℝ × ℝ) → RVec d → ℝ := fun u ξ =>
      laplaceR (ρL u) (ξ - t_pt u) * laplaceR (ρR u) (ξ - t_pt u) +
      laplaceR (E u) (ξ - t_pt u) * (1 - laplaceR (p u) (ξ - t_pt u))
    have hF_real_eq : ∀ u ∈ I, ∀ ξ ∈ B_R,
        F u (rToC ξ) = (((1 - laplaceR (p u) (ξ - t_pt u)) / denR u ξ : ℝ) : ℂ) ∧
        q₀ / 2 ≤ denR u ξ := fun u hu ξ hξ => by
      have hξC : rToC ξ ∈ B_loc := hBR_in_B ξ hξ
      have hFeq : F u (rToC ξ) = F_local u (rToC ξ) := hF_on_B u (rToC ξ) hξC
      have hsubC : rToC ξ - rToC (t_pt u) = rToC (ξ - t_pt u) := (rToC_sub ξ (t_pt u)).symm
      have hDeq : D_den u (rToC ξ) = (denR u ξ : ℂ) := by
        dsimp [D_den, A_fn, B_fn, H_fn, denR]
        rw [hsubC, laplaceC_rToC, laplaceC_rToC, laplaceC_rToC, laplaceC_rToC]
        push_cast; rfl
      have hHeq : H_fn u (rToC ξ) = (laplaceR (p u) (ξ - t_pt u) : ℂ) := by
        dsimp [H_fn]; rw [hsubC, laplaceC_rToC]
      have hF_cast : F u (rToC ξ) = (((1 - laplaceR (p u) (ξ - t_pt u)) / denR u ξ : ℝ) : ℂ) := by
        rw [hFeq]; dsimp [F_local]; rw [hHeq, hDeq]; push_cast; rfl
      -- Show denR u ξ ≥ q₀ / 2 (since denR u (t_pt u) ≥ q₀ and |denR u ξ - denR u (t_pt u)| = ‖D_den u (rToC ξ) - D_den u (rToC (t_pt u))‖ ≤ q₀ / 2)
      obtain ⟨_, hp_sum1, _, _, hqL, hqR, _⟩ := hprop34 u (hI_sub_I₀ hu)
      have hden0 : q₀ ≤ laplaceR (ρL u) 0 * laplaceR (ρR u) 0 := by
        rw [laplaceR_zero, laplaceR_zero]
        exact (mul_one q₀).symm.trans_le (mul_le_mul hqL hqR zero_le_one (hq₀.le.trans hqL))
      have hD0_C : laplaceC (ρL u) 0 * laplaceC (ρR u) 0 =
          ((laplaceR (ρL u) 0 * laplaceR (ρR u) 0 : ℝ) : ℂ) := by
        rw [laplaceC_zero, laplaceC_zero, laplaceR_zero, laplaceR_zero, Complex.ofReal_mul]
      obtain ⟨hwL, hwR, hwp, hwE⟩ := htail_α u (hI_sub_I₀ hu)
      obtain ⟨_, hbdL, hlipL⟩ := laplaceC_bounds_and_holo hd hα_pos hwL
      obtain ⟨_, hbdR, hlipR⟩ := laplaceC_bounds_and_holo hd hα_pos hwR
      obtain ⟨_, _, hlipp⟩ := laplaceC_bounds_and_holo hd hα_pos hwp
      obtain ⟨_, hbdE, _⟩ := laplaceC_bounds_and_holo hd hα_pos hwE
      let ζ : CVec d := rToC ξ - rToC (t_pt u)
      have hζ_rden : l2NormC ζ ≤ r_den := (hB_in_rden u hu (rToC ξ) hξC).le
      have hζ_le : l2NormC ζ ≤ α / 2 := by
        have : α / 2 = r₁ := by dsimp [α]; ring
        rw [this]; exact hζ_rden.trans (hrden_le_r1_2.trans (half_le_self hr₁_pos.le))
      have hH0 : laplaceC (p u) 0 = 1 := by rw [laplaceC_zero, hp_sum1, Complex.ofReal_one]
      have hD_diff : D_den u (rToC ξ) - laplaceC (ρL u) 0 * laplaceC (ρR u) 0 =
          (laplaceC (ρL u) ζ - laplaceC (ρL u) 0) * laplaceC (ρR u) ζ +
          laplaceC (ρL u) 0 * (laplaceC (ρR u) ζ - laplaceC (ρR u) 0) +
          laplaceC (E u) ζ * (laplaceC (p u) 0 - laplaceC (p u) ζ) := by
        dsimp [D_den, A_fn, B_fn, H_fn, ζ]; rw [hH0]; ring
      have hdiff_abs : |denR u ξ - laplaceR (ρL u) 0 * laplaceR (ρR u) 0| ≤ q₀ / 2 := by
        have hcast : ((denR u ξ - laplaceR (ρL u) 0 * laplaceR (ρR u) 0 : ℝ) : ℂ) =
            D_den u (rToC ξ) - laplaceC (ρL u) 0 * laplaceC (ρR u) 0 := by
          rw [Complex.ofReal_sub, ← hDeq, ← hD0_C]
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast, hD_diff]
        have hL0_le : ‖laplaceC (ρL u) 0‖ ≤ S₀ := hbdL 0 (by rw [l2NormC_zero']; positivity)
        have h1 : ‖(laplaceC (ρL u) ζ - laplaceC (ρL u) 0) * laplaceC (ρR u) ζ‖ ≤ (l2NormC ζ * S₁) * S₀ := by
          rw [norm_mul]
          exact mul_le_mul (hlipL ζ hζ_le) (hbdR ζ hζ_le) (norm_nonneg _)
            (mul_nonneg (l2NormC_nonneg' _) hS₁_nn)
        have h2 : ‖laplaceC (ρL u) 0 * (laplaceC (ρR u) ζ - laplaceC (ρR u) 0)‖ ≤ S₀ * (l2NormC ζ * S₁) := by
          rw [norm_mul]; exact mul_le_mul hL0_le (hlipR ζ hζ_le) (norm_nonneg _) hS₀_nn
        have h3 : ‖laplaceC (E u) ζ * (laplaceC (p u) 0 - laplaceC (p u) ζ)‖ ≤ S₀ * (l2NormC ζ * S₁) := by
          rw [norm_mul, norm_sub_rev]; exact mul_le_mul (hbdE ζ hζ_le) (hlipp ζ hζ_le) (norm_nonneg _) hS₀_nn
        have hL_le_q : L_den * l2NormC ζ ≤ q₀ / 2 := by
          have hz1 : l2NormC ζ ≤ q₀ / (2 * L_den) :=
            hζ_rden.trans ((min_le_right _ _).trans (min_le_left _ _))
          calc L_den * l2NormC ζ
              ≤ L_den * (q₀ / (2 * L_den)) := mul_le_mul_of_nonneg_left hz1 hL_den_pos.le
            _ = q₀ / 2 := by field_simp [hL_den_pos.ne']
        calc ‖(laplaceC (ρL u) ζ - laplaceC (ρL u) 0) * laplaceC (ρR u) ζ +
              laplaceC (ρL u) 0 * (laplaceC (ρR u) ζ - laplaceC (ρR u) 0) +
              laplaceC (E u) ζ * (laplaceC (p u) 0 - laplaceC (p u) ζ)‖
            ≤ ‖(laplaceC (ρL u) ζ - laplaceC (ρL u) 0) * laplaceC (ρR u) ζ +
                laplaceC (ρL u) 0 * (laplaceC (ρR u) ζ - laplaceC (ρR u) 0)‖ +
              ‖laplaceC (E u) ζ * (laplaceC (p u) 0 - laplaceC (p u) ζ)‖ := norm_add_le _ _
          _ ≤ (‖(laplaceC (ρL u) ζ - laplaceC (ρL u) 0) * laplaceC (ρR u) ζ‖ +
                ‖laplaceC (ρL u) 0 * (laplaceC (ρR u) ζ - laplaceC (ρR u) 0)‖) +
              ‖laplaceC (E u) ζ * (laplaceC (p u) 0 - laplaceC (p u) ζ)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((l2NormC ζ * S₁) * S₀ + S₀ * (l2NormC ζ * S₁)) + S₀ * (l2NormC ζ * S₁) :=
              add_le_add (add_le_add h1 h2) h3
          _ ≤ L_den * l2NormC ζ := by
            dsimp [L_den]
            have hnn := l2NormC_nonneg' ζ
            have hring : ((l2NormC ζ * S₁) * S₀ + S₀ * (l2NormC ζ * S₁)) + S₀ * (l2NormC ζ * S₁) =
                (3 * S₀ * S₁ + 1) * l2NormC ζ - l2NormC ζ := by ring
            linarith only [hnn, hring]
          _ ≤ q₀ / 2 := hL_le_q
      refine ⟨hF_cast, ?_⟩
      have := (abs_sub_le_iff.mp hdiff_abs).2
      linarith
    -- Interior characterization on l2NormR (ξ - t_pt u) < r₁ for u ∈ I
    have hint_iff_H : ∀ u ∈ I, ∀ ξ : RVec d, l2NormR (ξ - t_pt u) < r₁ →
        (ξ ∈ interior (polarBody d u) ↔ laplaceR (p u) (ξ - t_pt u) < 1) := fun u hu ξ hξ => by
      obtain ⟨hnn, hp1, hren, htails, hqL, hqR, hm1d, _⟩ := hprop34 u (hI_sub_I₀ hu)
      obtain ⟨hG_nn, hren_id⟩ := renewal_G_hat_identity hd hC_star hν_star hc_star hq₀ hm₁
        hnn hp1 hren htails hqL hqR hm1d
      have hξC_le : l2NormC (rToC ξ - rToC (t_pt u)) ≤ r₁ := by
        rw [← rToC_sub, l2NormC_rToC']; exact hξ.le
      constructor
      · intro hξ_int
        have hg_lt : gaugeW d u ξ < 1 :=
          (mem_interior_polarBody_iff_gaugeW_lt_one hd ext (hI_nz hu) ξ).mp hξ_int
        obtain ⟨c_tau_u, hc_tau_u, htau_u_lb⟩ := exists_tau_lower_bound hd ext (hI_nz hu)
        let β_m : ℝ := (1 - gaugeW d u ξ) * c_tau_u
        have hβ_m_pos : 0 < β_m := mul_pos (by linarith) hc_tau_u
        have habs_conv : G_hat_abs_conv d u (rToC ξ) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
            (summable_exp_neg_l2NormZ hd hβ_m_pos)
          rw [norm_mul, norm_exp_dotC_zToC, reVec_rToC, Complex.norm_real,
            Real.norm_of_nonneg (hG_nn x)]
          have hdot_le : dotR ξ (zToR x) ≤ gaugeW d u ξ * tau d u (zToR x) := by
            by_cases hx0 : zToR x = 0
            · rw [hx0]; simp [dotR, ((ext.ott_thm12_tau_norm u (hI_nz hu)).2.1 0).mpr rfl]
            · have hnx : 0 < l2NormR (zToR x) :=
                lt_of_le_of_ne (l2NormR_nonneg' _)
                  (fun h => hx0 ((l2NormR_eq_zero_iff' _).mp h.symm))
              let s : RVec d := (l2NormR (zToR x))⁻¹ • zToR x
              have hs : s ∈ unitSphere d := by
                change (∑ i : Fin d, (s i) ^ 2) = 1
                have h1 : l2NormR s = 1 := by
                  rw [l2NormR_smul, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
                have h2 := sq_l2NormR s; rw [h1] at h2; linarith
              have hx_eq : zToR x = (l2NormR (zToR x)) • s := by
                dsimp [s]; rw [smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
              have hs_le : dotR ξ s ≤ gaugeW d u ξ * tau d u s :=
                (div_le_iff₀ (tau_pos_on_unitSphere ext (hI_nz hu) hs)).mp
                  (le_gaugeW_of_mem_unitSphere hd ext (hI_nz hu) ξ hs)
              have h1 : dotR ξ (zToR x) = l2NormR (zToR x) * dotR ξ s := by
                nth_rw 1 [hx_eq]; unfold dotR
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by simp; ring
              have h2 : tau d u (zToR x) = l2NormR (zToR x) * tau d u s := by
                nth_rw 1 [hx_eq]
                rw [(ext.ott_thm12_tau_norm u (hI_nz hu)).2.2.1, abs_of_pos hnx]
              rw [h1, h2]
              calc l2NormR (zToR x) * dotR ξ s
                  ≤ l2NormR (zToR x) * (gaugeW d u ξ * tau d u s) :=
                    mul_le_mul_of_nonneg_left hs_le hnx.le
                _ = gaugeW d u ξ * (l2NormR (zToR x) * tau d u s) := by ring
          have hup := ext.ott_thm12_upper u (hI_nz hu) x
          have hdiff_le : dotR ξ (zToR x) - tau d u (zToR x) ≤ -β_m * l2NormR (zToR x) := by
            have h1 : (1 - gaugeW d u ξ) * (c_tau_u * l2NormR (zToR x)) ≤
                (1 - gaugeW d u ξ) * tau d u (zToR x) :=
              mul_le_mul_of_nonneg_left (htau_u_lb (zToR x)) (by linarith)
            dsimp [β_m]; linarith
          calc G_inf d u x * Real.exp (dotR ξ (zToR x))
              ≤ Real.exp (-tau d u (zToR x)) * Real.exp (dotR ξ (zToR x)) :=
                mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le
            _ = Real.exp (dotR ξ (zToR x) - tau d u (zToR x)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-β_m * l2NormR (zToR x)) := Real.exp_le_exp.mpr hdiff_le
        have hlt := (hren_id (rToC ξ) hξC_le).1.mp habs_conv
        rwa [reVec_rToC] at hlt
      · intro hH_lt
        -- Continuity of ζ ↦ laplaceR (p u) (ζ - t_pt u) at ξ gives an open neighborhood inside polarBody
        have hwp := (htail_α u (hI_sub_I₀ hu)).2.2.1
        have hx_34 : l2NormR (ξ - t_pt u) < 3 * α / 4 := by dsimp [α]; linarith
        let V_open : Set (RVec d) := {ζ : RVec d | l2NormR (ζ - t_pt u) < r₁}
        have hV_open : IsOpen V_open := isOpen_l2BallR (t_pt u) r₁
        have hH_cont : ContinuousOn (fun ζ : RVec d => laplaceR (p u) (ζ - t_pt u)) V_open := by
          intro ζ hζ
          have hζ_34 : l2NormR (ζ - t_pt u) < 3 * α / 4 := by dsimp [α]; linarith [show l2NormR (ζ - t_pt u) < r₁ from hζ]
          have hfd_ζ := (hasFDerivAt_laplaceR hd hα_pos hwp hζ_34).1
          have hcont_at : ContinuousAt (fun z : RVec d => laplaceR (p u) (z - t_pt u)) ζ :=
            show ContinuousAt (laplaceR (p u) ∘ fun z : RVec d => z - t_pt u) ζ from
              ContinuousAt.comp hfd_ζ.differentiableAt.continuousAt
                (by fun_prop : Continuous fun z : RVec d => z - t_pt u).continuousAt
          exact hcont_at.continuousWithinAt
        let W_sub : Set (RVec d) := V_open ∩ {ζ : RVec d | laplaceR (p u) (ζ - t_pt u) < 1}
        have hW_open : IsOpen W_sub := hH_cont.isOpen_inter_preimage hV_open isOpen_Iio
        have hξ_W : ξ ∈ W_sub := ⟨hξ, hH_lt⟩
        refine interior_maximal (fun ζ hζ => ?_) hW_open hξ_W
        have hζC_le : l2NormC (rToC ζ - rToC (t_pt u)) ≤ r₁ := by
          rw [← rToC_sub, l2NormC_rToC']; exact le_of_lt hζ.1
        have hHζ : laplaceR (p u) (reVec (rToC ζ) - t_pt u) < 1 := by
          rw [reVec_rToC]; exact hζ.2
        have habs_ζ : G_hat_abs_conv d u (rToC ζ) := (hren_id (rToC ζ) hζC_le).1.mpr hHζ
        exact mem_polarBody_of_G_hat_abs_conv_real ext (hI_nz hu) hG_nn habs_ζ
    refine ⟨r', hr'_pos, fun ξ hξ => Or.inr (hBR_in_B ξ hξ), fun u hu ξ hξ => ?_, ?_, ?_⟩
    · -- Real-valuedness, interior iff, and frontier iff on B_R
      obtain ⟨hF_cast, hden_ge⟩ := hF_real_eq u hu ξ hξ
      have hden_pos : 0 < denR u ξ := lt_of_lt_of_le (half_pos hq₀) hden_ge
      have hξ_rden : l2NormR (ξ - t_pt u) < r_den := by
        rw [← l2NormC_rToC', rToC_sub]; exact hB_in_rden u hu (rToC ξ) (hBR_in_B ξ hξ)
      have hξ_r1 : l2NormR (ξ - t_pt u) < r₁ :=
        lt_trans hξ_rden (lt_of_le_of_lt hrden_le_r1_2 (half_lt_self hr₁_pos))
      rw [hF_cast, Complex.ofReal_im, Complex.ofReal_re]
      refine ⟨rfl, ?_, ?_⟩
      · rw [div_pos_iff_of_pos_right hden_pos, sub_pos, ← hint_iff_H u hu ξ hξ_r1]
      · rw [div_eq_zero_iff, or_iff_left hden_pos.ne', sub_eq_zero]
        -- Show 1 = laplaceR (p u) (ξ - t_pt u) ↔ ξ ∈ frontier (polarBody d u)
        have hwp := (htail_α u (hI_sub_I₀ hu)).2.2.1
        obtain ⟨hnn, hp1, _, _, _, _, _, hm0_lb, _⟩ := hprop34 u (hI_sub_I₀ hu)
        have hp_tail : ∀ y : ZLat d, p u y ≤ C_star * Real.exp (-α * l2NormR (zToR y)) :=
          fun y => by have := hwp y; rwa [abs_of_nonneg (hnn y).2.2] at this
        constructor
        · intro h1_eq
          have hnot_int : ξ ∉ interior (polarBody d u) := by
            rw [hint_iff_H u hu ξ hξ_r1]; linarith
          -- Move along γ s = ξ - s • meanZ (p u) for small s > 0 to enter interior W_u ⊆ W_u
          let v : RVec d := meanZ (p u)
          have hx_34 : l2NormR (ξ - t_pt u) < 3 * α / 4 := by dsimp [α]; linarith
          have hfd_x := (hasFDerivAt_laplaceR hd hα_pos hwp hx_34).1
          have hmean0 := (laplaceR_moments_at_zero hd hC_star.le hα_pos (fun y => (hnn y).2.2) hp1 hp_tail).1 v
          have hv_dot : dotR v v = (l2NormR v) ^ 2 := by
            rw [sq_l2NormR]; unfold dotR; refine Finset.sum_congr rfl fun i _ => sq (v i) |>.symm
          have hx_le_a2 : l2NormR (ξ - t_pt u) ≤ α / 2 := by dsimp [α]; linarith
          have hfderiv_diff := fderiv_laplaceR_sub_zero_le hd hC_star.le hα_pos hwp hx_le_a2 v
          have hS2_small : l2NormR (ξ - t_pt u) * S₂ ≤ m₀ / 2 := by
            have h1 : l2NormR (ξ - t_pt u) ≤ m₀ / (2 * (S₂ + 1)) :=
              hξ_rden.le.trans ((min_le_right _ _).trans (min_le_right _ _))
            calc l2NormR (ξ - t_pt u) * S₂
                ≤ (m₀ / (2 * (S₂ + 1))) * (S₂ + 1) :=
                  mul_le_mul h1 (by linarith) hS₂_nn (by positivity)
              _ = m₀ / 2 := by field_simp [(show S₂ + 1 ≠ 0 by linarith)]
          have hfd_pos : 0 < fderiv ℝ (laplaceR (p u)) (ξ - t_pt u) v := by
            have hlb0 : l2NormR v * m₀ ≤ fderiv ℝ (laplaceR (p u)) 0 v := by
              rw [hmean0, hv_dot, sq]
              exact mul_le_mul_of_nonneg_left hm0_lb (l2NormR_nonneg' v)
            have hsub_le : fderiv ℝ (laplaceR (p u)) 0 v -
                fderiv ℝ (laplaceR (p u)) (ξ - t_pt u) v ≤ l2NormR v * (m₀ / 2) := by
              have h2 := (abs_sub_le_iff.mp hfderiv_diff).2
              calc fderiv ℝ (laplaceR (p u)) 0 v - fderiv ℝ (laplaceR (p u)) (ξ - t_pt u) v
                  ≤ l2NormR (ξ - t_pt u) * l2NormR v * S₂ := h2
                _ = l2NormR v * (l2NormR (ξ - t_pt u) * S₂) := by ring
                _ ≤ l2NormR v * (m₀ / 2) := mul_le_mul_of_nonneg_left hS2_small (l2NormR_nonneg' v)
            have hv_pos : 0 < l2NormR v := lt_of_lt_of_le hm₀ hm0_lb
            have hvm_pos : 0 < l2NormR v * m₀ := mul_pos hv_pos hm₀
            have hhalf : l2NormR v * (m₀ / 2) = (l2NormR v * m₀) / 2 := by ring
            linarith only [hlb0, hsub_le, hvm_pos, hhalf]
          -- Curve γ s = ξ - s • v
          have hlin : HasDerivAt (fun s : ℝ => (ξ - t_pt u) - s • v) (-v) 0 := by
            have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
            exact HasDerivAt.const_sub (ξ - t_pt u) h1
          have hγ_deriv : HasDerivAt (fun s : ℝ => laplaceR (p u) ((ξ - s • v) - t_pt u))
              (-(fderiv ℝ (laplaceR (p u)) (ξ - t_pt u) v)) 0 := by
            have heq_fn : (fun s : ℝ => laplaceR (p u) ((ξ - s • v) - t_pt u)) =
                fun s : ℝ => laplaceR (p u) ((ξ - t_pt u) - s • v) :=
              funext fun s => congrArg (laplaceR (p u)) (sub_right_comm ξ (s • v) (t_pt u))
            rw [heq_fn]
            have hfd_x' : HasFDerivAt (laplaceR (p u)) (fderiv ℝ (laplaceR (p u)) (ξ - t_pt u))
                ((ξ - t_pt u) - (0 : ℝ) • v) := by
              have h0_pt : (ξ - t_pt u) - (0 : ℝ) • v = ξ - t_pt u := by simp
              rw [h0_pt]; exact hfd_x.differentiableAt.hasFDerivAt
            have hcomp := hfd_x'.comp_hasDerivAt 0 hlin
            refine hcomp.congr_deriv ?_
            rw [map_neg]
          have hslope := hγ_deriv.tendsto_slope_zero_right
          have hev_neg := hslope.eventually (Iio_mem_nhds (by linarith : -(fderiv ℝ (laplaceR (p u)) (ξ - t_pt u) v) < 0))
          have hcl_mem : ξ ∈ closure (polarBody d u) := by
            rw [Metric.mem_closure_iff]
            intro ε hε
            let s_max : ℝ := min (ε / (‖v‖ + 1)) ((r₁ - l2NormR (ξ - t_pt u)) / (l2NormR v + 1))
            have hs_max : 0 < s_max :=
              lt_min (div_pos hε (by positivity))
                (div_pos (sub_pos.mpr hξ_r1) (by linarith [l2NormR_nonneg' v]))
            obtain ⟨s, hs_lt, hs_ioo⟩ := (hev_neg.and (Ioo_mem_nhdsGT hs_max)).exists
            have hs_pos : 0 < s := hs_ioo.1
            refine ⟨ξ - s • v, ?_, ?_⟩
            · have hs_r1 : l2NormR ((ξ - s • v) - t_pt u) < r₁ := by
                have hsp : (ξ - s • v) - t_pt u = (ξ - t_pt u) + (-s) • v := by
                  rw [sub_right_comm, sub_eq_add_neg, ← neg_smul]
                rw [hsp]
                have htri := l2NormR_add_le (ξ - t_pt u) ((-s) • v)
                rw [l2NormR_smul, abs_neg, abs_of_pos hs_pos] at htri
                have hs2 : s < (r₁ - l2NormR (ξ - t_pt u)) / (l2NormR v + 1) :=
                  lt_of_lt_of_le hs_ioo.2 (min_le_right _ _)
                have hlt_r : s * (l2NormR v + 1) < r₁ - l2NormR (ξ - t_pt u) :=
                  (lt_div_iff₀ (by linarith [l2NormR_nonneg' v])).mp hs2
                have hexp_s : s * (l2NormR v + 1) = s * l2NormR v + s := by ring
                linarith only [htri, hlt_r, hs_pos, hexp_s]
              have hH_s_lt : laplaceR (p u) ((ξ - s • v) - t_pt u) < 1 := by
                dsimp at hs_lt
                simp only [zero_add, zero_smul, sub_zero, ← h1_eq] at hs_lt
                have hmul := mul_lt_mul_of_pos_left hs_lt hs_pos
                rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, mul_zero] at hmul
                linarith
              exact interior_subset ((hint_iff_H u hu (ξ - s • v) hs_r1).mpr hH_s_lt)
            · rw [dist_eq_norm]
              have heq_sub : ξ - (ξ - s • v) = s • v := sub_sub_cancel ξ (s • v)
              rw [heq_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
              have hs1 : s < ε / (‖v‖ + 1) := lt_of_lt_of_le hs_ioo.2 (min_le_left _ _)
              have hlt_e : s * (‖v‖ + 1) < ε := (lt_div_iff₀ (by positivity)).mp hs1
              have hexp_e : s * (‖v‖ + 1) = s * ‖v‖ + s := by ring
              linarith only [hlt_e, hs_pos, hexp_e]
          exact ⟨hcl_mem, hnot_int⟩
        · intro hξ_fr
          have hge1 : 1 ≤ laplaceR (p u) (ξ - t_pt u) := by
            by_contra hlt; push Not at hlt
            exact hξ_fr.2 ((hint_iff_H u hu ξ hξ_r1).mpr hlt)
          -- Approximate ξ from inside via ζ_n = (1 - 1/(n+2)) • ξ ∈ interior W_u
          have hg_eq1 : gaugeW d u ξ = 1 :=
            (mem_frontier_polarBody_iff_gaugeW_eq_one hd ext (hI_nz hu) ξ).mp hξ_fr
          have hx_34 : l2NormR (ξ - t_pt u) < 3 * α / 4 := by dsimp [α]; linarith
          have hH_contAt : ContinuousAt (fun ζ : RVec d => laplaceR (p u) (ζ - t_pt u)) ξ :=
            show ContinuousAt (laplaceR (p u) ∘ fun ζ : RVec d => ζ - t_pt u) ξ from
              ContinuousAt.comp
                (hasFDerivAt_laplaceR hd hα_pos hwp hx_34).1.differentiableAt.continuousAt
                (by fun_prop : Continuous fun ζ : RVec d => ζ - t_pt u).continuousAt
          let seq : ℕ → RVec d := fun n => (1 - 1 / ((n : ℝ) + 2)) • ξ
          have hseq_tend : Tendsto seq atTop (𝓝 ξ) := by
            have hinv_tend : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
              have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
              refine h.congr fun n => ?_
              dsimp; push_cast; ring
            have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
              tendsto_const_nhds.sub hinv_tend
            rw [sub_zero] at h1
            have h2 : Tendsto seq atTop (𝓝 ((1 : ℝ) • ξ)) :=
              h1.smul (tendsto_const_nhds (x := ξ))
            rwa [one_smul] at h2
          have hH_seq_tend : Tendsto (fun n : ℕ => laplaceR (p u) (seq n - t_pt u))
              atTop (𝓝 (laplaceR (p u) (ξ - t_pt u))) :=
            hH_contAt.tendsto.comp hseq_tend
          have hev_r1 : ∀ᶠ n : ℕ in atTop, l2NormR (seq n - t_pt u) < r₁ :=
            hseq_tend.eventually ((isOpen_l2BallR (t_pt u) r₁).mem_nhds hξ_r1)
          have hle1 : laplaceR (p u) (ξ - t_pt u) ≤ 1 := by
            refine le_of_tendsto hH_seq_tend ?_
            filter_upwards [hev_r1] with n hn_r1
            have hc0 : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
              have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
              linarith
            have hc1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
              have : 0 < 1 / ((n : ℝ) + 2) := by positivity
              linarith
            have hg_lt : gaugeW d u (seq n) < 1 := by
              dsimp [seq]
              rw [gaugeW_smul_nonneg hd ext (hI_nz hu) hc0 ξ, hg_eq1, mul_one]
              exact hc1
            have hint_n : seq n ∈ interior (polarBody d u) :=
              (mem_interior_polarBody_iff_gaugeW_lt_one hd ext (hI_nz hu) (seq n)).mpr hg_lt
            exact le_of_lt ((hint_iff_H u hu (seq n) hn_r1).mp hint_n)
          linarith
    · -- Nonvanishing gradient fderiv ℝ (fun ξ => (F u₀ (rToC ξ)).re) ξ₀ ≠ 0
      let h_fn : RVec d → ℝ := fun ξ => laplaceR (p u₀) (ξ - ξ₀)
      let aL_fn : RVec d → ℝ := fun ξ => laplaceR (ρL u₀) (ξ - ξ₀)
      let aR_fn : RVec d → ℝ := fun ξ => laplaceR (ρR u₀) (ξ - ξ₀)
      let b_fn : RVec d → ℝ := fun ξ => laplaceR (E u₀) (ξ - ξ₀)
      let den₀ : RVec d → ℝ := fun ξ => aL_fn ξ * aR_fn ξ + b_fn ξ * (1 - h_fn ξ)
      let g_fn : RVec d → ℝ := fun ξ => (1 - h_fn ξ) / den₀ ξ
      have hξ₀_BR : ξ₀ ∈ B_R := by change l2NormR (ξ₀ - ξ₀) < r'; simp [l2NormR_zero', hr'_pos]
      have hev_g : (fun ξ : RVec d => (F u₀ (rToC ξ)).re) =ᶠ[𝓝 ξ₀] g_fn := by
        filter_upwards [hB_R_open.mem_nhds hξ₀_BR] with ξ hξ
        rw [(hF_real_eq u₀ hu₀_I ξ hξ).1, Complex.ofReal_re]
        dsimp [g_fn, den₀, aL_fn, aR_fn, b_fn, h_fn, denR, t_pt]
        rw [ht_u0]
      obtain ⟨hwL, hwR, hwp, hwE⟩ := htail_α u₀ (hI_sub_I₀ hu₀_I)
      obtain ⟨hnn, hp1, _, _, hqL, hqR, _, hm0_lb, _⟩ := hprop34 u₀ (hI_sub_I₀ hu₀_I)
      have hp_tail : ∀ y : ZLat d, p u₀ y ≤ C_star * Real.exp (-α * l2NormR (zToR y)) :=
        fun y => by have := hwp y; rwa [abs_of_nonneg (hnn y).2.2] at this
      have h0_lt34 : l2NormR (0 : RVec d) < 3 * α / 4 := by rw [l2NormR_zero']; positivity
      have hshift_fd : ∀ (w : ZLat d → ℝ),
          (∀ y, |w y| ≤ C_star * Real.exp (-α * l2NormR (zToR y))) →
          HasFDerivAt (fun ξ : RVec d => laplaceR w (ξ - ξ₀)) (fderiv ℝ (laplaceR w) 0) ξ₀ := by
        intro w hw
        have h1 : HasFDerivAt (laplaceR w) (fderiv ℝ (laplaceR w) 0) (ξ₀ - ξ₀) := by
          rw [sub_self]
          exact (hasFDerivAt_laplaceR hd hα_pos hw h0_lt34).1.differentiableAt.hasFDerivAt
        have hsh : HasFDerivAt (fun ξ : RVec d => ξ - ξ₀) (ContinuousLinearMap.id ℝ (RVec d)) ξ₀ :=
          (hasFDerivAt_id ξ₀).sub_const ξ₀
        have hraw : HasFDerivAt ((laplaceR w) ∘ fun ξ : RVec d => ξ - ξ₀)
            ((fderiv ℝ (laplaceR w) 0).comp (ContinuousLinearMap.id ℝ (RVec d))) ξ₀ :=
          HasFDerivAt.comp ξ₀ h1 hsh
        rw [ContinuousLinearMap.comp_id] at hraw
        exact hraw
      have hfd_h : HasFDerivAt h_fn (fderiv ℝ (laplaceR (p u₀)) 0) ξ₀ := hshift_fd (p u₀) hwp
      have hfd_den : DifferentiableAt ℝ den₀ ξ₀ :=
        (((hshift_fd (ρL u₀) hwL).differentiableAt).mul ((hshift_fd (ρR u₀) hwR).differentiableAt)).add
          (((hshift_fd (E u₀) hwE).differentiableAt).mul ((differentiableAt_const 1).sub hfd_h.differentiableAt))
      have hh0_val : h_fn ξ₀ = 1 := by dsimp [h_fn]; rw [sub_self, laplaceR_zero, hp1]
      have hden0_pos : 0 < den₀ ξ₀ := by
        have h := (hF_real_eq u₀ hu₀_I ξ₀ hξ₀_BR).2
        dsimp [denR, t_pt] at h; rw [ht_u0] at h
        exact lt_of_lt_of_le (half_pos hq₀) h
      have hfd_g : HasFDerivAt g_fn
          (((den₀ ξ₀) ^ 2)⁻¹ • (den₀ ξ₀ • (-fderiv ℝ (laplaceR (p u₀)) 0) -
            (1 - h_fn ξ₀) • fderiv ℝ den₀ ξ₀)) ξ₀ :=
        hasFDerivAt_div_real (hfd_h.const_sub (1 : ℝ)) hfd_den.hasFDerivAt hden0_pos.ne'
      rw [hev_g.fderiv_eq, hfd_g.fderiv]
      intro hzero_clm
      have heval_mu := DFunLike.congr_fun hzero_clm (meanZ (p u₀))
      have hmean0 := (laplaceR_moments_at_zero hd hC_star.le hα_pos (fun y => (hnn y).2.2) hp1 hp_tail).1 (meanZ (p u₀))
      have hv_dot : dotR (meanZ (p u₀)) (meanZ (p u₀)) = (l2NormR (meanZ (p u₀))) ^ 2 := by
        rw [sq_l2NormR]; unfold dotR; refine Finset.sum_congr rfl fun i _ => sq _ |>.symm
      have hlhs : (((den₀ ξ₀) ^ 2)⁻¹ • (den₀ ξ₀ • (-fderiv ℝ (laplaceR (p u₀)) 0) -
          (1 - h_fn ξ₀) • fderiv ℝ den₀ ξ₀)) (meanZ (p u₀)) =
          -((den₀ ξ₀) ^ 2)⁻¹ * (den₀ ξ₀ * (l2NormR (meanZ (p u₀))) ^ 2) := by
        simp [hh0_val, hmean0, hv_dot]
      rw [hlhs, zero_apply] at heval_mu
      have hpos_num : 0 < (l2NormR (meanZ (p u₀))) ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hm₀ hm0_lb)
      have hpos_all : 0 < ((den₀ ξ₀) ^ 2)⁻¹ * (den₀ ξ₀ * (l2NormR (meanZ (p u₀))) ^ 2) :=
        mul_pos (inv_pos.mpr (pow_pos hden0_pos 2)) (mul_pos hden0_pos hpos_num)
      linarith
    · -- Tangential Hessian upper bound ≤ -c_curv' * |η|² at (u₀, ξ₀)
      let h_fn : RVec d → ℝ := fun ξ => laplaceR (p u₀) (ξ - ξ₀)
      let aL_fn : RVec d → ℝ := fun ξ => laplaceR (ρL u₀) (ξ - ξ₀)
      let aR_fn : RVec d → ℝ := fun ξ => laplaceR (ρR u₀) (ξ - ξ₀)
      let b_fn : RVec d → ℝ := fun ξ => laplaceR (E u₀) (ξ - ξ₀)
      let den₀ : RVec d → ℝ := fun ξ => aL_fn ξ * aR_fn ξ + b_fn ξ * (1 - h_fn ξ)
      let g_fn : RVec d → ℝ := fun ξ => (1 - h_fn ξ) / den₀ ξ
      have hξ₀_BR : ξ₀ ∈ B_R := by change l2NormR (ξ₀ - ξ₀) < r'; simp [l2NormR_zero', hr'_pos]
      obtain ⟨hwL, hwR, hwp, hwE⟩ := htail_α u₀ (hI_sub_I₀ hu₀_I)
      obtain ⟨hnn, hp1, _, _, hqL, hqR, _, _, hcov_lb⟩ := hprop34 u₀ (hI_sub_I₀ hu₀_I)
      have hp_tail : ∀ y : ZLat d, p u₀ y ≤ C_star * Real.exp (-α * l2NormR (zToR y)) :=
        fun y => by have := hwp y; rwa [abs_of_nonneg (hnn y).2.2] at this
      have hh0_val : h_fn ξ₀ = 1 := by dsimp [h_fn]; rw [sub_self, laplaceR_zero, hp1]
      have hden0_val : den₀ ξ₀ = aL_fn ξ₀ * aR_fn ξ₀ := by
        dsimp [den₀]; rw [hh0_val, sub_self, mul_zero, add_zero]
      have hden0_pos : 0 < den₀ ξ₀ := by
        have h := (hF_real_eq u₀ hu₀_I ξ₀ hξ₀_BR).2
        dsimp [denR, t_pt] at h; rw [ht_u0] at h
        exact lt_of_lt_of_le (half_pos hq₀) h
      refine ⟨c_curv / den₀ ξ₀, div_pos hc_curv hden0_pos, fun η hη_tan => ?_⟩
      -- Shift derivative helper on B_R
      have hBR_34 : ∀ ξ ∈ B_R, l2NormR (ξ - ξ₀) < 3 * α / 4 := fun ξ hξ => by
        have : r' < 3 * α / 4 := by
          have : r' ≤ r₁ / 4 := (min_le_left _ _).trans (by linarith [hrden_le_r1_2])
          dsimp [α]; linarith
        exact lt_trans hξ this
      have hshift_on : ∀ (w : ZLat d → ℝ),
          (∀ y, |w y| ≤ C_star * Real.exp (-α * l2NormR (zToR y))) →
          ∀ ξ ∈ B_R,
            HasFDerivAt (fun z : RVec d => laplaceR w (z - ξ₀)) (fderiv ℝ (laplaceR w) (ξ - ξ₀)) ξ := by
        intro w hw ξ hξ
        have h1 : HasFDerivAt (laplaceR w) (fderiv ℝ (laplaceR w) (ξ - ξ₀)) (ξ - ξ₀) :=
          (hasFDerivAt_laplaceR hd hα_pos hw (hBR_34 ξ hξ)).1.differentiableAt.hasFDerivAt
        have hsh : HasFDerivAt (fun z : RVec d => z - ξ₀) (ContinuousLinearMap.id ℝ (RVec d)) ξ :=
          (hasFDerivAt_id ξ).sub_const ξ₀
        simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h1.comp ξ hsh
      have hshift_2nd : ∀ (w : ZLat d → ℝ),
          (∀ y, |w y| ≤ C_star * Real.exp (-α * l2NormR (zToR y))) →
          DifferentiableAt ℝ (fun ξ : RVec d => fderiv ℝ (fun z => laplaceR w (z - ξ₀)) ξ η) ξ₀ ∧
          fderiv ℝ (fun ξ : RVec d => fderiv ℝ (fun z => laplaceR w (z - ξ₀)) ξ η) ξ₀ η =
            laplaceR (fun y => w y * (dotR η (zToR y)) ^ 2) 0 := by
        intro w hw
        have hev1 : (fun ξ : RVec d => fderiv ℝ (fun z => laplaceR w (z - ξ₀)) ξ η) =ᶠ[𝓝 ξ₀]
            (fun ξ : RVec d => fderiv ℝ (laplaceR w) (ξ - ξ₀) η) := by
          filter_upwards [hB_R_open.mem_nhds hξ₀_BR] with ξ hξ
          rw [(hshift_on w hw ξ hξ).fderiv]
        have h0_a2 : l2NormR (0 : RVec d) < α / 2 := by rw [l2NormR_zero']; positivity
        obtain ⟨hd2, heq2⟩ := hasFDerivAt_second_laplaceR hd hC_star.le hα_pos hw h0_a2 η
        have hsh : HasFDerivAt (fun z : RVec d => z - ξ₀) (ContinuousLinearMap.id ℝ (RVec d)) ξ₀ :=
          (hasFDerivAt_id ξ₀).sub_const ξ₀
        let d1w : RVec d → ℝ := fun z => fderiv ℝ (laplaceR w) z η
        have hd2' : HasFDerivAt d1w (fderiv ℝ d1w 0) (ξ₀ - ξ₀) := by
          rw [sub_self]; exact hd2.hasFDerivAt
        have hcomp : HasFDerivAt (d1w ∘ fun z : RVec d => z - ξ₀)
            ((fderiv ℝ d1w 0).comp (ContinuousLinearMap.id ℝ (RVec d))) ξ₀ :=
          HasFDerivAt.comp ξ₀ hd2' hsh
        rw [ContinuousLinearMap.comp_id] at hcomp
        have hfd_congr := hcomp.congr_of_eventuallyEq hev1
        refine ⟨hfd_congr.differentiableAt, ?_⟩
        rw [hfd_congr.fderiv]
        exact heq2
      -- First derivative formula of g_fn and (F u₀ (rToC ·)).re on B_R
      let d_den : RVec d → ℝ := fun ξ =>
        (fderiv ℝ aL_fn ξ η * aR_fn ξ + aL_fn ξ * fderiv ℝ aR_fn ξ η) +
        (fderiv ℝ b_fn ξ η * (1 - h_fn ξ) + b_fn ξ * (-fderiv ℝ h_fn ξ η))
      have hg_fderiv_BR : ∀ ξ ∈ B_R,
          (fderiv ℝ (fun ζ : RVec d => (F u₀ (rToC ζ)).re) ξ) η =
            -(fderiv ℝ h_fn ξ η) / den₀ ξ - (1 - h_fn ξ) * (d_den ξ / (den₀ ξ) ^ 2) := fun ξ hξ => by
        have hev_loc : (fun ζ : RVec d => (F u₀ (rToC ζ)).re) =ᶠ[𝓝 ξ] g_fn := by
          filter_upwards [hB_R_open.mem_nhds hξ] with ζ hζ
          rw [(hF_real_eq u₀ hu₀_I ζ hζ).1, Complex.ofReal_re]
          dsimp [g_fn, den₀, aL_fn, aR_fn, b_fn, h_fn, denR, t_pt]
          rw [ht_u0]
        rw [hev_loc.fderiv_eq]
        have hdh : HasFDerivAt h_fn (fderiv ℝ h_fn ξ) ξ :=
          (hshift_on (p u₀) hwp ξ hξ).differentiableAt.hasFDerivAt
        have hdL : HasFDerivAt aL_fn (fderiv ℝ aL_fn ξ) ξ :=
          (hshift_on (ρL u₀) hwL ξ hξ).differentiableAt.hasFDerivAt
        have hdR : HasFDerivAt aR_fn (fderiv ℝ aR_fn ξ) ξ :=
          (hshift_on (ρR u₀) hwR ξ hξ).differentiableAt.hasFDerivAt
        have hdb : HasFDerivAt b_fn (fderiv ℝ b_fn ξ) ξ :=
          (hshift_on (E u₀) hwE ξ hξ).differentiableAt.hasFDerivAt
        have hd1h := hdh.const_sub (1 : ℝ)
        have hdden : HasFDerivAt den₀ _ ξ := (hdL.fun_mul hdR).fun_add (hdb.fun_mul hd1h)
        have hden_ξ_pos : 0 < den₀ ξ := by
          have h := (hF_real_eq u₀ hu₀_I ξ hξ).2
          dsimp [denR, t_pt] at h; rw [ht_u0] at h
          exact lt_of_lt_of_le (half_pos hq₀) h
        have hdg : HasFDerivAt g_fn _ ξ := hasFDerivAt_div_real hd1h hdden hden_ξ_pos.ne'
        rw [hdg.fderiv]
        simp [d_den]
        have hinv1 : (den₀ ξ)⁻¹ = ((den₀ ξ) ^ 2)⁻¹ * den₀ ξ := by
          have : ((den₀ ξ) ^ 2)⁻¹ * den₀ ξ * den₀ ξ = 1 := by
            have h1 : ((den₀ ξ) ^ 2)⁻¹ * den₀ ξ * den₀ ξ = ((den₀ ξ) ^ 2)⁻¹ * (den₀ ξ) ^ 2 := by ring
            rw [h1, inv_mul_cancel₀ (pow_ne_zero 2 hden_ξ_pos.ne')]
          exact inv_eq_of_mul_eq_one_left this
        simp only [div_eq_mul_inv, hinv1]
        ring
      -- From hη_tan at ξ₀, deduce fderiv ℝ h_fn ξ₀ η = 0
      have hdh0_zero : fderiv ℝ h_fn ξ₀ η = 0 := by
        have h0_eq := hg_fderiv_BR ξ₀ hξ₀_BR
        rw [hη_tan, hh0_val, sub_self, zero_mul, sub_zero] at h0_eq
        have : -(fderiv ℝ h_fn ξ₀ η) = 0 := (div_eq_zero_iff.mp h0_eq.symm).resolve_right hden0_pos.ne'
        linarith
      -- Differentiate φ ξ = -(fderiv ℝ h_fn ξ η) / den₀ ξ - (1 - h_fn ξ) * ψ ξ at ξ₀
      let ψ : RVec d → ℝ := fun ξ => d_den ξ / (den₀ ξ) ^ 2
      obtain ⟨hd2_h, hval2_h⟩ := hshift_2nd (p u₀) hwp
      obtain ⟨hd2_L, _⟩ := hshift_2nd (ρL u₀) hwL
      obtain ⟨hd2_R, _⟩ := hshift_2nd (ρR u₀) hwR
      obtain ⟨hd2_b, _⟩ := hshift_2nd (E u₀) hwE
      have hdh_at : DifferentiableAt ℝ h_fn ξ₀ := (hshift_on (p u₀) hwp ξ₀ hξ₀_BR).differentiableAt
      have hdL_at : DifferentiableAt ℝ aL_fn ξ₀ := (hshift_on (ρL u₀) hwL ξ₀ hξ₀_BR).differentiableAt
      have hdR_at : DifferentiableAt ℝ aR_fn ξ₀ := (hshift_on (ρR u₀) hwR ξ₀ hξ₀_BR).differentiableAt
      have hdb_at : DifferentiableAt ℝ b_fn ξ₀ := (hshift_on (E u₀) hwE ξ₀ hξ₀_BR).differentiableAt
      have hdden_at : DifferentiableAt ℝ den₀ ξ₀ :=
        (hdL_at.mul hdR_at).add (hdb_at.mul ((differentiableAt_const 1).sub hdh_at))
      have hd_d_den_at : DifferentiableAt ℝ d_den ξ₀ :=
        ((hd2_L.mul hdR_at).add (hdL_at.mul hd2_R)).add
          ((hd2_b.mul ((differentiableAt_const 1).sub hdh_at)).add (hdb_at.mul hd2_h.neg))
      have hdden_sq_at : DifferentiableAt ℝ (fun ξ : RVec d => (den₀ ξ) ^ 2) ξ₀ := by
        have hsq : (fun ξ : RVec d => (den₀ ξ) ^ 2) = den₀ * den₀ :=
          funext fun ξ => sq (den₀ ξ)
        rw [hsq]
        exact hdden_at.mul hdden_at
      have hψ_at : DifferentiableAt ℝ ψ ξ₀ :=
        differentiableAt_div_field hd_d_den_at hdden_sq_at (pow_ne_zero 2 hden0_pos.ne')
      -- Term 1: ξ ↦ -(fderiv ℝ h_fn ξ η) / den₀ ξ
      have hd2_h' : DifferentiableAt ℝ (fun ξ : RVec d => fderiv ℝ h_fn ξ η) ξ₀ := hd2_h
      let D2h : RVec d →L[ℝ] ℝ := fderiv ℝ (fun ξ => fderiv ℝ h_fn ξ η) ξ₀
      have hterm1_fd := hasFDerivAt_div_real hd2_h'.hasFDerivAt.neg hdden_at.hasFDerivAt hden0_pos.ne'
      -- Term 2: ξ ↦ (1 - h_fn ξ) * ψ ξ
      have hterm2_fd := (hdh_at.hasFDerivAt.const_sub (1 : ℝ)).fun_mul hψ_at.hasFDerivAt
      have hev_φ : (fun ξ : RVec d => fderiv ℝ (fun ζ : RVec d => (F u₀ (rToC ζ)).re) ξ η) =ᶠ[𝓝 ξ₀]
          (fun ξ : RVec d => -(fderiv ℝ h_fn ξ η) / den₀ ξ - (1 - h_fn ξ) * ψ ξ) := by
        filter_upwards [hB_R_open.mem_nhds hξ₀_BR] with ξ hξ
        exact hg_fderiv_BR ξ hξ
      have hfull_fd := (hterm1_fd.fun_sub hterm2_fd).congr_of_eventuallyEq hev_φ
      have hval1 : (fderiv ℝ (fun ξ : RVec d => fderiv ℝ (fun ζ : RVec d => (F u₀ (rToC ζ)).re) ξ η) ξ₀) η =
          ((den₀ ξ₀) ^ 2)⁻¹ * (den₀ ξ₀ * -(D2h η)) := by
        rw [hfull_fd.fderiv]
        simp only [sub_apply, add_apply, smul_apply, neg_apply, Pi.neg_apply,
          hdh0_zero, hh0_val, smul_eq_mul]
        ring
      have hval2 : ((den₀ ξ₀) ^ 2)⁻¹ * (den₀ ξ₀ * -(D2h η)) = -(D2h η / den₀ ξ₀) := by
        have hinv0 : (den₀ ξ₀)⁻¹ = ((den₀ ξ₀) ^ 2)⁻¹ * den₀ ξ₀ := by
          have : ((den₀ ξ₀) ^ 2)⁻¹ * den₀ ξ₀ * den₀ ξ₀ = 1 := by
            have h1 : ((den₀ ξ₀) ^ 2)⁻¹ * den₀ ξ₀ * den₀ ξ₀ = ((den₀ ξ₀) ^ 2)⁻¹ * (den₀ ξ₀) ^ 2 := by ring
            rw [h1, inv_mul_cancel₀ (pow_ne_zero 2 hden0_pos.ne')]
          exact inv_eq_of_mul_eq_one_left this
        rw [div_eq_mul_inv, hinv0]
        ring
      rw [hval1, hval2, neg_mul]
      -- Use D2h η = laplaceR (fun y => p u₀ y * (dotR η (zToR y))^2) 0 ≥ covQuadZ (p u₀) η ≥ c_curv * |η|²
      have hD2h_ge : c_curv * (l2NormR η) ^ 2 ≤ D2h η := by
        dsimp [D2h]
        rw [hval2_h]
        exact (hcov_lb η).trans
          ((laplaceR_moments_at_zero hd hC_star.le hα_pos (fun y => (hnn y).2.2) hp1 hp_tail).2 η)
      have hdiv_ge : (c_curv / den₀ ξ₀) * (l2NormR η) ^ 2 ≤ D2h η / den₀ ξ₀ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hD2h_ge hden0_pos.le
      exact neg_le_neg hdiv_ge
  exact ⟨I, D, M, F, hI_open, hu₀_I, hI_nz, hD_open, hD_conn, hseg_in_D, hM_nn, hR1, hR2⟩

/-- **Proposition 3.5 (`oz:main`, Uniform real-parameter analytic continuation satisfying (R1) and
(R2)).** -/
theorem prop_3_5_analytic_continuation {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ nonzeroFieldDomain)
    {ξ₀ : RVec d} (hξ₀ : ξ₀ ∈ frontier (polarBody d u₀)) :
    ∃ (I : Set (ℝ × ℝ)) (D : Set (CVec d)) (M : ℝ) (F : (ℝ × ℝ) → CVec d → ℂ),
      IsOpen I ∧ u₀ ∈ I ∧ I ⊆ nonzeroFieldDomain ∧
      IsOpen D ∧ IsConnected D ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → rToC (t • ξ₀) ∈ D) ∧
      0 ≤ M ∧
      HasPropertyR1 d I D M F ∧
      HasPropertyR2 d u₀ ξ₀ I D F := by
  rcases lt_or_gt_of_ne hu₀.2 with hh_neg | hh_pos
  · -- Negative field: reduce to flipParam u₀ ∈ posFieldDomain via spin-flip symmetry
    have hu₀'_pos : flipParam u₀ ∈ posFieldDomain := ⟨hu₀.1, by dsimp [flipParam]; linarith⟩
    have hξ₀' : ξ₀ ∈ frontier (polarBody d (flipParam u₀)) := by
      rwa [polarBody_flipParam]
    obtain ⟨I', D, M, F', hI'_open, hu₀'_I', hI'_nz, hD_open, hD_conn, hseg, hM, hR1', hR2'⟩ :=
      prop_3_5_pos hd ext hu₀'_pos hξ₀'
    let I : Set (ℝ × ℝ) := flipParam ⁻¹' I'
    let F : (ℝ × ℝ) → CVec d → ℂ := fun u ξ => F' (flipParam u) ξ
    refine ⟨I, D, M, F, hI'_open.preimage continuous_flipParam, hu₀'_I', ?_,
      hD_open, hD_conn, hseg, hM, ?_, ?_⟩
    · intro u hu
      have hfu := hI'_nz hu
      refine ⟨hfu.1, fun h0 => hfu.2 ?_⟩
      dsimp [flipParam]; rw [h0, neg_zero]
    · refine ⟨fun u hu => hR1'.1 (flipParam u) hu,
        fun u hu => hR1'.2.1 (flipParam u) hu,
        fun u hu ξ hξ habs => ?_⟩
      have habs' : G_hat_abs_conv d (flipParam u) ξ :=
        (G_hat_abs_conv_flipParam u ξ).mpr habs
      obtain ⟨hne, hfeq⟩ := hR1'.2.2 (flipParam u) hu ξ hξ habs'
      rw [G_hat_flipParam] at hne hfeq
      exact ⟨hne, hfeq⟩
    · obtain ⟨r', hr'_pos, hr'_D, hreal', hgrad', hcurv'⟩ := hR2'
      refine ⟨r', hr'_pos, hr'_D, fun u hu ξ hξ => ?_, hgrad', hcurv'⟩
      obtain ⟨him, hint, hfr⟩ := hreal' (flipParam u) hu ξ hξ
      rw [polarBody_flipParam] at hint hfr
      exact ⟨him, hint, hfr⟩
  · -- Positive field: apply prop_3_5_pos directly
    exact prop_3_5_pos hd ext ⟨hu₀.1, hh_pos⟩ hξ₀

end IsingAnalyticMass
