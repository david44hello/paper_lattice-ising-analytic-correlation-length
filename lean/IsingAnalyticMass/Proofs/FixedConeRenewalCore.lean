-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core
public import IsingAnalyticMass.Proofs.ClusterComparison
import IsingAnalyticMass.External.IsingModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

public section

namespace IsingAnalyticMass.FixedConeRenewalInternal

open Filter Topology ProbabilityTheory Set
open scoped BigOperators ENNReal


/-! ### Section 1.1: Vector, Norm, Dot-Product, and Lattice Summability Helpers -/

private lemma ite_true {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

private lemma ite_false {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

lemma zToR_zero {d : ℕ} : zToR (0 : ZLat d) = 0 := by
  funext i; simp [zToR]

lemma zToR_add {d : ℕ} (x y : ZLat d) : zToR (x + y) = zToR x + zToR y := by
  funext i; simp [zToR]

lemma zToR_sub {d : ℕ} (x y : ZLat d) : zToR (x - y) = zToR x - zToR y := by
  funext i; simp [zToR]

lemma zToR_neg {d : ℕ} (x : ZLat d) : zToR (-x) = -zToR x := by
  funext i; simp [zToR]

private lemma zToR_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ZLat d) :
    zToR (∑ k ∈ s, f k) = ∑ k ∈ s, zToR (f k) := by
  funext i; simp [zToR]

private lemma zToR_injective {d : ℕ} : Function.Injective (@zToR d) := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun h i)

private lemma dotR_comm {d : ℕ} (x y : RVec d) : dotR x y = dotR y x := by
  unfold dotR; refine Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma dotR_zero_right {d : ℕ} (x : RVec d) : dotR x 0 = 0 := by
  simp [dotR]

private lemma dotR_zero_left {d : ℕ} (x : RVec d) : dotR 0 x = 0 := by
  simp [dotR]

lemma dotR_add_right {d : ℕ} (x y z : RVec d) :
    dotR x (y + z) = dotR x y + dotR x z := by
  unfold dotR; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply]; ring

lemma dotR_add_left {d : ℕ} (x y z : RVec d) :
    dotR (x + y) z = dotR x z + dotR y z := by
  rw [dotR_comm, dotR_add_right, dotR_comm z x, dotR_comm z y]

lemma dotR_sub_right {d : ℕ} (x y z : RVec d) :
    dotR x (y - z) = dotR x y - dotR x z := by
  unfold dotR; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp [Pi.sub_apply]; ring

private lemma dotR_sub_left {d : ℕ} (x y z : RVec d) :
    dotR (x - y) z = dotR x z - dotR y z := by
  rw [dotR_comm, dotR_sub_right, dotR_comm z x, dotR_comm z y]

lemma dotR_neg_right {d : ℕ} (x y : RVec d) : dotR x (-y) = -dotR x y := by
  unfold dotR; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by simp

private lemma dotR_neg_left {d : ℕ} (x y : RVec d) : dotR (-x) y = -dotR x y := by
  rw [dotR_comm, dotR_neg_right, dotR_comm]

lemma dotR_smul_left {d : ℕ} (c : ℝ) (x y : RVec d) :
    dotR (c • x) y = c * dotR x y := by
  unfold dotR; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring

lemma dotR_smul_right {d : ℕ} (c : ℝ) (x y : RVec d) :
    dotR x (c • y) = c * dotR x y := by
  rw [dotR_comm, dotR_smul_left, dotR_comm]

private lemma dotR_sum_right {d : ℕ} {ι : Type*} (x : RVec d) (s : Finset ι) (f : ι → RVec d) :
    dotR x (∑ k ∈ s, f k) = ∑ k ∈ s, dotR x (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotR_zero_right]
  | @insert a s ha ih => rw [Finset.sum_insert ha, dotR_add_right, ih, Finset.sum_insert ha]

private lemma dotR_self_eq_sq {d : ℕ} (x : RVec d) : dotR x x = (l2NormR x) ^ 2 := by
  unfold dotR l2NormR
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))]
  refine Finset.sum_congr rfl fun i _ => (sq (x i)).symm

lemma l2NormR_nonneg {d : ℕ} (x : RVec d) : 0 ≤ l2NormR x :=
  Real.sqrt_nonneg _

lemma l2NormR_zero {d : ℕ} : l2NormR (0 : RVec d) = 0 := by
  simp [l2NormR]

private lemma l2NormR_eq_zero_iff {d : ℕ} (x : RVec d) : l2NormR x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsum : ∑ i : Fin d, (x i) ^ 2 = 0 := by
      have hsq : (l2NormR x) ^ 2 = 0 := by rw [h]; ring
      rwa [l2NormR, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))] at hsq
    funext i
    have hle := Finset.single_le_sum (f := fun j : Fin d => (x j) ^ 2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (x i)])
  · rintro rfl; exact l2NormR_zero

lemma l2NormR_pos_of_ne_zero {d : ℕ} {x : RVec d} (hx : x ≠ 0) : 0 < l2NormR x :=
  lt_of_le_of_ne (l2NormR_nonneg x) (fun h => hx ((l2NormR_eq_zero_iff x).mp h.symm))

lemma l2NormR_neg {d : ℕ} (x : RVec d) : l2NormR (-x) = l2NormR x := by
  unfold l2NormR; simp

lemma l2NormR_smul {d : ℕ} (c : ℝ) (x : RVec d) :
    l2NormR (c • x) = |c| * l2NormR x := by
  unfold l2NormR
  have h : ∑ i : Fin d, (c * x i) ^ 2 = c ^ 2 * ∑ i : Fin d, (x i) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  change Real.sqrt (∑ i : Fin d, (c * x i) ^ 2) = _
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma abs_dotR_le {d : ℕ} (x y : RVec d) :
    |dotR x y| ≤ l2NormR x * l2NormR y := by
  have h1 : 0 ≤ ∑ i : Fin d, (x i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin d, (y i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : (∑ i : Fin d, |x i| * |y i|) ^ 2 ≤
      (∑ i : Fin d, |x i| ^ 2) * (∑ i : Fin d, |y i| ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |x i|) (fun i => |y i|)
  simp only [sq_abs] at hcs
  have habs : |dotR x y| ≤ ∑ i : Fin d, |x i| * |y i| := by
    unfold dotR
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _)
  unfold l2NormR
  rw [← Real.sqrt_mul h1]
  exact habs.trans (Real.le_sqrt_of_sq_le hcs)

lemma l2NormR_add_le {d : ℕ} (x y : RVec d) :
    l2NormR (x + y) ≤ l2NormR x + l2NormR y := by
  have hnn : 0 ≤ l2NormR x + l2NormR y := add_nonneg (l2NormR_nonneg x) (l2NormR_nonneg y)
  rw [← Real.sqrt_sq hnn]
  unfold l2NormR
  apply Real.sqrt_le_sqrt
  have h1 : ∑ i : Fin d, ((x + y) i) ^ 2 =
      (∑ i : Fin d, (x i) ^ 2) + 2 * dotR x y + (∑ i : Fin d, (y i) ^ 2) := by
    unfold dotR
    have : ∑ i : Fin d, ((x + y) i) ^ 2 =
        ∑ i : Fin d, ((x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2) :=
      Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcs : dotR x y ≤ l2NormR x * l2NormR y := (le_abs_self _).trans (abs_dotR_le x y)
  unfold l2NormR at hcs
  rw [h1, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i)),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (y i))]
  linarith

lemma abs_coord_le_l2NormR {d : ℕ} (x : RVec d) (i : Fin d) :
    |x i| ≤ l2NormR x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin d => (x j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private lemma pi_norm_le_l2NormR {d : ℕ} (x : RVec d) : ‖x‖ ≤ l2NormR x := by
  rw [pi_norm_le_iff_of_nonneg (l2NormR_nonneg x)]
  intro i
  simpa [Real.norm_eq_abs] using abs_coord_le_l2NormR x i

lemma l2NormR_le_sqrt_mul_pi_norm {d : ℕ} (x : RVec d) :
    l2NormR x ≤ Real.sqrt (d : ℝ) * ‖x‖ := by
  have hnn : 0 ≤ Real.sqrt (d : ℝ) * ‖x‖ := by positivity
  rw [← Real.sqrt_sq hnn]
  unfold l2NormR
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin d, (x i) ^ 2
      ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : |x i| ≤ |‖x‖| := by
          rw [abs_of_nonneg (norm_nonneg x)]
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        exact sq_le_sq.mpr hi
    _ = (Real.sqrt (d : ℝ) * ‖x‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg d)]

private lemma l1NormZ_eq_l1NormR {d : ℕ} (x : ZLat d) :
    (l1NormZ x : ℝ) = l1NormR (zToR x) := by
  unfold l1NormZ l1NormR zToR
  push_cast
  refine Finset.sum_congr rfl fun i _ => by
    rw [← Int.cast_abs]
    exact congrArg Int.cast (Int.natCast_natAbs (x i))

private lemma l2NormR_le_l1NormR {d : ℕ} (x : RVec d) : l2NormR x ≤ l1NormR x := by
  have hnn : 0 ≤ l1NormR x := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [← Real.sqrt_sq hnn]
  unfold l2NormR l1NormR
  apply Real.sqrt_le_sqrt
  calc ∑ i : Fin d, (x i) ^ 2
      = ∑ i : Fin d, |x i| ^ 2 := Finset.sum_congr rfl fun i _ => (sq_abs _).symm
    _ ≤ (∑ i : Fin d, |x i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

private lemma l1NormR_le_sqrt_mul_l2NormR {d : ℕ} (x : RVec d) :
    l1NormR x ≤ Real.sqrt (d : ℝ) * l2NormR x := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) (fun i => |x i|)
  have h1 : (∑ i : Fin d, (1 : ℝ) * |x i|) = l1NormR x := by simp [l1NormR]
  have h2 : (∑ _i : Fin d, (1 : ℝ) ^ 2) = (d : ℝ) := by simp
  have h3 : (∑ i : Fin d, |x i| ^ 2) = ∑ i : Fin d, (x i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => sq_abs _
  rw [h1, h2, h3] at hcs
  unfold l2NormR
  rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
  exact Real.le_sqrt_of_sq_le hcs

lemma one_le_l2NormR_zToR {d : ℕ} {x : ZLat d} (hx : x ≠ 0) :
    1 ≤ l2NormR (zToR x) := by
  have hex : ∃ i : Fin d, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  rcases hex with ⟨i, hi⟩
  have h1 : (1 : ℝ) ≤ |zToR x i| := by
    dsimp [zToR]
    have : (1 : ℤ) ≤ |x i| := Int.one_le_abs hi
    exact_mod_cast this
  exact h1.trans (abs_coord_le_l2NormR (zToR x) i)

private lemma continuous_l2NormR {d : ℕ} : Continuous (@l2NormR d) := by
  unfold l2NormR; fun_prop

private lemma continuous_dotR_left {d : ℕ} (y : RVec d) : Continuous (fun x : RVec d => dotR x y) := by
  unfold dotR; fun_prop

private lemma continuous_dotR_right {d : ℕ} (x : RVec d) : Continuous (fun y : RVec d => dotR x y) := by
  unfold dotR; fun_prop

private lemma unitSphere_nonempty {d : ℕ} (hd : 1 ≤ d) : (unitSphere d).Nonempty := by
  refine ⟨Pi.single ⟨0, by omega⟩ 1, ?_⟩
  change ∑ i : Fin d, ((Pi.single ⟨0, by omega⟩ (1 : ℝ) : RVec d) i) ^ 2 = 1
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma isCompact_unitSphere {d : ℕ} : IsCompact (unitSphere d) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · unfold unitSphere
    exact isClosed_eq (by fun_prop) continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : RVec d)]
    refine ⟨1, fun s hs => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : l2NormR s = 1 := by
      unfold l2NormR; rw [hs, Real.sqrt_one]
    exact (pi_norm_le_l2NormR s).trans_eq hnorm

private lemma unitSphere_l2NormR {d : ℕ} {s : RVec d} (hs : s ∈ unitSphere d) : l2NormR s = 1 := by
  unfold l2NormR; rw [hs, Real.sqrt_one]

private lemma unitSphere_ne_zero {d : ℕ} {s : RVec d} (hs : s ∈ unitSphere d) : s ≠ 0 := by
  intro h; have := unitSphere_l2NormR hs; rw [h, l2NormR_zero] at this; norm_num at this

private lemma normalize_mem_unitSphere {d : ℕ} {x : RVec d} (hx : x ≠ 0) :
    (l2NormR x)⁻¹ • x ∈ unitSphere d := by
  change ∑ i : Fin d, ((l2NormR x)⁻¹ * x i) ^ 2 = 1
  have hpos : 0 < l2NormR x := l2NormR_pos_of_ne_zero hx
  have hsq : (l2NormR x) ^ 2 = ∑ i : Fin d, (x i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
  calc ∑ i : Fin d, ((l2NormR x)⁻¹ * x i) ^ 2
      = ((l2NormR x) ^ 2)⁻¹ * ∑ i : Fin d, (x i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = 1 := by rw [← hsq, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]

/-! ### Lattice Exponential Summability and Convolution Inequalities -/

private lemma summable_int_exp_neg {c : ℝ} (hc : 0 < c) :
    Summable (fun z : ℤ => Real.exp (-c * (z.natAbs : ℝ))) := by
  let r : ℝ := Real.exp (-c)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have heq : (fun z : ℤ => Real.exp (-c * (z.natAbs : ℝ))) = fun z : ℤ => r ^ z.natAbs := by
    funext z; dsimp [r]; rw [← Real.exp_natCast_mul, mul_comm]
  rw [heq]
  have hpos_part : Summable (fun z : ℤ => if 0 ≤ z then r ^ z.natAbs else 0) := by
    refine (Function.Injective.summable_iff Nat.cast_injective ?_).mp
      (hgeom.congr fun n => by simp)
    intro z hz
    split_ifs with h0
    · exfalso; exact hz ⟨z.natAbs, Int.natAbs_of_nonneg h0⟩
    · rfl
  have hneg_part : Summable (fun z : ℤ => if z < 0 then r ^ z.natAbs else 0) := by
    have hinj : Function.Injective Int.negSucc := fun _ _ h => Int.negSucc.inj h
    refine (Function.Injective.summable_iff hinj ?_).mp
      ((hgeom.mul_left r).congr fun n => by simp [pow_succ'])
    intro z hz
    split_ifs with hlt
    · exfalso
      cases z with
      | ofNat n => exact absurd (Int.natCast_nonneg n) (not_le.mpr hlt)
      | negSucc n => exact hz ⟨n, rfl⟩
    · rfl
  refine (hpos_part.add hneg_part).congr fun z => ?_
  by_cases h0 : 0 ≤ z
  · have hnot : ¬ z < 0 := not_lt.mpr h0
    simp [h0, hnot]
  · have hlt : z < 0 := not_le.mp h0
    simp [h0, hlt]

private def finConsIntEquiv (k : ℕ) : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) where
  toFun x := (x 0, fun i => x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv _x := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv _p := Prod.ext rfl rfl

private lemma summable_exp_neg_l1NormZ :
    ∀ {k : ℕ} {c : ℝ}, 0 < c →
      Summable (fun x : ZLat k => Real.exp (-c * (l1NormZ x : ℝ)))
  | 0, _, _ => (hasSum_fintype _).summable
  | k + 1, c, hc => by
    have h1 := summable_int_exp_neg hc
    have h2 := summable_exp_neg_l1NormZ (k := k) hc
    have hprod : Summable (fun p : ℤ × ZLat k =>
        Real.exp (-c * (p.1.natAbs : ℝ)) * Real.exp (-c * (l1NormZ p.2 : ℝ))) :=
      Summable.mul_of_nonneg h1 h2 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    refine ((finConsIntEquiv k).summable_iff.mpr hprod).congr fun x => ?_
    dsimp [finConsIntEquiv]
    rw [← Real.exp_add]
    congr 1
    unfold l1NormZ
    rw [Fin.sum_univ_succ]
    push_cast
    ring

lemma summable_exp_neg_l2NormR {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable (fun x : ZLat d => Real.exp (-c * l2NormR (zToR x))) := by
  by_cases hd0 : d = 0
  · subst hd0; exact (hasSum_fintype _).summable
  · have hsqrt : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0))
    have hc' : 0 < c / Real.sqrt (d : ℝ) := div_pos hc hsqrt
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun x => ?_)
      (summable_exp_neg_l1NormZ hc')
    apply Real.exp_le_exp.mpr
    have hl1 : (l1NormZ x : ℝ) / Real.sqrt (d : ℝ) ≤ l2NormR (zToR x) := by
      rw [div_le_iff₀ hsqrt, l1NormZ_eq_l1NormR, mul_comm]
      exact l1NormR_le_sqrt_mul_l2NormR (zToR x)
    have : -(c / Real.sqrt (d : ℝ)) * (l1NormZ x : ℝ) = -c * ((l1NormZ x : ℝ) / Real.sqrt (d : ℝ)) := by
      ring
    rw [this]
    nlinarith

@[expose] def zLatShearEquiv (d : ℕ) : ZLat d × ZLat d ≃ ZLat d × ZLat d where
  toFun p := (p.2, p.1 - p.2)
  invFun q := (q.1 + q.2, q.1)
  left_inv _p := Prod.ext (add_sub_cancel _ _) rfl
  right_inv _q := Prod.ext rfl (add_sub_cancel_left _ _)

lemma tsum_exp_mul_convZ_le {d : ℕ} {f g : ZLat d → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν) (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y)
    (hf : Summable (fun y : ZLat d => Real.exp (ν * l2NormR (zToR y)) * f y))
    (hg : Summable (fun y : ZLat d => Real.exp (ν * l2NormR (zToR y)) * g y)) :
    (∀ x, 0 ≤ convZ f g x) ∧
    Summable (fun x : ZLat d => Real.exp (ν * l2NormR (zToR x)) * convZ f g x) ∧
    (∑' x : ZLat d, Real.exp (ν * l2NormR (zToR x)) * convZ f g x) ≤
      (∑' y : ZLat d, Real.exp (ν * l2NormR (zToR y)) * f y) *
      (∑' z : ZLat d, Real.exp (ν * l2NormR (zToR z)) * g z) := by
  let F : ZLat d → ℝ := fun y => Real.exp (ν * l2NormR (zToR y)) * f y
  let G : ZLat d → ℝ := fun z => Real.exp (ν * l2NormR (zToR z)) * g z
  have hF_nn : ∀ y, 0 ≤ F y := fun y => mul_nonneg (Real.exp_pos _).le (hf_nn y)
  have hG_nn : ∀ z, 0 ≤ G z := fun z => mul_nonneg (Real.exp_pos _).le (hg_nn z)
  have hFG_prod : Summable (fun q : ZLat d × ZLat d => F q.1 * G q.2) :=
    Summable.mul_of_nonneg hf hg hF_nn hG_nn
  have hFG_shear : Summable (fun p : ZLat d × ZLat d => F p.2 * G (p.1 - p.2)) :=
    (zLatShearEquiv d).summable_iff.mpr hFG_prod
  have hbound : ∀ x y : ZLat d,
      Real.exp (ν * l2NormR (zToR x)) * (f y * g (x - y)) ≤ F y * G (x - y) := by
    intro x y
    dsimp [F, G]
    have htri : l2NormR (zToR x) ≤ l2NormR (zToR y) + l2NormR (zToR (x - y)) := by
      have : zToR x = zToR y + zToR (x - y) := by rw [← zToR_add, add_sub_cancel]
      rw [this]; exact l2NormR_add_le _ _
    have hexp : Real.exp (ν * l2NormR (zToR x)) ≤
        Real.exp (ν * l2NormR (zToR y)) * Real.exp (ν * l2NormR (zToR (x - y))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (ν * l2NormR (zToR x)) * (f y * g (x - y))
        ≤ (Real.exp (ν * l2NormR (zToR y)) * Real.exp (ν * l2NormR (zToR (x - y)))) *
            (f y * g (x - y)) :=
          mul_le_mul_of_nonneg_right hexp (mul_nonneg (hf_nn y) (hg_nn (x - y)))
      _ = (Real.exp (ν * l2NormR (zToR y)) * f y) *
          (Real.exp (ν * l2NormR (zToR (x - y))) * g (x - y)) := by ring
  have hconv_nn : ∀ x, 0 ≤ convZ f g x := fun x =>
    tsum_nonneg fun y => mul_nonneg (hf_nn y) (hg_nn (x - y))
  have hrow_FG : ∀ x : ZLat d, Summable (fun y : ZLat d => F y * G (x - y)) :=
    fun x => hFG_shear.prod_factor x
  have hrow_fg : ∀ x : ZLat d,
      Summable (fun y : ZLat d => Real.exp (ν * l2NormR (zToR x)) * (f y * g (x - y))) :=
    fun x => Summable.of_nonneg_of_le
      (fun y => mul_nonneg (Real.exp_pos _).le (mul_nonneg (hf_nn y) (hg_nn (x - y))))
      (hbound x) (hrow_FG x)
  have hsum_FG_x : Summable (fun x : ZLat d => ∑' y : ZLat d, F y * G (x - y)) :=
    (hFG_shear.hasSum.prod_fiberwise fun x => (hrow_FG x).hasSum).summable
  have hrow_le : ∀ x : ZLat d,
      Real.exp (ν * l2NormR (zToR x)) * convZ f g x ≤ ∑' y : ZLat d, F y * G (x - y) := by
    intro x
    unfold convZ
    rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (hbound x) (hrow_fg x) (hrow_FG x)
  have hsum_conv : Summable (fun x : ZLat d => Real.exp (ν * l2NormR (zToR x)) * convZ f g x) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg (Real.exp_pos _).le (hconv_nn x))
      hrow_le hsum_FG_x
  refine ⟨hconv_nn, hsum_conv, ?_⟩
  calc ∑' x : ZLat d, Real.exp (ν * l2NormR (zToR x)) * convZ f g x
      ≤ ∑' x : ZLat d, ∑' y : ZLat d, F y * G (x - y) :=
        Summable.tsum_le_tsum hrow_le hsum_conv hsum_FG_x
    _ = ∑' p : ZLat d × ZLat d, F p.2 * G (p.1 - p.2) := (hFG_shear.tsum_prod' hrow_FG).symm
    _ = ∑' _q : ZLat d × ZLat d, F _q.1 * G _q.2 :=
        (zLatShearEquiv d).tsum_eq (fun q : ZLat d × ZLat d => F q.1 * G q.2)
    _ = (∑' y : ZLat d, F y) * (∑' z : ZLat d, G z) :=
        (tsum_mul_tsum_of_summable_norm
          (hf.congr fun y => (Real.norm_of_nonneg (hF_nn y)).symm)
          (hg.congr fun z => (Real.norm_of_nonneg (hG_nn z)).symm)).symm

lemma tsum_exp_mul_iterConvZ_le {d : ℕ} {p : ZLat d → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν) (hp_nn : ∀ y, 0 ≤ p y)
    (hp : Summable (fun y : ZLat d => Real.exp (ν * l2NormR (zToR y)) * p y)) :
    ∀ M : ℕ,
      (∀ x, 0 ≤ iterConvZ p M x) ∧
      Summable (fun x : ZLat d => Real.exp (ν * l2NormR (zToR x)) * iterConvZ p M x) ∧
      (∑' x : ZLat d, Real.exp (ν * l2NormR (zToR x)) * iterConvZ p M x) ≤
        (∑' y : ZLat d, Real.exp (ν * l2NormR (zToR y)) * p y) ^ M
  | 0 => by
    have hsingle : HasSum (fun x : ZLat d =>
        Real.exp (ν * l2NormR (zToR x)) * iterConvZ p 0 x) 1 := by
      have h0 : Real.exp (ν * l2NormR (zToR (0 : ZLat d))) * iterConvZ p 0 0 = 1 := by
        simp [iterConvZ, zToR_zero, l2NormR_zero]
      rw [← h0]
      refine hasSum_single (0 : ZLat d) fun x hx => ?_
      simp [iterConvZ, hx]
    refine ⟨fun x => by unfold iterConvZ; split_ifs <;> norm_num, hsingle.summable, ?_⟩
    rw [hsingle.tsum_eq, pow_zero]
  | M + 1 => by
    rcases tsum_exp_mul_iterConvZ_le hν hp_nn hp M with ⟨hnnM, hsumM, hleM⟩
    rcases tsum_exp_mul_convZ_le hν hnnM hp_nn hsumM hp with ⟨hnn1, hsum1, hle1⟩
    refine ⟨hnn1, hsum1, ?_⟩
    change (∑' x : ZLat d, Real.exp (ν * l2NormR (zToR x)) * convZ (iterConvZ p M) p x) ≤ _
    rw [pow_succ]
    exact hle1.trans (mul_le_mul_of_nonneg_right hleM
      (tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hp_nn y)))

/-! ### Section 1.2: Dual Gauge, Polar Body, Rescaled Boundary Point, and Cone `Y` -/

@[expose] noncomputable def tauDual (d : ℕ) (u : ℝ × ℝ) (ξ : RVec d) : ℝ :=
  sSup {r : ℝ | ∃ s ∈ unitSphere d, r = dotR ξ s / tau d u s}

private lemma rescaledBoundaryPt_eq_tauDual (d : ℕ) (u : ℝ × ℝ) (ξ₀ : RVec d) :
    rescaledBoundaryPt d u ξ₀ = (tauDual d u ξ₀)⁻¹ • ξ₀ := rfl

lemma tauDual_props {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain)
    {c_Q C_Q : ℝ} (hc_Q : 0 < c_Q) (hC_Q : 0 < C_Q)
    (htau_bounds : ∀ x : RVec d, c_Q * l2NormR x ≤ tau d u x ∧ tau d u x ≤ C_Q * l2NormR x)
    (_htau_cont : Continuous (tau d u)) :
    let S_sph := unitSphere d
    (∀ ξ : RVec d,
      BddAbove {r : ℝ | ∃ s ∈ S_sph, r = dotR ξ s / tau d u s} ∧
      ({r : ℝ | ∃ s ∈ S_sph, r = dotR ξ s / tau d u s}).Nonempty ∧
      l2NormR ξ / C_Q ≤ tauDual d u ξ ∧
      tauDual d u ξ ≤ l2NormR ξ / c_Q) ∧
    (∀ (c : ℝ), 0 ≤ c → ∀ ξ : RVec d, tauDual d u (c • ξ) = c * tauDual d u ξ) ∧
    Continuous (tauDual d u) ∧
    (∀ ξ : RVec d, ξ ∈ polarBody d u ↔ tauDual d u ξ ≤ 1) ∧
    (∀ ξ : RVec d, ξ ∈ interior (polarBody d u) ↔ tauDual d u ξ < 1) ∧
    (∀ ξ : RVec d, ξ ∈ frontier (polarBody d u) ↔ tauDual d u ξ = 1) := by
  intro S_sph
  have hS_ne : S_sph.Nonempty := unitSphere_nonempty (by omega)
  have hnorm := ext.ott_thm12_tau_norm u hu
  have htau_sph : ∀ s ∈ S_sph, c_Q ≤ tau d u s ∧ tau d u s ≤ C_Q := by
    intro s hs
    have h1 := htau_bounds s
    rwa [unitSphere_l2NormR hs, mul_one, mul_one] at h1
  have hbasic : ∀ ξ : RVec d,
      BddAbove {r : ℝ | ∃ s ∈ S_sph, r = dotR ξ s / tau d u s} ∧
      ({r : ℝ | ∃ s ∈ S_sph, r = dotR ξ s / tau d u s}).Nonempty ∧
      l2NormR ξ / C_Q ≤ tauDual d u ξ ∧
      tauDual d u ξ ≤ l2NormR ξ / c_Q := by
    intro ξ
    have hbdd : BddAbove {r : ℝ | ∃ s ∈ S_sph, r = dotR ξ s / tau d u s} := by
      refine ⟨l2NormR ξ / c_Q, ?_⟩
      rintro r ⟨s, hs, rfl⟩
      have hdot : dotR ξ s ≤ l2NormR ξ := by
        have := (le_abs_self _).trans (abs_dotR_le ξ s)
        rwa [unitSphere_l2NormR hs, mul_one] at this
      have hts : c_Q ≤ tau d u s := (htau_sph s hs).1
      exact div_le_div₀ (l2NormR_nonneg ξ) hdot hc_Q hts
    rcases hS_ne with ⟨s₀, hs₀⟩
    have hne : ({r : ℝ | ∃ s ∈ S_sph, r = dotR ξ s / tau d u s}).Nonempty :=
      ⟨dotR ξ s₀ / tau d u s₀, s₀, hs₀, rfl⟩
    have hup : tauDual d u ξ ≤ l2NormR ξ / c_Q := by
      refine csSup_le hne ?_
      rintro r ⟨s, hs, rfl⟩
      have hdot : dotR ξ s ≤ l2NormR ξ := by
        have := (le_abs_self _).trans (abs_dotR_le ξ s)
        rwa [unitSphere_l2NormR hs, mul_one] at this
      exact div_le_div₀ (l2NormR_nonneg ξ) hdot hc_Q (htau_sph s hs).1
    have hlow : l2NormR ξ / C_Q ≤ tauDual d u ξ := by
      by_cases hξ : ξ = 0
      · subst hξ
        rw [l2NormR_zero, zero_div]
        have hs0_neg : -s₀ ∈ S_sph := by
          unfold S_sph unitSphere at hs₀ ⊢; simpa using hs₀
        exact le_csSup_of_le hbdd ⟨s₀, hs₀, rfl⟩ (by simp [dotR_zero_left])
      · let s_ξ := (l2NormR ξ)⁻¹ • ξ
        have hs_ξ : s_ξ ∈ S_sph := normalize_mem_unitSphere hξ
        have hpos : 0 < l2NormR ξ := l2NormR_pos_of_ne_zero hξ
        have hval : dotR ξ s_ξ = l2NormR ξ := by
          dsimp [s_ξ]; rw [dotR_smul_right, dotR_self_eq_sq, sq, inv_mul_cancel_left₀ hpos.ne']
        refine le_csSup_of_le hbdd ⟨s_ξ, hs_ξ, rfl⟩ ?_
        rw [hval]
        exact div_le_div_of_nonneg_left hpos.le (lt_of_lt_of_le hc_Q (htau_sph s_ξ hs_ξ).1)
          (htau_sph s_ξ hs_ξ).2
    exact ⟨hbdd, hne, hlow, hup⟩
  have hsmul : ∀ (c : ℝ), 0 ≤ c → ∀ ξ : RVec d, tauDual d u (c • ξ) = c * tauDual d u ξ := by
    intro c hc ξ
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp only [zero_smul, zero_mul]
      exact le_antisymm (by simpa [l2NormR_zero] using (hbasic 0).2.2.2)
        (by simpa [l2NormR_zero] using (hbasic 0).2.2.1)
    · apply le_antisymm
      · refine csSup_le (hbasic (c • ξ)).2.1 ?_
        rintro r ⟨s, hs, rfl⟩
        rw [dotR_smul_left, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_csSup (hbasic ξ).1 ⟨s, hs, rfl⟩) hc_pos.le
      · rw [← le_div_iff₀' hc_pos]
        refine csSup_le (hbasic ξ).2.1 ?_
        rintro r ⟨s, hs, rfl⟩
        rw [le_div_iff₀' hc_pos, ← mul_div_assoc, ← dotR_smul_left]
        exact le_csSup (hbasic (c • ξ)).1 ⟨s, hs, rfl⟩
  have hlip : ∀ ξ₁ ξ₂ : RVec d, |tauDual d u ξ₁ - tauDual d u ξ₂| ≤ l2NormR (ξ₁ - ξ₂) / c_Q := by
    intro ξ₁ ξ₂
    have h1 : ∀ a b : RVec d, tauDual d u a - tauDual d u b ≤ l2NormR (a - b) / c_Q := by
      intro a b
      rw [sub_le_iff_le_add]
      refine csSup_le (hbasic a).2.1 ?_
      rintro r ⟨s, hs, rfl⟩
      have hsplit : dotR a s / tau d u s = dotR b s / tau d u s + dotR (a - b) s / tau d u s := by
        rw [← add_div, ← dotR_add_left, add_sub_cancel]
      have hdiff : dotR (a - b) s / tau d u s ≤ l2NormR (a - b) / c_Q := by
        have hdot : dotR (a - b) s ≤ l2NormR (a - b) := by
          have := (le_abs_self _).trans (abs_dotR_le (a - b) s)
          rwa [unitSphere_l2NormR hs, mul_one] at this
        exact div_le_div₀ (l2NormR_nonneg _) hdot hc_Q (htau_sph s hs).1
      have hcs : dotR b s / tau d u s ≤ tauDual d u b := le_csSup (hbasic b).1 ⟨s, hs, rfl⟩
      linarith
    rw [abs_sub_le_iff]
    refine ⟨h1 ξ₁ ξ₂, ?_⟩
    have hswap : l2NormR (ξ₂ - ξ₁) = l2NormR (ξ₁ - ξ₂) := by
      rw [← neg_sub ξ₁ ξ₂, l2NormR_neg]
    exact (h1 ξ₂ ξ₁).trans_eq (by rw [hswap])
  have hcont : Continuous (tauDual d u) := by
    rw [Metric.continuous_iff]
    intro ξ ε hε
    have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    refine ⟨ε * c_Q / (2 * Real.sqrt (d : ℝ)), by positivity, fun η hη => ?_⟩
    rw [Real.dist_eq]
    have hdist : ‖η - ξ‖ < ε * c_Q / (2 * Real.sqrt (d : ℝ)) := by
      simpa [dist_eq_norm] using hη
    have hl2 : l2NormR (η - ξ) ≤ Real.sqrt (d : ℝ) * ‖η - ξ‖ := l2NormR_le_sqrt_mul_pi_norm (η - ξ)
    calc |tauDual d u η - tauDual d u ξ|
        ≤ l2NormR (η - ξ) / c_Q := hlip η ξ
      _ ≤ (Real.sqrt (d : ℝ) * ‖η - ξ‖) / c_Q := div_le_div_of_nonneg_right hl2 hc_Q.le
      _ < (Real.sqrt (d : ℝ) * (ε * c_Q / (2 * Real.sqrt (d : ℝ)))) / c_Q := by
          gcongr
      _ = ε / 2 := by field_simp [hd_pos.ne', hc_Q.ne']
      _ < ε := by linarith
  have hpolar : ∀ ξ : RVec d, ξ ∈ polarBody d u ↔ tauDual d u ξ ≤ 1 := by
    intro ξ
    change (∀ x : RVec d, dotR ξ x ≤ tau d u x) ↔ tauDual d u ξ ≤ 1
    constructor
    · intro h
      refine csSup_le (hbasic ξ).2.1 ?_
      rintro r ⟨s, hs, rfl⟩
      exact (div_le_one (lt_of_lt_of_le hc_Q (htau_sph s hs).1)).mpr (h s)
    · intro h x
      by_cases hx : x = 0
      · subst hx; rw [dotR_zero_right, (hnorm.2.1 0).mpr rfl]
      · let s := (l2NormR x)⁻¹ • x
        have hs : s ∈ S_sph := normalize_mem_unitSphere hx
        have hpos : 0 < l2NormR x := l2NormR_pos_of_ne_zero hx
        have hx_eq : x = l2NormR x • s := by
          dsimp [s]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
        have hs_le : dotR ξ s ≤ tau d u s := by
          have hr : dotR ξ s / tau d u s ≤ 1 :=
            (le_csSup (hbasic ξ).1 ⟨s, hs, rfl⟩).trans h
          exact (div_le_one (lt_of_lt_of_le hc_Q (htau_sph s hs).1)).mp hr
        rw [hx_eq, dotR_smul_right, hnorm.2.2.1, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_left hs_le hpos.le
  have hpolar_eq : polarBody d u = {ξ : RVec d | tauDual d u ξ ≤ 1} := Set.ext hpolar
  have hclosed : IsClosed (polarBody d u) := by
    rw [hpolar_eq]; exact isClosed_le hcont continuous_const
  have hint : ∀ ξ : RVec d, ξ ∈ interior (polarBody d u) ↔ tauDual d u ξ < 1 := by
    intro ξ
    constructor
    · intro hξ
      by_cases h0 : ξ = 0
      · subst h0
        have : tauDual d u 0 = 0 := le_antisymm
          (by simpa [l2NormR_zero] using (hbasic 0).2.2.2)
          (by simpa [l2NormR_zero] using (hbasic 0).2.2.1)
        rw [this]; norm_num
      · obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior ξ hξ
        have hpos_norm : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
        let ε := r / (2 * ‖ξ‖)
        have hε_pos : 0 < ε := div_pos hr_pos (mul_pos (by norm_num) hpos_norm)
        have hmem_ball : (1 + ε) • ξ ∈ Metric.ball ξ r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have : (1 + ε) • ξ - ξ = ε • ξ := by ext i; simp; ring
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
          dsimp [ε]; field_simp [hpos_norm.ne']; linarith
        have hmem_W : (1 + ε) • ξ ∈ polarBody d u := interior_subset (hball hmem_ball)
        rw [hpolar, hsmul (1 + ε) (by positivity)] at hmem_W
        have htd_pos : 0 < tauDual d u ξ :=
          lt_of_lt_of_le (div_pos (l2NormR_pos_of_ne_zero h0) hC_Q) (hbasic ξ).2.2.1
        nlinarith
    · intro hlt
      have hopen : IsOpen {η : RVec d | tauDual d u η < 1} := isOpen_lt hcont continuous_const
      have hsub : {η : RVec d | tauDual d u η < 1} ⊆ polarBody d u :=
        fun η hη => (hpolar η).mpr (LT.lt.le hη)
      exact interior_maximal hsub hopen hlt
  have hfront : ∀ ξ : RVec d, ξ ∈ frontier (polarBody d u) ↔ tauDual d u ξ = 1 := by
    intro ξ
    rw [frontier, hclosed.closure_eq, Set.mem_sdiff, hpolar, hint, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩
  exact ⟨hbasic, hsmul, hcont, hpolar, hint, hfront⟩

/-! ### Section 1.3: Cone `Y` Properties, Cluster Positivity, and `decompCount` Monotonicity -/

lemma posFieldDomain_subset_nonzeroFieldDomain :
    posFieldDomain ⊆ nonzeroFieldDomain := fun _ hu => ⟨hu.1, hu.2.ne'⟩

lemma coneY_props {d : ℕ} (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ nonzeroFieldDomain) (ξ₀ : RVec d)
    {κ c_Q : ℝ} (hκ : 0 < κ) (hc_Q : 0 < c_Q)
    (htau_low : ∀ x : RVec d, c_Q * l2NormR x ≤ tau d u₀ x) :
    let Y := coneY d u₀ ξ₀ κ
    (0 : RVec d) ∉ Y ∧
    (∀ y ∈ Y, y ≠ 0 ∧ κ * c_Q * l2NormR y < dotR ξ₀ y ∧ 0 < dotR ξ₀ y) ∧
    (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ + y₂ ∈ Y) ∧
    (∀ (c : ℝ), 0 < c → ∀ y ∈ Y, c • y ∈ Y) ∧
    (∀ y ∈ Y, -y ∉ Y) := by
  intro Y
  have hnorm := ext.ott_thm12_tau_norm u₀ hu₀
  have h0_not : (0 : RVec d) ∉ Y := by
    intro h
    change dotR ξ₀ 0 > κ * tau d u₀ 0 at h
    rw [dotR_zero_right, (hnorm.2.1 0).mpr rfl, mul_zero] at h
    exact lt_irrefl 0 h
  have hy_pos : ∀ y ∈ Y, y ≠ 0 ∧ κ * c_Q * l2NormR y < dotR ξ₀ y ∧ 0 < dotR ξ₀ y := by
    intro y hy
    have hne : y ≠ 0 := fun h => h0_not (h ▸ hy)
    have hlow : κ * c_Q * l2NormR y < dotR ξ₀ y := by
      calc κ * c_Q * l2NormR y
          = κ * (c_Q * l2NormR y) := by ring
        _ ≤ κ * tau d u₀ y := mul_le_mul_of_nonneg_left (htau_low y) hκ.le
        _ < dotR ξ₀ y := hy
    have hdot_pos : 0 < dotR ξ₀ y :=
      lt_trans (mul_pos (mul_pos hκ hc_Q) (l2NormR_pos_of_ne_zero hne)) hlow
    exact ⟨hne, hlow, hdot_pos⟩
  have hadd : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ + y₂ ∈ Y := by
    intro y₁ hy₁ y₂ hy₂
    change κ * tau d u₀ y₁ < dotR ξ₀ y₁ at hy₁
    change κ * tau d u₀ y₂ < dotR ξ₀ y₂ at hy₂
    change κ * tau d u₀ (y₁ + y₂) < dotR ξ₀ (y₁ + y₂)
    rw [dotR_add_right]
    have hsub := hnorm.2.2.2 y₁ y₂
    calc κ * tau d u₀ (y₁ + y₂)
        ≤ κ * (tau d u₀ y₁ + tau d u₀ y₂) := mul_le_mul_of_nonneg_left hsub hκ.le
      _ = κ * tau d u₀ y₁ + κ * tau d u₀ y₂ := by ring
      _ < dotR ξ₀ y₁ + dotR ξ₀ y₂ := add_lt_add hy₁ hy₂
  have hsmul : ∀ (c : ℝ), 0 < c → ∀ y ∈ Y, c • y ∈ Y := by
    intro c hc y hy
    change κ * tau d u₀ y < dotR ξ₀ y at hy
    change κ * tau d u₀ (c • y) < dotR ξ₀ (c • y)
    rw [dotR_smul_right, hnorm.2.2.1, abs_of_pos hc]
    calc κ * (c * tau d u₀ y)
        = c * (κ * tau d u₀ y) := by ring
      _ < c * dotR ξ₀ y := mul_lt_mul_of_pos_left hy hc
  have hneg : ∀ y ∈ Y, -y ∉ Y := by
    intro y hy hny
    have := hadd y hy (-y) hny
    rw [add_neg_cancel] at this
    exact h0_not this
  exact ⟨h0_not, hy_pos, hadd, hsmul, hneg⟩

private lemma coneY_mono {d : ℕ} (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ nonzeroFieldDomain) (ξ₀ : RVec d)
    {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) :
    coneY d u₀ ξ₀ κ₂ ⊆ coneY d u₀ ξ₀ κ₁ := by
  intro y hy
  change κ₂ * tau d u₀ y < dotR ξ₀ y at hy
  change κ₁ * tau d u₀ y < dotR ξ₀ y
  have hnn : 0 ≤ tau d u₀ y := (ext.ott_thm12_tau_norm u₀ hu₀).1 y
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hκ hnn) hy

private lemma decompCount_mono {d : ℕ} {Y₁ Y₂ : Set (RVec d)} (hY : Y₁ ⊆ Y₂)
    (C : SpatialCluster d) (x : ZLat d) :
    decompCount Y₁ C x ≤ decompCount Y₂ C x := by
  classical
  unfold decompCount
  refine Finset.card_le_card fun v hv => ?_
  rw [Finset.mem_filter] at hv ⊢
  rcases hv with ⟨hv_mem, ⟨⟨hvC, hcone⟩, h0, hx⟩⟩
  refine ⟨hv_mem, ⟨hvC, fun p hp hpv => ?_⟩, h0.imp id fun h => hY h, hx.imp id fun h => hY h⟩
  exact (hcone p hp hpv).imp (fun h => hY h) (fun h => hY h)

lemma edgeParityWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (k : Fin 3) :
    0 ≤ edgeParityWeight β k := by
  fin_cases k
  · simp [edgeParityWeight]
  · dsimp [edgeParityWeight]
    rw [Real.sinh_eq]
    have h1 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 ≤ Real.exp β := Real.one_le_exp hβ
    linarith
  · dsimp [edgeParityWeight]
    rw [Real.cosh_eq, Real.exp_neg]
    have hp : 0 < Real.exp β := Real.exp_pos β
    have hsq : 0 ≤ (Real.exp β - 1) ^ 2 / (2 * Real.exp β) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hid : (Real.exp β + (Real.exp β)⁻¹) / 2 - 1 =
        (Real.exp β - 1) ^ 2 / (2 * Real.exp β) := by
      field_simp [hp.ne']; ring
    linarith

lemma a_cluster_nonneg {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (C : SpatialCluster d) (x : ZLat d) :
    0 ≤ a_cluster d β C x := by
  classical
  unfold a_cluster
  by_cases h0x : (0 : ZLat d) ∈ C.verts ∧ x ∈ C.verts
  · rw [ite_true h0x]
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
    by_cases hcond : paritySources C n = ∅ ∧
        paritySources C m = (if x = 0 then ∅ else {0, x}) ∧
        (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0)
    · rw [ite_true hcond]
      exact Finset.prod_nonneg fun e _ =>
        mul_nonneg (edgeParityWeight_nonneg hβ (n e)) (edgeParityWeight_nonneg hβ (m e))
    · rw [ite_false hcond]
  · rw [ite_false h0x]

lemma a_cluster_eq_zero_of_not_mem {d : ℕ} (β : ℝ) (C : SpatialCluster d) (x : ZLat d)
    (h : ¬ ((0 : ZLat d) ∈ C.verts ∧ x ∈ C.verts)) :
    a_cluster d β C x = 0 := by
  unfold a_cluster; simp [h]

lemma summable_ite_of_nonneg {α : Type*} {f : α → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hf : Summable f) (P : α → Prop) [DecidablePred P] :
    Summable (fun a => if P a then f a else 0) :=
  Summable.of_nonneg_of_le (fun a => by split_ifs <;> [exact hf_nn a; exact le_rfl])
    (fun a => by split_ifs <;> [exact le_rfl; exact hf_nn a]) hf

lemma w_cluster_nonneg {d : ℕ} {u : ℝ × ℝ} (huβ : 0 ≤ u.1)
    {C : SpatialCluster d} (hq : 0 ≤ q_inf d u C.verts) (x : ZLat d) :
    0 ≤ w_cluster d u C x :=
  mul_nonneg (a_cluster_nonneg huβ C x) hq

/-! ### Section 1.4: Subgradient of `τ_{u₀}` and Compactness Gap away from `V₀` -/

private noncomputable def tauGrad (d : ℕ) (u₀ : ℝ × ℝ) (s : RVec d) : RVec d :=
  fun i => fderiv ℝ (tau d u₀) s (Pi.single i 1)

private lemma fderiv_tau_eq_dotR {d : ℕ} (u₀ : ℝ × ℝ) (s y : RVec d) :
    fderiv ℝ (tau d u₀) s y = dotR (tauGrad d u₀ s) y := by
  let L := fderiv ℝ (tau d u₀) s
  have hy : y = ∑ i : Fin d, y i • (Pi.single i (1 : ℝ)) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change L y = dotR (fun i => L (Pi.single i 1)) y
  conv_lhs => rw [hy]
  rw [map_sum]
  unfold dotR
  refine Finset.sum_congr rfl fun i _ => by
    rw [L.map_smul, smul_eq_mul, mul_comm]

private lemma tauGrad_props {d : ℕ} (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ posFieldDomain) :
    (∀ s : RVec d, s ≠ 0 →
      dotR (tauGrad d u₀ s) s = tau d u₀ s ∧
      tauGrad d u₀ s ∈ polarBody d u₀ ∧
      (∀ t ∈ polarBody d u₀, dotR t s = tau d u₀ s → t = tauGrad d u₀ s)) := by
  have hu₀_nz : u₀ ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain hu₀
  have hnorm := ext.ott_thm12_tau_norm u₀ hu₀_nz
  intro s hs
  have hdiff : DifferentiableAt ℝ (tau d u₀) s := ext.ott_thm13_diff u₀ hu₀ s hs
  have hseq_tendsto : ∀ y : RVec d,
      Tendsto (fun n : ℕ =>
        (tau d u₀ (s + (1 / ((n : ℝ) + 1)) • y) - tau d u₀ s) / (1 / ((n : ℝ) + 1)))
        atTop (nhds (dotR (tauGrad d u₀ s) y)) := by
    intro y
    have hline : HasFDerivAt (fun t : ℝ => s + t • y) ((ContinuousLinearMap.id ℝ ℝ).smulRight y) 0 := by
      simpa using ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const y).const_add s
    have hbase : s + (0 : ℝ) • y = s := by simp
    have hcomp_raw := HasFDerivAt.comp (0 : ℝ) (by rw [hbase]; exact hdiff.hasFDerivAt) hline
    have hcomp : HasFDerivAt (fun t : ℝ => tau d u₀ (s + t • y))
        ((fderiv ℝ (tau d u₀) s).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight y)) 0 := hcomp_raw
    have hder : HasDerivAt (fun t : ℝ => tau d u₀ (s + t • y)) (dotR (tauGrad d u₀ s) y) 0 := by
      simpa [fderiv_tau_eq_dotR] using hcomp.hasDerivAt
    have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hder
    have hinv : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (nhdsWithin 0 ({0}ᶜ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      positivity
    refine (hsl.comp hinv).congr fun n => ?_
    dsimp [Function.comp]
    rw [zero_add, zero_smul, add_zero]
    ring
  have heuler : dotR (tauGrad d u₀ s) s = tau d u₀ s := by
    have ht1 := hseq_tendsto s
    have heq : ∀ n : ℕ,
        (tau d u₀ (s + (1 / ((n : ℝ) + 1)) • s) - tau d u₀ s) / (1 / ((n : ℝ) + 1)) =
        tau d u₀ s := by
      intro n
      have hpos : 0 < (1 : ℝ) + 1 / ((n : ℝ) + 1) := by positivity
      have hne : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
      have hsm : s + (1 / ((n : ℝ) + 1)) • s = (1 + 1 / ((n : ℝ) + 1)) • s := by
        ext i; simp; ring
      rw [hsm, hnorm.2.2.1, abs_of_pos hpos]
      field_simp [hne]; ring
    simp_rw [heq] at ht1
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  have hmem : tauGrad d u₀ s ∈ polarBody d u₀ := by
    intro y
    refine le_of_tendsto' (hseq_tendsto y) fun n => ?_
    have hpos : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    have htri := hnorm.2.2.2 s ((1 / ((n : ℝ) + 1)) • y)
    rw [hnorm.2.2.1, abs_of_pos hpos] at htri
    linarith
  have huniq : ∀ t ∈ polarBody d u₀, dotR t s = tau d u₀ s → t = tauGrad d u₀ s := by
    intro t ht hts
    have hle_all : ∀ y : RVec d, dotR t y ≤ dotR (tauGrad d u₀ s) y := by
      intro y
      refine ge_of_tendsto' (hseq_tendsto y) fun n => ?_
      have hpos : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
      rw [le_div_iff₀ hpos]
      have h1 : dotR t (s + (1 / ((n : ℝ) + 1)) • y) ≤ tau d u₀ (s + (1 / ((n : ℝ) + 1)) • y) :=
        ht _
      rw [dotR_add_right, dotR_smul_right, hts] at h1
      linarith
    have hdiff0 : dotR (t - tauGrad d u₀ s) (t - tauGrad d u₀ s) ≤ 0 := by
      have h := hle_all (t - tauGrad d u₀ s)
      rw [dotR_sub_left]
      linarith
    rw [dotR_self_eq_sq] at hdiff0
    have h0 : l2NormR (t - tauGrad d u₀ s) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hdiff0 (sq_nonneg _))
    exact sub_eq_zero.mp ((l2NormR_eq_zero_iff _).mp h0)
  exact ⟨heuler, hmem, huniq⟩

private lemma nondual_surplus_gap {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ posFieldDomain)
    {ξ₀ : RVec d} (hξ₀ : ξ₀ ∈ frontier (polarBody d u₀))
    {c_Q C_Q : ℝ} (hc_Q : 0 < c_Q) (hC_Q : 0 < C_Q)
    (htau_bounds : ∀ x : RVec d, c_Q * l2NormR x ≤ tau d u₀ x ∧ tau d u₀ x ≤ C_Q * l2NormR x)
    (htau_cont : Continuous (tau d u₀))
    {V₀ : Set (RVec d)} (hV₀_open : IsOpen V₀) (hξ₀_V₀ : ξ₀ ∈ V₀) :
    ∃ η_sur : ℝ, 0 < η_sur ∧
      ∀ x : ZLat d, x ≠ 0 →
        ¬ (∃ t ∈ V₀ ∩ frontier (polarBody d u₀), dotR t (zToR x) = tau d u₀ (zToR x)) →
        η_sur * l2NormR (zToR x) ≤ tau d u₀ (zToR x) - dotR ξ₀ (zToR x) := by
  have hu₀_nz : u₀ ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain hu₀
  have htd := tauDual_props hd ext hu₀_nz hc_Q hC_Q htau_bounds htau_cont
  have hgrad := tauGrad_props ext hu₀
  have hξ₀_W : ξ₀ ∈ polarBody d u₀ :=
    (htd.2.2.2.1 ξ₀).mpr ((htd.2.2.2.2.2 ξ₀).mp hξ₀).le
  have hW_compact : IsCompact (polarBody d u₀ ∩ V₀ᶜ) := by
    have hW_closed : IsClosed (polarBody d u₀) := by
      have heq : polarBody d u₀ = {ξ : RVec d | tauDual d u₀ ξ ≤ 1} := Set.ext htd.2.2.2.1
      rw [heq]; exact isClosed_le htd.2.2.1 continuous_const
    have hW_bdd : Bornology.IsBounded (polarBody d u₀) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : RVec d)]
      refine ⟨C_Q, fun ξ hξ => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : l2NormR ξ / C_Q ≤ 1 := ((htd.1 ξ).2.2.1).trans ((htd.2.2.2.1 ξ).mp hξ)
      exact (pi_norm_le_l2NormR ξ).trans ((div_le_one hC_Q).mp h1)
    exact (Metric.isCompact_of_isClosed_isBounded hW_closed hW_bdd).inter_right hV₀_open.isClosed_compl
  have hsphere_gap : ∃ η_sur : ℝ, 0 < η_sur ∧
      ∀ s ∈ unitSphere d, tauGrad d u₀ s ∉ V₀ → η_sur ≤ tau d u₀ s - dotR ξ₀ s := by
    by_contra hno
    push Not at hno
    have hex_seq : ∀ n : ℕ, ∃ s ∈ unitSphere d,
        tauGrad d u₀ s ∉ V₀ ∧ tau d u₀ s - dotR ξ₀ s < 1 / ((n : ℝ) + 1) :=
      fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
    choose s_seq hs_sph hs_notV hs_small using hex_seq
    obtain ⟨s_star, hs_star_mem, φ₁, hφ₁_mono, hφ₁_lim⟩ :=
      isCompact_unitSphere.tendsto_subseq hs_sph
    have ht_mem : ∀ k : ℕ, tauGrad d u₀ (s_seq (φ₁ k)) ∈ polarBody d u₀ ∩ V₀ᶜ := fun k =>
      ⟨(hgrad (s_seq (φ₁ k)) (unitSphere_ne_zero (hs_sph (φ₁ k)))).2.1, hs_notV (φ₁ k)⟩
    obtain ⟨t_star, ht_star_mem, φ₂, hφ₂_mono, hφ₂_lim⟩ :=
      hW_compact.tendsto_subseq ht_mem
    have hs_lim : Tendsto (fun k : ℕ => s_seq (φ₁ (φ₂ k))) atTop (nhds s_star) :=
      hφ₁_lim.comp hφ₂_mono.tendsto_atTop
    -- Along φ₁ ∘ φ₂: dotR t_k s_k = tau s_k → tau s_star
    have hdot_ts : Tendsto (fun k : ℕ => dotR (tauGrad d u₀ (s_seq (φ₁ (φ₂ k)))) (s_seq (φ₁ (φ₂ k))))
        atTop (nhds (dotR t_star s_star)) := by
      unfold dotR
      exact tendsto_finsetSum _ fun i _ =>
        ((continuous_apply i).tendsto _ |>.comp hφ₂_lim).mul
        ((continuous_apply i).tendsto _ |>.comp hs_lim)
    have htau_lim : Tendsto (fun k : ℕ => tau d u₀ (s_seq (φ₁ (φ₂ k)))) atTop
        (nhds (tau d u₀ s_star)) :=
      (htau_cont.tendsto s_star).comp hs_lim
    have heq_ts : ∀ k : ℕ,
        dotR (tauGrad d u₀ (s_seq (φ₁ (φ₂ k)))) (s_seq (φ₁ (φ₂ k))) =
        tau d u₀ (s_seq (φ₁ (φ₂ k))) := fun k =>
      (hgrad _ (unitSphere_ne_zero (hs_sph _))).1
    simp_rw [heq_ts] at hdot_ts
    have ht_star_eq_tau : dotR t_star s_star = tau d u₀ s_star :=
      tendsto_nhds_unique hdot_ts htau_lim
    -- Also tau s_k - dotR ξ₀ s_k → 0, so dotR ξ₀ s_star = tau s_star
    have hdiff_lim : Tendsto (fun k : ℕ => tau d u₀ (s_seq (φ₁ (φ₂ k))) - dotR ξ₀ (s_seq (φ₁ (φ₂ k))))
        atTop (nhds (tau d u₀ s_star - dotR ξ₀ s_star)) :=
      htau_lim.sub ((continuous_dotR_right ξ₀).tendsto s_star |>.comp hs_lim)
    have hdiff_zero : tau d u₀ s_star - dotR ξ₀ s_star = 0 := by
      apply le_antisymm
      · have h1 : Tendsto (fun k : ℕ => (1 / (((φ₁ (φ₂ k) : ℕ) : ℝ) + 1) : ℝ)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (hφ₁_mono.tendsto_atTop.comp hφ₂_mono.tendsto_atTop)
        exact le_of_tendsto_of_tendsto hdiff_lim h1
          (Eventually.of_forall fun k => (hs_small (φ₁ (φ₂ k))).le)
      · linarith [hξ₀_W s_star]
    have hξ₀_eq_tau : dotR ξ₀ s_star = tau d u₀ s_star := by linarith
    have hs_star_ne : s_star ≠ 0 := unitSphere_ne_zero hs_star_mem
    have ht_eq : t_star = tauGrad d u₀ s_star :=
      (hgrad s_star hs_star_ne).2.2 t_star ht_star_mem.1 ht_star_eq_tau
    have hξ_eq : ξ₀ = tauGrad d u₀ s_star :=
      (hgrad s_star hs_star_ne).2.2 ξ₀ hξ₀_W hξ₀_eq_tau
    have : t_star ∈ V₀ := by rw [ht_eq, ← hξ_eq]; exact hξ₀_V₀
    exact ht_star_mem.2 this
  rcases hsphere_gap with ⟨η_sur, hη_pos, hη_gap⟩
  refine ⟨η_sur, hη_pos, fun x hx hnot_dual => ?_⟩
  have hzx_ne : zToR x ≠ 0 := fun h => hx (zToR_injective (h.trans zToR_zero.symm))
  have hpos : 0 < l2NormR (zToR x) := l2NormR_pos_of_ne_zero hzx_ne
  let s := (l2NormR (zToR x))⁻¹ • zToR x
  have hs_sph : s ∈ unitSphere d := normalize_mem_unitSphere hzx_ne
  have hs_ne : s ≠ 0 := unitSphere_ne_zero hs_sph
  have hnorm_u0 := ext.ott_thm12_tau_norm u₀ hu₀_nz
  have hzx_eq : zToR x = l2NormR (zToR x) • s := by
    dsimp [s]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hgs_front : tauGrad d u₀ s ∈ frontier (polarBody d u₀) := by
    rw [htd.2.2.2.2.2]
    apply le_antisymm ((htd.2.2.2.1 _).mp (hgrad s hs_ne).2.1)
    have h1 : dotR (tauGrad d u₀ s) s / tau d u₀ s = 1 := by
      rw [(hgrad s hs_ne).1, div_self (lt_of_lt_of_le hc_Q (by simpa [unitSphere_l2NormR hs_sph] using (htau_bounds s).1)).ne']
    rw [← h1]
    exact le_csSup (htd.1 (tauGrad d u₀ s)).1 ⟨s, hs_sph, rfl⟩
  have htau_zx : tau d u₀ (zToR x) = l2NormR (zToR x) * tau d u₀ s := by
    conv_lhs => rw [hzx_eq]
    rw [hnorm_u0.2.2.1, abs_of_pos hpos]
  have hgs_notV : tauGrad d u₀ s ∉ V₀ := by
    intro hV
    apply hnot_dual
    refine ⟨tauGrad d u₀ s, ⟨hV, hgs_front⟩, ?_⟩
    conv_lhs => rw [hzx_eq]
    rw [dotR_smul_right, (hgrad s hs_ne).1, htau_zx]
  have hgap := hη_gap s hs_sph hgs_notV
  have hdot_zx : dotR ξ₀ (zToR x) = l2NormR (zToR x) * dotR ξ₀ s := by
    conv_lhs => rw [hzx_eq]
    exact dotR_smul_right _ _ _
  rw [htau_zx, hdot_zx]
  nlinarith

/-! ### Section 1.5: Step 1 Complete — Freezing `Y` and Uniform Mass-Gap Transfer (eq. (3.15)) -/

@[expose] def stdLatBasis {d : ℕ} (i : Fin d) : ZLat d :=
  Pi.single i 1

lemma l1NormZ_stdLatBasis {d : ℕ} (i : Fin d) :
    l1NormZ (stdLatBasis i) = 1 := by
  unfold l1NormZ stdLatBasis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ i)).elim

lemma dotR_stdLatBasis {d : ℕ} (ξ : RVec d) (i : Fin d) :
    dotR ξ (zToR (stdLatBasis i)) = ξ i := by
  unfold dotR zToR stdLatBasis
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma step1_cone_and_u0_gap {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ posFieldDomain)
    {ξ₀ : RVec d} (hξ₀ : ξ₀ ∈ frontier (polarBody d u₀)) :
    let β_min := u₀.1 / 2
    let β_max := 3 * u₀.1 / 2
    let h_min := u₀.2 / 2
    let h_max := 3 * u₀.2 / 2
    let Q : Set (ℝ × ℝ) := {u | β_min ≤ u.1 ∧ u.1 ≤ β_max ∧ h_min ≤ u.2 ∧ u.2 ≤ h_max}
    ∃ (δ_init r_lip C_lip c_Q C_Q κ η₀ C₂ c₂ : ℝ) (i_max : Fin d) (e : ZLat d),
      0 < δ_init ∧ 0 < r_lip ∧ 0 ≤ C_lip ∧ 0 < c_Q ∧ 0 < C_Q ∧
      0 < κ ∧ 0 < η₀ ∧ 1 ≤ C₂ ∧ 0 < c₂ ∧
      (e = stdLatBasis i_max ∨ e = -stdLatBasis i_max) ∧
      l1NormZ e = 1 ∧
      dotR ξ₀ (zToR e) = |ξ₀ i_max| ∧
      0 < |ξ₀ i_max| ∧
      (∀ i : Fin d, |ξ₀ i| ≤ |ξ₀ i_max|) ∧
      zToR e ∈ coneY d u₀ ξ₀ κ ∧
      (∀ i : Fin d, ξ₀ i ≠ 0 →
        zToR (if 0 ≤ ξ₀ i then stdLatBasis i else -stdLatBasis i) ∈ coneY d u₀ ξ₀ κ) ∧
      (∀ i : Fin d, ξ₀ i = 0 →
        zToR (e + stdLatBasis i) ∈ coneY d u₀ ξ₀ κ ∧ zToR (e - stdLatBasis i) ∈ coneY d u₀ ξ₀ κ) ∧
      (∀ u : ℝ × ℝ, paramDist u u₀ ≤ δ_init →
        u ∈ Q ∧ paramDist u u₀ < r_lip ∧
        (∀ x : RVec d, c_Q * l2NormR x ≤ tau d u x ∧ tau d u x ≤ C_Q * l2NormR x) ∧
        Continuous (tau d u) ∧
        (∀ s ∈ unitSphere d, |tau d u s - tau d u₀ s| ≤ C_lip * paramDist u u₀)) ∧
      (∀ x : ZLat d, x ≠ 0 →
        Real.exp (dotR ξ₀ (zToR x)) *
          (∑' C : SpatialCluster d,
            if (decompCount (coneY d u₀ ξ₀ κ) C x : ℝ) < η₀ * l2NormR (zToR x) then
              w_cluster d u₀ C x else 0)
          ≤ C₂ * Real.exp (-c₂ * l2NormR (zToR x))) := by
  intro β_min β_max h_min h_max Q
  have hu₀_nz : u₀ ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain hu₀
  have hβ0 : 0 < β_min := by dsimp [β_min]; linarith [hu₀.1]
  have hβ : β_min ≤ β_max := by dsimp [β_min, β_max]; linarith [hu₀.1]
  have hh0 : 0 < h_min := by dsimp [h_min]; linarith [hu₀.2]
  have hh : h_min ≤ h_max := by dsimp [h_min, h_max]; linarith [hu₀.2]
  have hu₀_Q : u₀ ∈ Q := by
    dsimp [Q, β_min, β_max, h_min, h_max]
    exact ⟨by linarith [hu₀.1], by linarith [hu₀.1], by linarith [hu₀.2], by linarith [hu₀.2]⟩
  have hQ_pos : Q ⊆ posFieldDomain := fun u hu =>
    ⟨lt_of_lt_of_le hβ0 hu.1, lt_of_lt_of_le hh0 hu.2.2.1⟩
  -- Lemma 3.3 around u₀
  obtain ⟨r_lip, C_lip, hr_lip, hC_lip, htau_lip, htau_sph_lip, _⟩ :=
    lemma_3_3_tau_locally_lipschitz hd ext hu₀_nz
  have hcont_tau : ∀ u ∈ nonzeroFieldDomain, paramDist u u₀ < r_lip → Continuous (tau d u) := by
    intro u hu hru
    rw [Metric.continuous_iff]
    intro x ε hε
    have hd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    refine ⟨ε / ((C_lip + 1) * Real.sqrt (d : ℝ)), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq]
    have h1 := htau_lip u hu u hu hru hru y x
    have hpp : paramDist u u = 0 := by simp [paramDist]
    rw [hpp, zero_mul, zero_add] at h1
    have hl2 : l2NormR (y - x) ≤ Real.sqrt (d : ℝ) * ‖y - x‖ := l2NormR_le_sqrt_mul_pi_norm _
    have hdist : ‖y - x‖ < ε / ((C_lip + 1) * Real.sqrt (d : ℝ)) := by simpa [dist_eq_norm] using hy
    calc |tau d u y - tau d u x|
        ≤ C_lip * l2NormR (y - x) := h1
      _ ≤ (C_lip + 1) * (Real.sqrt (d : ℝ) * ‖y - x‖) := by nlinarith [l2NormR_nonneg (y - x)]
      _ < (C_lip + 1) * (Real.sqrt (d : ℝ) * (ε / ((C_lip + 1) * Real.sqrt (d : ℝ)))) := by
          gcongr
      _ = ε := by field_simp [hd_pos.ne', show C_lip + 1 ≠ 0 by linarith]
  have hcont_u0 : Continuous (tau d u₀) := hcont_tau u₀ hu₀_nz (by simp [paramDist, hr_lip])
  -- Choose opaque c_Q, C_Q, δ_init
  obtain ⟨c_Q, C_Q, δ_init, hc_Q, hC_Q, hδ_init, hI0_props⟩ :
      ∃ c_Q C_Q δ_init : ℝ, 0 < c_Q ∧ 0 < C_Q ∧ 0 < δ_init ∧
        (∀ u : ℝ × ℝ, paramDist u u₀ ≤ δ_init →
          u ∈ Q ∧ paramDist u u₀ < r_lip ∧
          (∀ x : RVec d, c_Q * l2NormR x ≤ tau d u x ∧ tau d u x ≤ C_Q * l2NormR x)) := by
    have hS_ne : (unitSphere d).Nonempty := unitSphere_nonempty (by omega)
    obtain ⟨s_min, hs_min, hmin_on⟩ := isCompact_unitSphere.exists_isMinOn hS_ne hcont_u0.continuousOn
    obtain ⟨s_max, hs_max, hmax_on⟩ := isCompact_unitSphere.exists_isMaxOn hS_ne hcont_u0.continuousOn
    have hnorm_u0 := ext.ott_thm12_tau_norm u₀ hu₀_nz
    have hc_tau0 : 0 < tau d u₀ s_min :=
      lt_of_le_of_ne (hnorm_u0.1 s_min)
        (fun h => unitSphere_ne_zero hs_min ((hnorm_u0.2.1 s_min).mp h.symm))
    let c_Q := tau d u₀ s_min / 2
    let C_Q := tau d u₀ s_max + c_Q
    have hc_Q : 0 < c_Q := half_pos hc_tau0
    have hC_Q : 0 < C_Q := by dsimp [C_Q]; linarith [hnorm_u0.1 s_max]
    let δ_init := min (min (u₀.1 / 2) (u₀.2 / 2)) (min (r_lip / 2) (c_Q / (C_lip + 1)))
    have hδ_init : 0 < δ_init := by
      dsimp [δ_init]
      refine lt_min (lt_min (half_pos hu₀.1) (half_pos hu₀.2))
        (lt_min (half_pos hr_lip) (div_pos hc_Q (by linarith)))
    have hparam_coord : ∀ u : ℝ × ℝ, |u.1 - u₀.1| ≤ paramDist u u₀ ∧ |u.2 - u₀.2| ≤ paramDist u u₀ := by
      intro u
      unfold paramDist
      constructor
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u.2 - u₀.2)])
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u.1 - u₀.1)])
    refine ⟨c_Q, C_Q, δ_init, hc_Q, hC_Q, hδ_init, fun u hu => ?_⟩
    have hc1 : |u.1 - u₀.1| ≤ u₀.1 / 2 := (hparam_coord u).1.trans (hu.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hc2 : |u.2 - u₀.2| ≤ u₀.2 / 2 := (hparam_coord u).2.trans (hu.trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [abs_le] at hc1 hc2
    have huQ : u ∈ Q := by
      dsimp [Q, β_min, β_max, h_min, h_max]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hru : paramDist u u₀ < r_lip :=
      lt_of_le_of_lt (hu.trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
    have hunz : u ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain (hQ_pos huQ)
    have hnorm_u := ext.ott_thm12_tau_norm u hunz
    refine ⟨huQ, hru, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp [l2NormR_zero, (hnorm_u.2.1 0).mpr rfl]
    · let s := (l2NormR x)⁻¹ • x
      have hs : s ∈ unitSphere d := normalize_mem_unitSphere hx
      have hpos : 0 < l2NormR x := l2NormR_pos_of_ne_zero hx
      have hx_eq : x = l2NormR x • s := by
        dsimp [s]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hdiff : |tau d u s - tau d u₀ s| ≤ c_Q := by
        calc |tau d u s - tau d u₀ s|
            ≤ C_lip * paramDist u u₀ := htau_sph_lip u hunz hru s hs
          _ ≤ (C_lip + 1) * (c_Q / (C_lip + 1)) := by
              have hle : paramDist u u₀ ≤ c_Q / (C_lip + 1) :=
                hu.trans ((min_le_right _ _).trans (min_le_right _ _))
              nlinarith [show 0 ≤ paramDist u u₀ from Real.sqrt_nonneg _]
          _ = c_Q := mul_div_cancel₀ _ (by linarith)
      rw [abs_sub_le_iff] at hdiff
      have hlow_s : c_Q ≤ tau d u s := by
        have := isMinOn_iff.mp hmin_on s hs; dsimp [c_Q] at hdiff ⊢; linarith
      have hup_s : tau d u s ≤ C_Q := by
        have := isMaxOn_iff.mp hmax_on s hs; dsimp [C_Q]; linarith
      have htau_x : tau d u x = l2NormR x * tau d u s := by
        conv_lhs => rw [hx_eq]
        rw [hnorm_u.2.2.1, abs_of_pos hpos]
      rw [htau_x]
      exact ⟨by nlinarith, by nlinarith⟩
  have htau_u0_bounds : ∀ x : RVec d, c_Q * l2NormR x ≤ tau d u₀ x ∧ tau d u₀ x ≤ C_Q * l2NormR x :=
    (hI0_props u₀ (by simp [paramDist, hδ_init.le])).2.2
  have htd_u0 := tauDual_props hd ext hu₀_nz hc_Q hC_Q htau_u0_bounds hcont_u0
  have htd_ξ₀ : tauDual d u₀ ξ₀ = 1 := (htd_u0.2.2.2.2.2 ξ₀).mp hξ₀
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h
    have : tauDual d u₀ ξ₀ ≤ 0 := by simpa [h, l2NormR_zero] using (htd_u0.1 0).2.2.2
    linarith
  -- Choose opaque i_max and e
  obtain ⟨i_max, e, he_cases, he_l1, he_dot, hξ_imax_pos, hi_max_all⟩ :
      ∃ (i_max : Fin d) (e : ZLat d),
        (e = stdLatBasis i_max ∨ e = -stdLatBasis i_max) ∧
        l1NormZ e = 1 ∧ dotR ξ₀ (zToR e) = |ξ₀ i_max| ∧
        0 < |ξ₀ i_max| ∧ (∀ i : Fin d, |ξ₀ i| ≤ |ξ₀ i_max|) := by
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => |ξ₀ i|)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
    have hξ_imax_pos : 0 < |ξ₀ i_max| := by
      by_contra hle
      push Not at hle
      have hall : ∀ i : Fin d, ξ₀ i = 0 := fun i =>
        abs_eq_zero.mp (le_antisymm ((hi_max i (Finset.mem_univ i)).trans hle) (abs_nonneg _))
      exact hξ₀_ne (funext hall)
    let e : ZLat d := if 0 ≤ ξ₀ i_max then stdLatBasis i_max else -stdLatBasis i_max
    have he_cases : e = stdLatBasis i_max ∨ e = -stdLatBasis i_max := by
      dsimp [e]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have he_l1 : l1NormZ e = 1 := by
      rcases he_cases with h | h
      · rw [h]; exact l1NormZ_stdLatBasis i_max
      · rw [h]
        have : l1NormZ (-stdLatBasis i_max) = l1NormZ (stdLatBasis i_max) := by
          unfold l1NormZ; simp
        rw [this]; exact l1NormZ_stdLatBasis i_max
    have he_dot : dotR ξ₀ (zToR e) = |ξ₀ i_max| := by
      dsimp [e]
      split_ifs with hsign
      · rw [dotR_stdLatBasis, abs_of_nonneg hsign]
      · push Not at hsign
        rw [zToR_neg, dotR_neg_right, dotR_stdLatBasis, abs_of_neg hsign]
    exact ⟨i_max, e, he_cases, he_l1, he_dot, hξ_imax_pos, fun i => hi_max i (Finset.mem_univ i)⟩
  -- Apply Ott Theorem 2.2 at u₀
  obtain ⟨δ₀, c₀, ν₀, V₀, ρL0, ρR0, p0, hδ₀_pos, hδ₀_lt1, hc₀_pos, hν₀_pos,
    hV₀_open, hξ₀_V₀, h0_nn, hsum_L0, hsum_R0, hsum_p0, hott_bound⟩ :=
    ext.ott_thm22_renewal_at_u0 u₀ hu₀ ξ₀ hξ₀
  -- Choose opaque κ ∈ (0, 1 - δ₀)
  obtain ⟨κ, hκ_pos, hκ_lt, he_in_Y, hf_in_Y, hz_in_Y⟩ :
      ∃ κ : ℝ, 0 < κ ∧ κ < 1 - δ₀ ∧
        zToR e ∈ coneY d u₀ ξ₀ κ ∧
        (∀ i : Fin d, ξ₀ i ≠ 0 →
          zToR (if 0 ≤ ξ₀ i then stdLatBasis i else -stdLatBasis i) ∈ coneY d u₀ ξ₀ κ) ∧
        (∀ i : Fin d, ξ₀ i = 0 →
          zToR (e + stdLatBasis i) ∈ coneY d u₀ ξ₀ κ ∧
          zToR (e - stdLatBasis i) ∈ coneY d u₀ ξ₀ κ) := by
    classical
    let fSigned : Fin d → ZLat d := fun i =>
      if 0 ≤ ξ₀ i then stdLatBasis i else -stdLatBasis i
    let S_pos : Finset (ZLat d) :=
      (Finset.univ.filter (fun i : Fin d => ξ₀ i ≠ 0)).image fSigned
    let S_zero_plus : Finset (ZLat d) :=
      (Finset.univ.filter (fun i : Fin d => ξ₀ i = 0)).image (fun i => e + stdLatBasis i)
    let S_zero_minus : Finset (ZLat d) :=
      (Finset.univ.filter (fun i : Fin d => ξ₀ i = 0)).image (fun i => e - stdLatBasis i)
    let S_test : Finset (ZLat d) := insert e (S_pos ∪ S_zero_plus ∪ S_zero_minus)
    have hS_test_dot : ∀ v ∈ S_test, 0 < dotR ξ₀ (zToR v) ∧ 0 < tau d u₀ (zToR v) := by
      intro v hv
      have hdot : 0 < dotR ξ₀ (zToR v) := by
        simp only [S_test, S_pos, S_zero_plus, S_zero_minus, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with rfl | ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
        · rw [he_dot]; exact hξ_imax_pos
        · dsimp [fSigned]
          split_ifs with hs
          · rw [dotR_stdLatBasis]; exact lt_of_le_of_ne hs (Ne.symm hi)
          · push Not at hs; rw [zToR_neg, dotR_neg_right, dotR_stdLatBasis]; linarith
        · rw [zToR_add, dotR_add_right, he_dot, dotR_stdLatBasis, hi, add_zero]
          exact hξ_imax_pos
        · rw [zToR_sub, dotR_sub_right, he_dot, dotR_stdLatBasis, hi, sub_zero]
          exact hξ_imax_pos
      have hv_ne : zToR v ≠ 0 := fun h => by rw [h, dotR_zero_right] at hdot; exact lt_irrefl 0 hdot
      have htau : 0 < tau d u₀ (zToR v) :=
        lt_of_lt_of_le (mul_pos hc_Q (l2NormR_pos_of_ne_zero hv_ne)) (htau_u0_bounds (zToR v)).1
      exact ⟨hdot, htau⟩
    obtain ⟨v_min, hv_min_mem, hv_min⟩ := S_test.exists_min_image
      (fun v => dotR ξ₀ (zToR v) / tau d u₀ (zToR v)) (Finset.insert_nonempty e _)
    have hmin_ratio_pos : 0 < dotR ξ₀ (zToR v_min) / tau d u₀ (zToR v_min) :=
      div_pos (hS_test_dot v_min hv_min_mem).1 (hS_test_dot v_min hv_min_mem).2
    let κ := (1 / 2 : ℝ) * min (1 - δ₀) (dotR ξ₀ (zToR v_min) / tau d u₀ (zToR v_min))
    have hκ_pos : 0 < κ := mul_pos (by norm_num) (lt_min (by linarith) hmin_ratio_pos)
    have hκ_lt : κ < 1 - δ₀ := by
      have : min (1 - δ₀) (dotR ξ₀ (zToR v_min) / tau d u₀ (zToR v_min)) ≤ 1 - δ₀ := min_le_left _ _
      dsimp [κ]; linarith
    have hS_in_Y : ∀ v ∈ S_test, zToR v ∈ coneY d u₀ ξ₀ κ := by
      intro v hv
      change κ * tau d u₀ (zToR v) < dotR ξ₀ (zToR v)
      have htv_pos : 0 < tau d u₀ (zToR v) := (hS_test_dot v hv).2
      rw [← lt_div_iff₀ htv_pos]
      have hle := hv_min v hv
      have hmin_le : min (1 - δ₀) (dotR ξ₀ (zToR v_min) / tau d u₀ (zToR v_min)) ≤
          dotR ξ₀ (zToR v_min) / tau d u₀ (zToR v_min) := min_le_right _ _
      dsimp [κ]; linarith
    refine ⟨κ, hκ_pos, hκ_lt, hS_in_Y e (Finset.mem_insert_self e _),
      fun i hi => hS_in_Y (fSigned i) (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)))),
      fun i hi => ⟨hS_in_Y _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)))),
        hS_in_Y _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)))⟩⟩
  have hY0_sub_Y : coneY d u₀ ξ₀ (1 - δ₀) ⊆ coneY d u₀ ξ₀ κ := coneY_mono ext hu₀_nz ξ₀ hκ_lt.le
  -- Lemma 3.2 on Q
  obtain ⟨L_comp, hL_nn, hq_props, hG_hasSum, hw_comp⟩ :=
    lemma_3_2_cluster_comparison hd ext hβ0 hβ hh0 hh
  -- Choose opaque η₀, C₂, c₂ for mass gap at u₀
  obtain ⟨η₀, C₂, c₂, hη₀_pos, hC₂_ge1, hc₂_pos, hu0_mass_gap⟩ :
      ∃ η₀ C₂ c₂ : ℝ, 0 < η₀ ∧ 1 ≤ C₂ ∧ 0 < c₂ ∧
        (∀ x : ZLat d, x ≠ 0 →
          Real.exp (dotR ξ₀ (zToR x)) *
            (∑' C : SpatialCluster d,
              if (decompCount (coneY d u₀ ξ₀ κ) C x : ℝ) < η₀ * l2NormR (zToR x) then
                w_cluster d u₀ C x else 0)
            ≤ C₂ * Real.exp (-c₂ * l2NormR (zToR x))) := by
    let SL := ∑' y : ZLat d, Real.exp (ν₀ * l2NormR (zToR y)) * ρL0 y
    let SR := ∑' y : ZLat d, Real.exp (ν₀ * l2NormR (zToR y)) * ρR0 y
    let SP := ∑' y : ZLat d, Real.exp (ν₀ * l2NormR (zToR y)) * p0 y
    let K₂ := max (2 : ℝ) SP
    have hK₂_ge2 : (2 : ℝ) ≤ K₂ := le_max_left _ _
    have hlogK₂_pos : 0 < Real.log K₂ := Real.log_pos (by linarith)
    let η₀ := ν₀ / (2 * Real.log K₂)
    have hη₀_pos : 0 < η₀ := div_pos hν₀_pos (mul_pos (by norm_num) hlogK₂_pos)
    have hconv_LR := tsum_exp_mul_convZ_le hν₀_pos.le
      (fun y => (h0_nn y).1) (fun y => (h0_nn y).2.1) hsum_L0 hsum_R0
    have hconv_M_bound : ∀ (M : ℕ) (x : ZLat d),
        convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x ≤
          SL * SR * K₂ ^ M * Real.exp (-ν₀ * l2NormR (zToR x)) := by
      intro M x
      have hit := tsum_exp_mul_iterConvZ_le hν₀_pos.le (fun y => (h0_nn y).2.2) hsum_p0 M
      have hfull := tsum_exp_mul_convZ_le hν₀_pos.le hconv_LR.1 hit.1 hconv_LR.2.1 hit.2.1
      have hsingle : Real.exp (ν₀ * l2NormR (zToR x)) * convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x ≤
          ∑' z : ZLat d, Real.exp (ν₀ * l2NormR (zToR z)) * convZ (convZ ρL0 ρR0) (iterConvZ p0 M) z :=
        hfull.2.1.le_tsum x fun z _ => mul_nonneg (Real.exp_pos _).le (hfull.1 z)
      have hSP_le : SP ^ M ≤ K₂ ^ M := pow_le_pow_left₀
        (tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (h0_nn y).2.2) (le_max_right _ _) M
      have hSLR_nn : 0 ≤ SL * SR := mul_nonneg
        (tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (h0_nn y).1)
        (tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (h0_nn y).2.1)
      have hprod_le : Real.exp (ν₀ * l2NormR (zToR x)) * convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x ≤
          SL * SR * K₂ ^ M := by
        calc Real.exp (ν₀ * l2NormR (zToR x)) * convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x
            ≤ (∑' y, Real.exp (ν₀ * l2NormR (zToR y)) * convZ ρL0 ρR0 y) *
              (∑' z, Real.exp (ν₀ * l2NormR (zToR z)) * iterConvZ p0 M z) :=
              hsingle.trans hfull.2.2
          _ ≤ (SL * SR) * SP ^ M := mul_le_mul hconv_LR.2.2 hit.2.2
              (tsum_nonneg fun z => mul_nonneg (Real.exp_pos _).le (hit.1 z)) hSLR_nn
          _ ≤ SL * SR * K₂ ^ M := mul_le_mul_of_nonneg_left hSP_le hSLR_nn
      calc convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x
          = (Real.exp (ν₀ * l2NormR (zToR x)) * convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x) *
              Real.exp (-ν₀ * l2NormR (zToR x)) := by
            rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
        _ ≤ (SL * SR * K₂ ^ M) * Real.exp (-ν₀ * l2NormR (zToR x)) :=
            mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
    have hpow_sum_le : ∀ k : ℕ, ∑ M ∈ Finset.range k, K₂ ^ M ≤ K₂ ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ K₂) k]
    obtain ⟨η_sur, hη_sur_pos, hnondual_gap⟩ := nondual_surplus_gap hd ext hu₀ hξ₀ hc_Q hC_Q
      htau_u0_bounds hcont_u0 hV₀_open hξ₀_V₀
    let c₂ := min (min c₀ (ν₀ / 2)) η_sur
    have hc₂_pos : 0 < c₂ := lt_min (lt_min hc₀_pos (half_pos hν₀_pos)) hη_sur_pos
    let C₂ := max (1 : ℝ) ((1 + SL * SR * K₂) / (u₀.2 ^ 2))
    have hC₂_ge1 : 1 ≤ C₂ := le_max_left _ _
    refine ⟨η₀, C₂, c₂, hη₀_pos, hC₂_ge1, hc₂_pos, fun x hx => ?_⟩
    have hw_nn : ∀ C : SpatialCluster d, 0 ≤ w_cluster d u₀ C x := fun C =>
      w_cluster_nonneg hu₀.1.le (hq_props C.verts u₀ hu₀_Q).2.1.le x
    have hw_sum : Summable (fun C : SpatialCluster d => w_cluster d u₀ C x) :=
      (hG_hasSum u₀ hu₀_Q x).1.summable
    have hind_sum : ∀ P : SpatialCluster d → Prop, [DecidablePred P] →
        Summable (fun C : SpatialCluster d => if P C then w_cluster d u₀ C x else 0) := by
      intro P _
      refine Summable.of_nonneg_of_le (fun C => by split_ifs <;> [exact hw_nn C; exact le_rfl])
        (fun C => by split_ifs <;> [exact le_rfl; exact hw_nn C]) hw_sum
    by_cases hdual : ∃ t ∈ V₀ ∩ frontier (polarBody d u₀), dotR t (zToR x) = tau d u₀ (zToR x)
    · let k : ℕ := ⌈η₀ * l2NormR (zToR x)⌉₊
      have hsub_tsum :
          (∑' C : SpatialCluster d,
            if (decompCount (coneY d u₀ ξ₀ κ) C x : ℝ) < η₀ * l2NormR (zToR x) then
              w_cluster d u₀ C x else 0) ≤
          (∑' C : SpatialCluster d,
            if decompCount (coneY d u₀ ξ₀ (1 - δ₀)) C x < k then w_cluster d u₀ C x else 0) := by
        refine Summable.tsum_le_tsum (fun C => ?_) (hind_sum _) (hind_sum _)
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          exact lt_of_le_of_lt (decompCount_mono hY0_sub_Y C x) (Nat.lt_ceil.mpr h1)
        · exact hw_nn C
        · exact le_rfl
      have hott := hott_bound x hx hdual k
      have hSLR_nn : 0 ≤ SL * SR := mul_nonneg
        (tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (h0_nn y).1)
        (tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (h0_nn y).2.1)
      have hK_pow_le : K₂ ^ k ≤ K₂ * Real.exp ((ν₀ / 2) * l2NormR (zToR x)) := by
        have hk_lt : (k : ℝ) ≤ η₀ * l2NormR (zToR x) + 1 :=
          (Nat.ceil_lt_add_one (mul_nonneg hη₀_pos.le (l2NormR_nonneg _))).le
        have hK_pos : 0 < K₂ := by linarith
        calc K₂ ^ k
            = Real.exp ((k : ℝ) * Real.log K₂) := by
              rw [mul_comm, Real.exp_mul, Real.exp_log hK_pos, Real.rpow_natCast]
          _ ≤ Real.exp ((η₀ * l2NormR (zToR x) + 1) * Real.log K₂) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_lt hlogK₂_pos.le)
          _ = K₂ * Real.exp ((ν₀ / 2) * l2NormR (zToR x)) := by
              have hηlog : η₀ * Real.log K₂ = ν₀ / 2 := by
                dsimp [η₀]; field_simp [hlogK₂_pos.ne']
              rw [add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _), Real.exp_log hK_pos]
              have hexp_arg : η₀ * l2NormR (zToR x) * Real.log K₂ = (ν₀ / 2) * l2NormR (zToR x) := by
                calc η₀ * l2NormR (zToR x) * Real.log K₂
                    = (η₀ * Real.log K₂) * l2NormR (zToR x) := by ring
                  _ = (ν₀ / 2) * l2NormR (zToR x) := by rw [hηlog]
              rw [hexp_arg]
      have hrng_le : ∑ M ∈ Finset.range k, convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x ≤
          SL * SR * K₂ * Real.exp (-(ν₀ / 2) * l2NormR (zToR x)) := by
        calc ∑ M ∈ Finset.range k, convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x
            ≤ ∑ M ∈ Finset.range k, SL * SR * K₂ ^ M * Real.exp (-ν₀ * l2NormR (zToR x)) :=
              Finset.sum_le_sum fun M _ => hconv_M_bound M x
          _ = SL * SR * (∑ M ∈ Finset.range k, K₂ ^ M) * Real.exp (-ν₀ * l2NormR (zToR x)) := by
              rw [← Finset.sum_mul, Finset.mul_sum]
          _ ≤ SL * SR * K₂ ^ k * Real.exp (-ν₀ * l2NormR (zToR x)) := by
              have := hpow_sum_le k
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hSLR_nn)
                (Real.exp_pos _).le
          _ ≤ SL * SR * (K₂ * Real.exp ((ν₀ / 2) * l2NormR (zToR x))) *
                Real.exp (-ν₀ * l2NormR (zToR x)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_pow_le hSLR_nn)
                (Real.exp_pos _).le
          _ = SL * SR * K₂ * Real.exp (-(ν₀ / 2) * l2NormR (zToR x)) := by
              have he_arg : (ν₀ / 2) * l2NormR (zToR x) + (-ν₀ * l2NormR (zToR x)) =
                  -(ν₀ / 2) * l2NormR (zToR x) := by ring
              calc SL * SR * (K₂ * Real.exp ((ν₀ / 2) * l2NormR (zToR x))) *
                    Real.exp (-ν₀ * l2NormR (zToR x))
                  = SL * SR * K₂ * (Real.exp ((ν₀ / 2) * l2NormR (zToR x)) *
                      Real.exp (-ν₀ * l2NormR (zToR x))) := by ring
                _ = SL * SR * K₂ * Real.exp (-(ν₀ / 2) * l2NormR (zToR x)) := by
                    rw [← Real.exp_add, he_arg]
      have hc2_c0 : Real.exp (-c₀ * l2NormR (zToR x)) ≤ Real.exp (-c₂ * l2NormR (zToR x)) :=
        Real.exp_le_exp.mpr (by
          have : c₂ ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
          nlinarith [l2NormR_nonneg (zToR x)])
      have hc2_nu : Real.exp (-(ν₀ / 2) * l2NormR (zToR x)) ≤ Real.exp (-c₂ * l2NormR (zToR x)) :=
        Real.exp_le_exp.mpr (by
          have : c₂ ≤ ν₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
          nlinarith [l2NormR_nonneg (zToR x)])
      have hu2_pos : 0 < u₀.2 ^ 2 := sq_pos_of_pos hu₀.2
      have hott' : Real.exp (dotR ξ₀ (zToR x)) *
          (∑' C, if decompCount (coneY d u₀ ξ₀ (1 - δ₀)) C x < k then w_cluster d u₀ C x else 0) ≤
          (Real.exp (-c₀ * l2NormR (zToR x)) +
            ∑ M ∈ Finset.range k, convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x) / (u₀.2 ^ 2) := by
        rw [le_div_iff₀' hu2_pos, ← mul_assoc]
        exact hott
      calc Real.exp (dotR ξ₀ (zToR x)) *
            (∑' C, if (decompCount (coneY d u₀ ξ₀ κ) C x : ℝ) < η₀ * l2NormR (zToR x) then
              w_cluster d u₀ C x else 0)
          ≤ Real.exp (dotR ξ₀ (zToR x)) *
            (∑' C, if decompCount (coneY d u₀ ξ₀ (1 - δ₀)) C x < k then w_cluster d u₀ C x else 0) :=
            mul_le_mul_of_nonneg_left hsub_tsum (Real.exp_pos _).le
        _ ≤ (Real.exp (-c₀ * l2NormR (zToR x)) +
              ∑ M ∈ Finset.range k, convZ (convZ ρL0 ρR0) (iterConvZ p0 M) x) / (u₀.2 ^ 2) := hott'
        _ ≤ ((1 + SL * SR * K₂) * Real.exp (-c₂ * l2NormR (zToR x))) / (u₀.2 ^ 2) := by
            apply div_le_div_of_nonneg_right _ hu2_pos.le
            have h2 : SL * SR * K₂ * Real.exp (-(ν₀ / 2) * l2NormR (zToR x)) ≤
                SL * SR * K₂ * Real.exp (-c₂ * l2NormR (zToR x)) :=
              mul_le_mul_of_nonneg_left hc2_nu (by nlinarith)
            linarith [hrng_le, hc2_c0]
        _ ≤ C₂ * Real.exp (-c₂ * l2NormR (zToR x)) := by
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    · have hgap := hnondual_gap x hx hdual
      have hle_G : (∑' C : SpatialCluster d,
          if (decompCount (coneY d u₀ ξ₀ κ) C x : ℝ) < η₀ * l2NormR (zToR x) then
            w_cluster d u₀ C x else 0) ≤
          G_inf d u₀ x := by
        rw [← (hG_hasSum u₀ hu₀_Q x).1.tsum_eq]
        exact Summable.tsum_le_tsum
          (fun C => by split_ifs <;> [exact le_rfl; exact hw_nn C]) (hind_sum _) hw_sum
      calc Real.exp (dotR ξ₀ (zToR x)) *
            (∑' C, if (decompCount (coneY d u₀ ξ₀ κ) C x : ℝ) < η₀ * l2NormR (zToR x) then
              w_cluster d u₀ C x else 0)
          ≤ Real.exp (dotR ξ₀ (zToR x)) * G_inf d u₀ x :=
            mul_le_mul_of_nonneg_left hle_G (Real.exp_pos _).le
        _ ≤ Real.exp (dotR ξ₀ (zToR x)) * Real.exp (-tau d u₀ (zToR x)) :=
            mul_le_mul_of_nonneg_left (ext.ott_thm12_upper u₀ hu₀_nz x) (Real.exp_pos _).le
        _ = Real.exp (dotR ξ₀ (zToR x) - tau d u₀ (zToR x)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-c₂ * l2NormR (zToR x)) := by
            apply Real.exp_le_exp.mpr
            have : c₂ ≤ η_sur := min_le_right _ _
            nlinarith [l2NormR_nonneg (zToR x)]
        _ ≤ C₂ * Real.exp (-c₂ * l2NormR (zToR x)) := by
            nlinarith [Real.exp_pos (-c₂ * l2NormR (zToR x))]
  refine ⟨δ_init, r_lip, C_lip, c_Q, C_Q, κ, η₀, C₂, c₂, i_max, e,
    hδ_init, hr_lip, hC_lip, hc_Q, hC_Q, hκ_pos, hη₀_pos, hC₂_ge1, hc₂_pos,
    he_cases, he_l1, he_dot, hξ_imax_pos, hi_max_all, he_in_Y, hf_in_Y, hz_in_Y,
    fun u hu => ?_, hu0_mass_gap⟩
  rcases hI0_props u hu with ⟨huQ, hru, htu⟩
  have hunz : u ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain (hQ_pos huQ)
  exact ⟨huQ, hru, htu, hcont_tau u hunz hru, htau_sph_lip u hunz hru⟩

lemma step1_uniform_mass_gap {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ posFieldDomain)
    {ξ₀ : RVec d} (hξ₀ : ξ₀ ∈ frontier (polarBody d u₀)) :
    let β_min := u₀.1 / 2
    let β_max := 3 * u₀.1 / 2
    let h_min := u₀.2 / 2
    let h_max := 3 * u₀.2 / 2
    let Q : Set (ℝ × ℝ) := {u | β_min ≤ u.1 ∧ u.1 ≤ β_max ∧ h_min ≤ u.2 ∧ u.2 ≤ h_max}
    ∃ (δ₁ c_Q C_Q κ η₀ C₃ c₃ : ℝ) (i_max : Fin d) (e : ZLat d),
      0 < δ₁ ∧ 0 < c_Q ∧ 0 < C_Q ∧ 0 < κ ∧ 0 < η₀ ∧ 0 < C₃ ∧ 0 < c₃ ∧
      (e = stdLatBasis i_max ∨ e = -stdLatBasis i_max) ∧
      l1NormZ e = 1 ∧
      dotR ξ₀ (zToR e) = |ξ₀ i_max| ∧
      0 < |ξ₀ i_max| ∧
      (∀ i : Fin d, |ξ₀ i| ≤ |ξ₀ i_max|) ∧
      let Y := coneY d u₀ ξ₀ κ
      zToR e ∈ Y ∧
      (∀ i : Fin d, ξ₀ i ≠ 0 →
        zToR (if 0 ≤ ξ₀ i then stdLatBasis i else -stdLatBasis i) ∈ Y) ∧
      (∀ i : Fin d, ξ₀ i = 0 →
        zToR (e + stdLatBasis i) ∈ Y ∧ zToR (e - stdLatBasis i) ∈ Y) ∧
      (∀ u : ℝ × ℝ, paramDist u u₀ ≤ δ₁ →
        u ∈ Q ∧ u ∈ posFieldDomain ∧
        (∀ x : RVec d, c_Q * l2NormR x ≤ tau d u x ∧ tau d u x ≤ C_Q * l2NormR x) ∧
        Continuous (tau d u) ∧
        let t_u := rescaledBoundaryPt d u ξ₀
        t_u ∈ frontier (polarBody d u) ∧
        t_u ∈ polarBody d u ∧
        (1 / 2 : ℝ) ≤ (tauDual d u ξ₀)⁻¹ ∧
        l2NormR t_u ≤ l2NormR ξ₀ + 1 ∧
        (∀ x : ZLat d,
          Real.exp (dotR t_u (zToR x)) * G_inf d u x ≤ 1 ∧
          Real.exp (dotR t_u (zToR x)) *
            (∑' C : SpatialCluster d,
              if (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) then w_cluster d u C x else 0)
            ≤ C₃ * Real.exp (-c₃ * l2NormR (zToR x)))) := by
  intro β_min β_max h_min h_max Q
  have hu₀_nz : u₀ ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain hu₀
  have hβ0 : 0 < β_min := by dsimp [β_min]; linarith [hu₀.1]
  have hβ : β_min ≤ β_max := by dsimp [β_min, β_max]; linarith [hu₀.1]
  have hh0 : 0 < h_min := by dsimp [h_min]; linarith [hu₀.2]
  have hh : h_min ≤ h_max := by dsimp [h_min, h_max]; linarith [hu₀.2]
  have hu₀_Q : u₀ ∈ Q := by
    dsimp [Q, β_min, β_max, h_min, h_max]
    exact ⟨by linarith [hu₀.1], by linarith [hu₀.1], by linarith [hu₀.2], by linarith [hu₀.2]⟩
  have hQ_pos : Q ⊆ posFieldDomain := fun u hu =>
    ⟨lt_of_lt_of_le hβ0 hu.1, lt_of_lt_of_le hh0 hu.2.2.1⟩
  obtain ⟨δ_init, r_lip, C_lip, c_Q, C_Q, κ, η₀, C₂, c₂, i_max, e,
    hδ_init, _, hC_lip, hc_Q, hC_Q, hκ_pos, hη₀_pos, hC₂_ge1, hc₂_pos,
    he_cases, he_l1, he_dot, hξ_imax_pos, hi_max_all, he_in_Y, hf_in_Y, hz_in_Y,
    hI0_props, hu0_mass_gap⟩ := step1_cone_and_u0_gap hd ext hu₀ hξ₀
  obtain ⟨L_comp, hL_nn, hq_props, hG_hasSum, hw_comp⟩ :=
    lemma_3_2_cluster_comparison hd ext hβ0 hβ hh0 hh
  have hu0_ball := hI0_props u₀ (by simp [paramDist, hδ_init.le])
  have htau_u0_bounds := hu0_ball.2.2.1
  have hcont_u0 := hu0_ball.2.2.2.1
  have htd_u0 := tauDual_props hd ext hu₀_nz hc_Q hC_Q htau_u0_bounds hcont_u0
  have htd_ξ₀ : tauDual d u₀ ξ₀ = 1 := (htd_u0.2.2.2.2.2 ξ₀).mp hξ₀
  let Y := coneY d u₀ ξ₀ κ
  -- Transfer from u₀ to u ∈ I₁ via Lemma 3.2 and Lipschitz rescaling of t_u
  let a₀ : ℝ := 2 * Real.log (Real.cosh h_min)
  have ha₀_pos : 0 < a₀ := by
    have hgt1 : 1 < Real.cosh h_min := by
      rw [Real.cosh_eq, Real.exp_neg]
      have hp : 0 < Real.exp h_min := Real.exp_pos h_min
      have hexp1 : 1 < Real.exp h_min := Real.one_lt_exp_iff.mpr hh0
      have hid : (Real.exp h_min + (Real.exp h_min)⁻¹) / 2 - 1 =
          (Real.exp h_min - 1) ^ 2 / (2 * Real.exp h_min) := by
        field_simp [hp.ne']; ring
      have : 0 < (Real.exp h_min - 1) ^ 2 / (2 * Real.exp h_min) :=
        div_pos (sq_pos_of_pos (by linarith)) (by positivity)
      linarith
    exact mul_pos (by norm_num) (Real.log_pos hgt1)
  let B₁ : ℝ := max 1 ((c₂ + l2NormR ξ₀ + 1) / a₀)
  have hB₁_ge1 : 1 ≤ B₁ := le_max_left _ _
  have hB₁_decay : a₀ * B₁ - (l2NormR ξ₀ + 1) ≥ c₂ := by
    have : (c₂ + l2NormR ξ₀ + 1) / a₀ ≤ B₁ := le_max_right _ _
    have := mul_le_mul_of_nonneg_left this ha₀_pos.le
    rw [mul_div_cancel₀ _ ha₀_pos.ne'] at this
    linarith
  -- Lipschitz control of tauDual d u ξ₀ near 1
  let K_dual : ℝ := l2NormR ξ₀ * C_lip / (c_Q ^ 2) + 1
  have hK_dual_pos : 0 < K_dual := by
    have : 0 ≤ l2NormR ξ₀ * C_lip / (c_Q ^ 2) :=
      div_nonneg (mul_nonneg (l2NormR_nonneg ξ₀) hC_lip) (sq_nonneg c_Q)
    dsimp [K_dual]; linarith
  have hdual_lip : ∀ u : ℝ × ℝ, paramDist u u₀ ≤ δ_init →
      |tauDual d u ξ₀ - 1| ≤ K_dual * paramDist u u₀ := by
    intro u hu
    rcases hI0_props u hu with ⟨huQ, _, htu, hcont_u, htau_sph_u⟩
    have hunz : u ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain (hQ_pos huQ)
    have htd_u := tauDual_props hd ext hunz hc_Q hC_Q htu hcont_u
    rw [← htd_ξ₀]
    have hpt : ∀ s ∈ unitSphere d,
        |dotR ξ₀ s / tau d u s - dotR ξ₀ s / tau d u₀ s| ≤ K_dual * paramDist u u₀ := by
      intro s hs
      have hts_u : c_Q ≤ tau d u s := by simpa [unitSphere_l2NormR hs] using (htu s).1
      have hts_0 : c_Q ≤ tau d u₀ s := by simpa [unitSphere_l2NormR hs] using (htau_u0_bounds s).1
      have hpu : 0 < tau d u s := lt_of_lt_of_le hc_Q hts_u
      have hp0 : 0 < tau d u₀ s := lt_of_lt_of_le hc_Q hts_0
      have hdiff_eq : dotR ξ₀ s / tau d u s - dotR ξ₀ s / tau d u₀ s =
          dotR ξ₀ s * (tau d u₀ s - tau d u s) / (tau d u s * tau d u₀ s) := by
        field_simp [hpu.ne', hp0.ne']
      rw [hdiff_eq, abs_div, abs_mul, abs_of_pos (mul_pos hpu hp0), abs_sub_comm]
      have hdot_le : |dotR ξ₀ s| ≤ l2NormR ξ₀ := by
        simpa [unitSphere_l2NormR hs] using abs_dotR_le ξ₀ s
      have htau_d : |tau d u s - tau d u₀ s| ≤ C_lip * paramDist u u₀ :=
        htau_sph_u s hs
      have hnum : |dotR ξ₀ s| * |tau d u s - tau d u₀ s| ≤ l2NormR ξ₀ * (C_lip * paramDist u u₀) :=
        mul_le_mul hdot_le htau_d (abs_nonneg _) (l2NormR_nonneg _)
      have hden : c_Q ^ 2 ≤ tau d u s * tau d u₀ s := by
        rw [sq]; exact mul_le_mul hts_u hts_0 hc_Q.le hpu.le
      calc |dotR ξ₀ s| * |tau d u s - tau d u₀ s| / (tau d u s * tau d u₀ s)
          ≤ (l2NormR ξ₀ * C_lip * paramDist u u₀) / (c_Q ^ 2) := by
            have hnn_num : 0 ≤ l2NormR ξ₀ * C_lip * paramDist u u₀ :=
              mul_nonneg (mul_nonneg (l2NormR_nonneg ξ₀) hC_lip) (Real.sqrt_nonneg _)
            have : l2NormR ξ₀ * (C_lip * paramDist u u₀) = l2NormR ξ₀ * C_lip * paramDist u u₀ := by ring
            rw [← this]
            exact div_le_div₀ (by linarith) hnum (sq_pos_of_pos hc_Q) hden
        _ ≤ K_dual * paramDist u u₀ := by
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_right (by dsimp [K_dual]; linarith) (Real.sqrt_nonneg _)
    rw [abs_sub_le_iff]
    constructor
    · rw [sub_le_iff_le_add]
      refine csSup_le (htd_u.1 ξ₀).2.1 ?_
      rintro r ⟨s, hs, rfl⟩
      have h1 := (abs_sub_le_iff.mp (hpt s hs)).1
      have h2 : dotR ξ₀ s / tau d u₀ s ≤ tauDual d u₀ ξ₀ := le_csSup (htd_u0.1 ξ₀).1 ⟨s, hs, rfl⟩
      linarith
    · rw [sub_le_iff_le_add]
      refine csSup_le (htd_u0.1 ξ₀).2.1 ?_
      rintro r ⟨s, hs, rfl⟩
      have h1 := (abs_sub_le_iff.mp (hpt s hs)).2
      have h2 : dotR ξ₀ s / tau d u s ≤ tauDual d u ξ₀ := le_csSup (htd_u.1 ξ₀).1 ⟨s, hs, rfl⟩
      linarith
  let K_tot : ℝ := L_comp * B₁ + 2 * K_dual * (l2NormR ξ₀ + 1) + 1
  have hK_tot_pos : 0 < K_tot := by
    have h1 : 0 ≤ L_comp * B₁ := mul_nonneg hL_nn (by linarith)
    have h2 : 0 ≤ 2 * K_dual * (l2NormR ξ₀ + 1) :=
      mul_nonneg (by linarith) (by linarith [l2NormR_nonneg ξ₀])
    dsimp [K_tot]; linarith
  let δ₁ : ℝ := min δ_init (min (1 / (2 * K_dual * (l2NormR ξ₀ + 1))) ((c₂ / 2) / K_tot))
  have hδ₁_pos : 0 < δ₁ := by
    have hden1 : 0 < 2 * K_dual * (l2NormR ξ₀ + 1) :=
      mul_pos (by linarith) (by linarith [l2NormR_nonneg ξ₀])
    exact lt_min hδ_init (lt_min (div_pos one_pos hden1) (div_pos (half_pos hc₂_pos) hK_tot_pos))
  refine ⟨δ₁, c_Q, C_Q, κ, η₀, C₂ + 1, c₂ / 2, i_max, e,
    hδ₁_pos, hc_Q, hC_Q, hκ_pos, hη₀_pos, by linarith, half_pos hc₂_pos,
    he_cases, he_l1, he_dot, hξ_imax_pos, hi_max_all,
    he_in_Y, hf_in_Y, hz_in_Y, ?_⟩
  intro u hu
  have hu_init : paramDist u u₀ ≤ δ_init := hu.trans (min_le_left _ _)
  rcases hI0_props u hu_init with ⟨huQ, _, htu, hcont_u, _⟩
  have hupos : u ∈ posFieldDomain := hQ_pos huQ
  have hunz : u ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain hupos
  have htd_u := tauDual_props hd ext hunz hc_Q hC_Q htu hcont_u
  let μ_u := tauDual d u ξ₀
  have hμ_diff : |μ_u - 1| ≤ K_dual * paramDist u u₀ := hdual_lip u hu_init
  have hKd_half : K_dual * paramDist u u₀ ≤ 1 / (2 * (l2NormR ξ₀ + 1)) := by
    have h1 : paramDist u u₀ ≤ 1 / (2 * K_dual * (l2NormR ξ₀ + 1)) :=
      hu.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc K_dual * paramDist u u₀
        ≤ K_dual * (1 / (2 * K_dual * (l2NormR ξ₀ + 1))) := mul_le_mul_of_nonneg_left h1 hK_dual_pos.le
      _ = 1 / (2 * (l2NormR ξ₀ + 1)) := by field_simp [hK_dual_pos.ne']
  have hμ_bounds : (1 / 2 : ℝ) ≤ μ_u ∧ μ_u ≤ 2 := by
    have h1 : 1 / (2 * (l2NormR ξ₀ + 1)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [l2NormR_nonneg ξ₀])
    have habs := abs_sub_le_iff.mp (hμ_diff.trans (hKd_half.trans h1))
    exact ⟨by linarith, by linarith⟩
  have hμ_pos : 0 < μ_u := lt_of_lt_of_le (by norm_num) hμ_bounds.1
  have hlam_ge : (1 / 2 : ℝ) ≤ μ_u⁻¹ := by
    rw [one_div]; exact inv_anti₀ hμ_pos hμ_bounds.2
  let t_u := rescaledBoundaryPt d u ξ₀
  have htu_front : t_u ∈ frontier (polarBody d u) := by
    rw [htd_u.2.2.2.2.2]
    change tauDual d u (μ_u⁻¹ • ξ₀) = 1
    rw [htd_u.2.1 μ_u⁻¹ (inv_nonneg.mpr hμ_pos.le), inv_mul_cancel₀ hμ_pos.ne']
  have htu_polar : t_u ∈ polarBody d u :=
    (htd_u.2.2.2.1 t_u).mpr ((htd_u.2.2.2.2.2 t_u).mp htu_front).le
  have htu_diff : l2NormR (t_u - ξ₀) ≤ 2 * K_dual * l2NormR ξ₀ * paramDist u u₀ := by
    have hsub : t_u - ξ₀ = (μ_u⁻¹ - 1) • ξ₀ := by
      change μ_u⁻¹ • ξ₀ - ξ₀ = _; ext i; simp; ring
    rw [hsub, l2NormR_smul]
    have hinv_diff : |μ_u⁻¹ - 1| = |1 - μ_u| / μ_u := by
      have : μ_u⁻¹ - 1 = (1 - μ_u) / μ_u := by field_simp [hμ_pos.ne']
      rw [this, abs_div, abs_of_pos hμ_pos]
    rw [hinv_diff, abs_sub_comm]
    have hdiv_le : |μ_u - 1| / μ_u ≤ 2 * (K_dual * paramDist u u₀) := by
      rw [div_le_iff₀ hμ_pos]
      calc |μ_u - 1| ≤ K_dual * paramDist u u₀ := hμ_diff
        _ = 2 * (K_dual * paramDist u u₀) * (1 / 2) := by ring
        _ ≤ 2 * (K_dual * paramDist u u₀) * μ_u :=
            mul_le_mul_of_nonneg_left hμ_bounds.1
              (mul_nonneg (by norm_num) (mul_nonneg hK_dual_pos.le (Real.sqrt_nonneg _)))
    calc (|μ_u - 1| / μ_u) * l2NormR ξ₀
        ≤ (2 * (K_dual * paramDist u u₀)) * l2NormR ξ₀ :=
          mul_le_mul_of_nonneg_right hdiv_le (l2NormR_nonneg _)
      _ = 2 * K_dual * l2NormR ξ₀ * paramDist u u₀ := by ring
  have htu_norm : l2NormR t_u ≤ l2NormR ξ₀ + 1 := by
    have htri : l2NormR t_u ≤ l2NormR ξ₀ + l2NormR (t_u - ξ₀) := by
      have : t_u = ξ₀ + (t_u - ξ₀) := by abel
      conv_lhs => rw [this]
      exact l2NormR_add_le _ _
    have h1 : l2NormR (t_u - ξ₀) ≤ 1 := by
      have hden_pos : 0 < l2NormR ξ₀ + 1 := by linarith [l2NormR_nonneg ξ₀]
      calc l2NormR (t_u - ξ₀)
          ≤ 2 * (K_dual * paramDist u u₀) * l2NormR ξ₀ := by linarith [htu_diff]
        _ ≤ 2 * (1 / (2 * (l2NormR ξ₀ + 1))) * (l2NormR ξ₀ + 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hKd_half (by norm_num))
              (by linarith) (l2NormR_nonneg _) (by positivity)
        _ = 1 := by field_simp [hden_pos.ne']
    linarith
  refine ⟨huQ, hupos, htu, hcont_u, htu_front, htu_polar, hlam_ge, htu_norm, fun x => ?_⟩
  have hG_bound : Real.exp (dotR t_u (zToR x)) * G_inf d u x ≤ 1 := by
    calc Real.exp (dotR t_u (zToR x)) * G_inf d u x
        ≤ Real.exp (dotR t_u (zToR x)) * Real.exp (-tau d u (zToR x)) :=
          mul_le_mul_of_nonneg_left (ext.ott_thm12_upper u hunz x) (Real.exp_pos _).le
      _ = Real.exp (dotR t_u (zToR x) - tau d u (zToR x)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [htu_polar (zToR x)])
  refine ⟨hG_bound, ?_⟩
  have hw_u_nn : ∀ C : SpatialCluster d, 0 ≤ w_cluster d u C x := fun C =>
    w_cluster_nonneg hupos.1.le (hq_props C.verts u huQ).2.1.le x
  have hw_u_sum : Summable (fun C : SpatialCluster d => w_cluster d u C x) :=
    (hG_hasSum u huQ x).1.summable
  by_cases hx0 : x = 0
  · subst hx0
    have hzero_tsum : (∑' C : SpatialCluster d,
        if (decompCount Y C (0 : ZLat d) : ℝ) < η₀ * l2NormR (zToR (0 : ZLat d)) then
          w_cluster d u C (0 : ZLat d) else 0) = 0 := by
      have hnot : ∀ C : SpatialCluster d,
          (if (decompCount Y C (0 : ZLat d) : ℝ) < η₀ * l2NormR (zToR (0 : ZLat d)) then
            w_cluster d u C (0 : ZLat d) else 0) = 0 := by
        intro C
        have hc : ¬ ((decompCount Y C (0 : ZLat d) : ℝ) < η₀ * l2NormR (zToR (0 : ZLat d))) := by
          rw [zToR_zero, l2NormR_zero, mul_zero]; exact not_lt.mpr (Nat.cast_nonneg _)
        exact ite_false hc _ _
      simp_rw [hnot]
      exact tsum_zero
    rw [hzero_tsum, mul_zero]
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · have hzx_ge1 : 1 ≤ l2NormR (zToR x) := one_le_l2NormR_zToR hx0
    obtain ⟨k_vol, hk_vol_ge1, hk_vol_lt, hk_vol_ge⟩ :
        ∃ k_vol : ℕ, 1 ≤ k_vol ∧
          (∀ m : ℕ, m < k_vol → (m : ℝ) ≤ B₁ * l2NormR (zToR x)) ∧
          B₁ * l2NormR (zToR x) ≤ (k_vol : ℝ) := by
      let kv : ℕ := ⌈B₁ * l2NormR (zToR x)⌉₊
      have hB1_mul : 1 ≤ B₁ * l2NormR (zToR x) := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ B₁ * l2NormR (zToR x) := mul_le_mul hB₁_ge1 hzx_ge1 zero_le_one (by linarith)
      have hpos : 0 < kv := Nat.ceil_pos.mpr (lt_of_lt_of_le one_pos hB1_mul)
      exact ⟨kv, Nat.one_le_iff_ne_zero.mpr hpos.ne',
        fun m hm => (Nat.lt_ceil.mp hm).le, Nat.le_ceil _⟩
    let f_tot : SpatialCluster d → ℝ := fun C =>
      if (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) then w_cluster d u C x else 0
    let f_small : SpatialCluster d → ℝ := fun C =>
      if (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) ∧ C.verts.card < k_vol then
        w_cluster d u C x else 0
    let f_large : SpatialCluster d → ℝ := fun C =>
      if k_vol ≤ C.verts.card then w_cluster d u C x else 0
    have hf_tot_sum : Summable f_tot := summable_ite_of_nonneg hw_u_nn hw_u_sum _
    have hf_small_sum : Summable f_small := summable_ite_of_nonneg hw_u_nn hw_u_sum _
    have hf_large_sum : Summable f_large := summable_ite_of_nonneg hw_u_nn hw_u_sum _
    have hsplit : (∑' C, f_tot C) ≤ (∑' C, f_small C) + (∑' C, f_large C) := by
      rw [← Summable.tsum_add hf_small_sum hf_large_sum]
      refine Summable.tsum_le_tsum (fun C => ?_) hf_tot_sum (hf_small_sum.add hf_large_sum)
      dsimp [f_tot, f_small, f_large]
      by_cases h1 : (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x)
      · by_cases h2 : C.verts.card < k_vol
        · have hnot : ¬ k_vol ≤ C.verts.card := not_le.mpr h2
          rw [ite_true h1, ite_true ⟨h1, h2⟩, ite_false hnot, add_zero]
        · have hge : k_vol ≤ C.verts.card := not_lt.mp h2
          have hnot : ¬ ((decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) ∧ C.verts.card < k_vol) :=
            fun h => h2 h.2
          rw [ite_true h1, ite_false hnot, ite_true hge, zero_add]
      · have hnot : ¬ ((decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) ∧ C.verts.card < k_vol) :=
          fun h => h1 h.1
        rw [ite_false h1, ite_false hnot, zero_add]
        split_ifs <;> [exact hw_u_nn C; exact le_rfl]
    -- Small volume part
    have hw_u0_nn : ∀ C : SpatialCluster d, 0 ≤ w_cluster d u₀ C x := fun C =>
      w_cluster_nonneg hu₀.1.le (hq_props C.verts u₀ hu₀_Q).2.1.le x
    let f_u0 : SpatialCluster d → ℝ := fun C =>
      if (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) then w_cluster d u₀ C x else 0
    have hw_u0_sum : Summable f_u0 :=
      summable_ite_of_nonneg hw_u0_nn (hG_hasSum u₀ hu₀_Q x).1.summable _
    have hsmall_pt : ∀ C : SpatialCluster d,
        f_small C ≤ Real.exp (L_comp * B₁ * paramDist u u₀ * l2NormR (zToR x)) * f_u0 C := by
      intro C
      dsimp [f_small, f_u0]
      by_cases h1 : (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x)
      · rw [ite_true h1]
        by_cases h2 : C.verts.card < k_vol
        · rw [ite_true ⟨h1, h2⟩]
          by_cases hmem : (0 : ZLat d) ∈ C.verts ∧ x ∈ C.verts
          · have hcomp := (hw_comp u huQ u₀ hu₀_Q x C hmem.1 hmem.2).2
            have hcard_le : (C.verts.card : ℝ) ≤ B₁ * l2NormR (zToR x) := hk_vol_lt _ h2
            have hexp_le : Real.exp (L_comp * paramDist u u₀ * (C.verts.card : ℝ)) ≤
                Real.exp (L_comp * B₁ * paramDist u u₀ * l2NormR (zToR x)) := by
              apply Real.exp_le_exp.mpr
              have hLp : 0 ≤ L_comp * paramDist u u₀ := mul_nonneg hL_nn (Real.sqrt_nonneg _)
              calc L_comp * paramDist u u₀ * (C.verts.card : ℝ)
                  ≤ L_comp * paramDist u u₀ * (B₁ * l2NormR (zToR x)) :=
                    mul_le_mul_of_nonneg_left hcard_le hLp
                _ = L_comp * B₁ * paramDist u u₀ * l2NormR (zToR x) := by ring
            exact hcomp.trans (mul_le_mul_of_nonneg_right hexp_le (hw_u0_nn C))
          · simp only [w_cluster, a_cluster_eq_zero_of_not_mem _ C x hmem, zero_mul, mul_zero, le_refl]
        · have hnot : ¬ ((decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) ∧ C.verts.card < k_vol) :=
            fun h => h2 h.2
          rw [ite_false hnot]
          exact mul_nonneg (Real.exp_pos _).le (hw_u0_nn C)
      · have hnot : ¬ ((decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) ∧ C.verts.card < k_vol) :=
          fun h => h1 h.1
        rw [ite_false hnot, ite_false h1, mul_zero]
    have hsmall_sum :
        Real.exp (dotR t_u (zToR x)) * (∑' C, f_small C) ≤
        C₂ * Real.exp (-(c₂ / 2) * l2NormR (zToR x)) := by
      have hts := Summable.tsum_le_tsum hsmall_pt hf_small_sum (hw_u0_sum.mul_left _)
      rw [tsum_mul_left] at hts
      have hdot_le : dotR t_u (zToR x) ≤
          dotR ξ₀ (zToR x) + l2NormR (t_u - ξ₀) * l2NormR (zToR x) := by
        have : dotR t_u (zToR x) = dotR ξ₀ (zToR x) + dotR (t_u - ξ₀) (zToR x) := by
          rw [← dotR_add_left, add_sub_cancel]
        rw [this]
        linarith [(le_abs_self _).trans (abs_dotR_le (t_u - ξ₀) (zToR x))]
      have hpert_le : L_comp * B₁ * paramDist u u₀ + l2NormR (t_u - ξ₀) ≤ c₂ / 2 := by
        have hp_le : paramDist u u₀ ≤ (c₂ / 2) / K_tot :=
          hu.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hK_ge : L_comp * B₁ + 2 * K_dual * l2NormR ξ₀ ≤ K_tot := by
          have : 0 ≤ 2 * K_dual := by linarith
          dsimp [K_tot]; linarith
        calc L_comp * B₁ * paramDist u u₀ + l2NormR (t_u - ξ₀)
            ≤ (L_comp * B₁ + 2 * K_dual * l2NormR ξ₀) * paramDist u u₀ := by linarith [htu_diff]
          _ ≤ K_tot * ((c₂ / 2) / K_tot) :=
              mul_le_mul hK_ge hp_le (Real.sqrt_nonneg _) hK_tot_pos.le
          _ = c₂ / 2 := mul_div_cancel₀ _ hK_tot_pos.ne'
      calc Real.exp (dotR t_u (zToR x)) * (∑' C, f_small C)
          ≤ (Real.exp (dotR ξ₀ (zToR x)) * Real.exp (l2NormR (t_u - ξ₀) * l2NormR (zToR x))) *
            (Real.exp (L_comp * B₁ * paramDist u u₀ * l2NormR (zToR x)) * (∑' C, f_u0 C)) :=
            mul_le_mul (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hdot_le) hts
              (tsum_nonneg fun C => by dsimp [f_small]; split_ifs <;> [exact hw_u_nn C; exact le_rfl])
              (by positivity)
        _ = Real.exp ((L_comp * B₁ * paramDist u u₀ + l2NormR (t_u - ξ₀)) * l2NormR (zToR x)) *
            (Real.exp (dotR ξ₀ (zToR x)) * (∑' C, f_u0 C)) := by
            rw [add_mul, Real.exp_add]; ring
        _ ≤ Real.exp ((c₂ / 2) * l2NormR (zToR x)) * (C₂ * Real.exp (-c₂ * l2NormR (zToR x))) :=
            mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpert_le (l2NormR_nonneg _)))
              (hu0_mass_gap x hx0)
              (mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun C => by
                dsimp [f_u0]; split_ifs <;> [exact hw_u0_nn C; exact le_rfl]))
              (Real.exp_pos _).le
        _ = C₂ * Real.exp (-(c₂ / 2) * l2NormR (zToR x)) := by
            have he_arg : (c₂ / 2) * l2NormR (zToR x) + (-c₂ * l2NormR (zToR x)) =
                -(c₂ / 2) * l2NormR (zToR x) := by ring
            rw [mul_left_comm, ← Real.exp_add, he_arg]
    -- Large volume part
    have hlarge_sum :
        Real.exp (dotR t_u (zToR x)) * (∑' C, f_large C) ≤
        Real.exp (-(c₂ / 2) * l2NormR (zToR x)) := by
      have hvol : (∑' C, f_large C) ≤ Real.exp (-a₀ * (k_vol : ℝ)) :=
        (hG_hasSum u huQ x).2 k_vol hk_vol_ge1
      have hdot_le : dotR t_u (zToR x) ≤ (l2NormR ξ₀ + 1) * l2NormR (zToR x) :=
        ((le_abs_self _).trans (abs_dotR_le t_u (zToR x))).trans
          (mul_le_mul_of_nonneg_right htu_norm (l2NormR_nonneg _))
      calc Real.exp (dotR t_u (zToR x)) * (∑' C, f_large C)
          ≤ Real.exp ((l2NormR ξ₀ + 1) * l2NormR (zToR x)) * Real.exp (-a₀ * (k_vol : ℝ)) :=
            mul_le_mul (Real.exp_le_exp.mpr hdot_le) hvol
              (tsum_nonneg fun C => by dsimp [f_large]; split_ifs <;> [exact hw_u_nn C; exact le_rfl])
              (Real.exp_pos _).le
        _ = Real.exp ((l2NormR ξ₀ + 1) * l2NormR (zToR x) - a₀ * (k_vol : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-(c₂ / 2) * l2NormR (zToR x)) := by
            apply Real.exp_le_exp.mpr
            have h1 : a₀ * (B₁ * l2NormR (zToR x)) ≤ a₀ * (k_vol : ℝ) :=
              mul_le_mul_of_nonneg_left hk_vol_ge ha₀_pos.le
            have h2 : c₂ * l2NormR (zToR x) ≤ (a₀ * B₁ - (l2NormR ξ₀ + 1)) * l2NormR (zToR x) :=
              mul_le_mul_of_nonneg_right hB₁_decay (l2NormR_nonneg _)
            have h3 : (c₂ / 2) * l2NormR (zToR x) ≤ c₂ * l2NormR (zToR x) :=
              mul_le_mul_of_nonneg_right (by linarith) (l2NormR_nonneg _)
            linarith only [h1, h2, h3]
    calc Real.exp (dotR t_u (zToR x)) * (∑' C, f_tot C)
        ≤ Real.exp (dotR t_u (zToR x)) * ((∑' C, f_small C) + (∑' C, f_large C)) :=
          mul_le_mul_of_nonneg_left hsplit (Real.exp_pos _).le
      _ = Real.exp (dotR t_u (zToR x)) * (∑' C, f_small C) +
          Real.exp (dotR t_u (zToR x)) * (∑' C, f_large C) := mul_add _ _ _
      _ ≤ (C₂ + 1) * Real.exp (-(c₂ / 2) * l2NormR (zToR x)) := by
          linarith [hsmall_sum, hlarge_sum]

/-! ### Section 2.1: Combinatorial Cone-Point Characterization and Cluster Shifting -/

structure IsGoodCone {d : ℕ} (ξ₀ : RVec d) (Y : Set (RVec d)) : Prop where
  zero_not_mem : (0 : RVec d) ∉ Y
  dot_pos : ∀ y ∈ Y, 0 < dotR ξ₀ y
  add_mem : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ + y₂ ∈ Y
  smul_mem : ∀ c : ℝ, 0 < c → ∀ y ∈ Y, c • y ∈ Y

lemma IsGoodCone.neg_not_mem {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) {y : RVec d} (hy : y ∈ Y) : -y ∉ Y := by
  intro hny
  have := hY.add_mem y hy (-y) hny
  rw [add_neg_cancel] at this
  exact hY.zero_not_mem this

lemma isGoodCone_coneY {d : ℕ} (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ nonzeroFieldDomain) (ξ₀ : RVec d)
    {κ c_Q : ℝ} (hκ : 0 < κ) (hc_Q : 0 < c_Q)
    (htau_low : ∀ x : RVec d, c_Q * l2NormR x ≤ tau d u₀ x) :
    IsGoodCone ξ₀ (coneY d u₀ ξ₀ κ) := by
  rcases coneY_props ext hu₀ ξ₀ hκ hc_Q htau_low with ⟨h0, hpos, hadd, hsmul, _⟩
  exact ⟨h0, fun y hy => (hpos y hy).2.2, hadd, hsmul⟩

private lemma spatialCluster_ext {d : ℕ} {C₁ C₂ : SpatialCluster d}
    (hv : C₁.verts = C₂.verts) (he : C₁.edges = C₂.edges) : C₁ = C₂ := by
  cases C₁; cases C₂; cases hv; cases he; rfl

lemma mem_edges_props {d : ℕ} (C : SpatialCluster d) {a b : ZLat d}
    (hab : s(a, b) ∈ C.edges) :
    a ∈ C.verts ∧ b ∈ C.verts ∧ isNearestNeighbor a b ∧ a ≠ b := by
  obtain ⟨x, y, heq, hx, hy, hnn⟩ := C.edges_valid s(a, b) hab
  rw [Sym2.eq_iff] at heq
  have hne_xy : x ≠ y := fun h => isNearestNeighbor_irrefl x (h ▸ hnn)
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hx, hy, hnn, hne_xy⟩
  · exact ⟨hy, hx, isNearestNeighbor_symm hnn, hne_xy.symm⟩

private lemma nn_interior_segment_ne_zToR {d : ℕ} {a b v : ZLat d}
    (hnn : isNearestNeighbor a b) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (fun i : Fin d => (1 - t) * (a i : ℝ) + t * (b i : ℝ)) ≠ zToR v := by
  intro heq
  unfold isNearestNeighbor l1NormZ at hnn
  simp only [Pi.sub_apply] at hnn
  have hex : ∃ i : Fin d, (a i - b i).natAbs = 1 := by
    by_contra hnone
    push Not at hnone
    have hpos : ∃ i : Fin d, 0 < (a i - b i).natAbs := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin d, (a i - b i).natAbs = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
      rw [h0] at hnn
      exact Nat.zero_ne_one hnn
    rcases hpos with ⟨i, hi⟩
    have hge2 : 2 ≤ (a i - b i).natAbs := by have := hnone i; omega
    have hle := Finset.single_le_sum (f := fun j : Fin d => (a j - b j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hnn] at hle
    omega
  rcases hex with ⟨i, hi⟩
  have hcoord := congrFun heq i
  dsimp [zToR] at hcoord
  have hdiff : a i - b i = 1 ∨ a i - b i = -1 := by
    rcases Int.natAbs_eq (a i - b i) with h | h
    · left; omega
    · right; omega
  rcases hdiff with h1 | hm1
  · have hai : (a i : ℝ) = (b i : ℝ) + 1 := by
      have : a i = b i + 1 := by omega
      exact_mod_cast this
    rw [hai] at hcoord
    have hlt1 : (b i : ℝ) < (v i : ℝ) := by linarith
    have hlt2 : (v i : ℝ) < ((b i + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hz1 : b i < v i := Int.cast_lt.mp hlt1
    have hz2 : v i < b i + 1 := Int.cast_lt.mp hlt2
    omega
  · have hbi : (b i : ℝ) = (a i : ℝ) + 1 := by
      have : b i = a i + 1 := by omega
      exact_mod_cast this
    rw [hbi] at hcoord
    have hlt1 : (a i : ℝ) < (v i : ℝ) := by linarith
    have hlt2 : (v i : ℝ) < ((a i + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hz1 : a i < v i := Int.cast_lt.mp hlt1
    have hz2 : v i < a i + 1 := Int.cast_lt.mp hlt2
    omega

lemma isYConePoint_iff_verts_and_edges {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (C : SpatialCluster d) (v : ZLat d) :
    IsYConePoint Y C v ↔
      v ∈ C.verts ∧
      (∀ u ∈ C.verts, u ≠ v → (zToR u - zToR v) ∈ Y ∨ (zToR v - zToR u) ∈ Y) ∧
      (∀ a b : ZLat d, s(a, b) ∈ C.edges →
        ¬ ((zToR a - zToR v) ∈ Y ∧ (zToR v - zToR b) ∈ Y)) := by
  constructor
  · rintro ⟨hv, hseg⟩
    refine ⟨hv, ?_, ?_⟩
    · intro u hu huv
      exact hseg (zToR u) (Or.inl ⟨u, hu, rfl⟩) (fun h => huv (zToR_injective h))
    · rintro a b hab ⟨haY, hbY⟩
      have hnn := (mem_edges_props C hab).2.2.1
      let α := dotR ξ₀ (zToR a - zToR v)
      let β := dotR ξ₀ (zToR v - zToR b)
      have hα : 0 < α := hY.dot_pos _ haY
      have hβ : 0 < β := hY.dot_pos _ hbY
      let t := α / (α + β)
      have ht0 : 0 < t := div_pos hα (add_pos hα hβ)
      have ht1 : t < 1 := (div_lt_one (add_pos hα hβ)).mpr (by linarith)
      let p : RVec d := fun i => (1 - t) * (a i : ℝ) + t * (b i : ℝ)
      have hp_mem : p ∈ clusterSegmentPts C := Or.inr ⟨a, b, hab, t, ht0.le, ht1.le, rfl⟩
      have hp_ne : p ≠ zToR v := nn_interior_segment_ne_zToR hnn ht0 ht1
      have hp_sub : p - zToR v = (1 - t) • (zToR a - zToR v) - t • (zToR v - zToR b) := by
        funext i; dsimp [p, zToR]; ring
      have hdot0 : dotR ξ₀ (p - zToR v) = 0 := by
        rw [hp_sub, dotR_sub_right, dotR_smul_right, dotR_smul_right]
        change (1 - t) * α - t * β = 0
        dsimp [t]
        have hden : α + β ≠ 0 := (add_pos hα hβ).ne'
        field_simp [hden]; ring
      rcases hseg p hp_mem hp_ne with hpY | hvpY
      · exact (lt_irrefl (0 : ℝ)) (hdot0 ▸ hY.dot_pos _ hpY)
      · have hneg : dotR ξ₀ (zToR v - p) = 0 := by
          have : zToR v - p = -(p - zToR v) := by abel
          rw [this, dotR_neg_right, hdot0, neg_zero]
        exact (lt_irrefl (0 : ℝ)) (hneg ▸ hY.dot_pos _ hvpY)
  · rintro ⟨hv, hverts, hedges⟩
    refine ⟨hv, fun p hp hp_ne => ?_⟩
    rcases hp with ⟨u, hu, rfl⟩ | ⟨a, b, hab, t, ht0, ht1, rfl⟩
    · exact hverts u hu (fun h => hp_ne (congrArg zToR h))
    · rcases mem_edges_props C hab with ⟨ha, hb, _, hab_ne⟩
      let p : RVec d := fun i => (1 - t) * (a i : ℝ) + t * (b i : ℝ)
      have hp_sub : p - zToR v = (1 - t) • (zToR a - zToR v) + t • (zToR b - zToR v) := by
        funext i; dsimp [p, zToR]; ring
      have hvp_sub : zToR v - p = (1 - t) • (zToR v - zToR a) + t • (zToR v - zToR b) := by
        funext i; dsimp [p, zToR]; ring
      by_cases hav : a = v
      · subst hav
        have hbv : b ≠ a := hab_ne.symm
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h => hp_ne (by
          subst h; funext i; simp [zToR]))
        rcases hverts b hb hbv with hbY | hvbY
        · left; rw [hp_sub]; simp only [sub_self, smul_zero, zero_add]; exact hY.smul_mem t ht_pos _ hbY
        · right; rw [hvp_sub]; simp only [sub_self, smul_zero, zero_add]; exact hY.smul_mem t ht_pos _ hvbY
      · by_cases hbv : b = v
        · subst hbv
          have h1t_pos : 0 < 1 - t := lt_of_le_of_ne (sub_nonneg.mpr ht1) (fun h => hp_ne (by
            have ht_eq1 : t = 1 := by linarith
            subst ht_eq1; funext i; simp [zToR]))
          rcases hverts a ha hav with haY | hvaY
          · left; rw [hp_sub]; simp only [sub_self, smul_zero, add_zero]; exact hY.smul_mem _ h1t_pos _ haY
          · right; rw [hvp_sub]; simp only [sub_self, smul_zero, add_zero]; exact hY.smul_mem _ h1t_pos _ hvaY
        · have hconv : ∀ x₁ ∈ Y, ∀ x₂ ∈ Y, (1 - t) • x₁ + t • x₂ ∈ Y := by
            intro x₁ hx₁ x₂ hx₂
            rcases eq_or_lt_of_le ht0 with rfl | ht_pos
            · simpa using hx₁
            · rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
              · simpa using hx₂
              · exact hY.add_mem _ (hY.smul_mem _ (sub_pos.mpr ht_lt1) _ hx₁)
                  _ (hY.smul_mem _ ht_pos _ hx₂)
          rcases hverts a ha hav with haY | hvaY <;> rcases hverts b hb hbv with hbY | hvbY
          · left; rw [hp_sub]; exact hconv _ haY _ hbY
          · exact (hedges a b hab ⟨haY, hvbY⟩).elim
          · have hab_swap : s(b, a) ∈ C.edges := Sym2.eq_swap ▸ hab
            exact (hedges b a hab_swap ⟨hbY, hvaY⟩).elim
          · right; rw [hvp_sub]; exact hconv _ hvaY _ hvbY

private lemma sym2_map_pair {α β : Type*} (f : α → β) (x y : α) :
    Sym2.map f s(x, y) = s(f x, f y) := by simp

private def shiftCluster {d : ℕ} (v : ZLat d) (C : SpatialCluster d) : SpatialCluster d where
  verts := C.verts.image (· + v)
  edges := C.edges.image (Sym2.map (· + v))
  verts_nonempty := C.verts_nonempty.image _
  edges_valid := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    obtain ⟨x, y, rfl, hx, hy, hnn⟩ := C.edges_valid e₀ he₀
    refine ⟨x + v, y + v, sym2_map_pair _ x y,
      Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hy, ?_⟩
    simpa [isNearestNeighbor, add_sub_add_right_eq_sub] using hnn
  connected := by
    intro x' hx' y' hy'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    have hconn := C.connected x hx y hy
    clear hx' hy' hx hy
    induction hconn using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
      refine Relation.ReflTransGen.head ?_ ih
      rw [← sym2_map_pair (· + v) a b]
      exact Finset.mem_image_of_mem _ hab

private lemma shiftCluster_zero {d : ℕ} (C : SpatialCluster d) :
    shiftCluster (0 : ZLat d) C = C := by
  apply spatialCluster_ext
  · ext u; simp [shiftCluster]
  · ext e
    simp only [shiftCluster, Finset.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have : Sym2.map (· + (0 : ZLat d)) e₀ = e₀ := by
        refine Sym2.ind (fun x y => ?_) e₀
        simp
      rwa [this]
    · intro he
      refine ⟨e, he, ?_⟩
      refine Sym2.ind (fun x y => ?_) e
      simp

private lemma shiftCluster_add {d : ℕ} (v₁ v₂ : ZLat d) (C : SpatialCluster d) :
    shiftCluster v₂ (shiftCluster v₁ C) = shiftCluster (v₁ + v₂) C := by
  apply spatialCluster_ext
  · ext u
    simp only [shiftCluster, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, (add_assoc z v₁ v₂).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z + v₁, ⟨z, hz, rfl⟩, add_assoc z v₁ v₂⟩
  · ext e
    simp only [shiftCluster, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      refine ⟨e₀, he₀, ?_⟩
      refine Sym2.ind (fun x y => ?_) e₀
      simp [add_assoc]
    · rintro ⟨e₀, he₀, rfl⟩
      refine ⟨Sym2.map (· + v₁) e₀, ⟨e₀, he₀, rfl⟩, ?_⟩
      refine Sym2.ind (fun x y => ?_) e₀
      simp [add_assoc]

private lemma shiftCluster_neg_cancel {d : ℕ} (v : ZLat d) (C : SpatialCluster d) :
    shiftCluster (-v) (shiftCluster v C) = C := by
  rw [shiftCluster_add, add_neg_cancel, shiftCluster_zero]

lemma reflTransGen_symm {d : ℕ} {E : Finset (Sym2 (ZLat d))} {x y : ZLat d}
    (h : Relation.ReflTransGen (fun a b => s(a, b) ∈ E) x y) :
    Relation.ReflTransGen (fun a b => s(a, b) ∈ E) y x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b hab _ ih =>
    exact ih.tail (Sym2.eq_swap ▸ hab)

private lemma reflTransGen_mono {d : ℕ} {E₁ E₂ : Finset (Sym2 (ZLat d))} (hE : E₁ ⊆ E₂)
    {x y : ZLat d} (h : Relation.ReflTransGen (fun a b => s(a, b) ∈ E₁) x y) :
    Relation.ReflTransGen (fun a b => s(a, b) ∈ E₂) x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | @head a b hab _ ih => exact Relation.ReflTransGen.head (hE hab) ih

/-! ### Section 2.2: Master Two-Piece Cone Cut-and-Glue -/

def glueClusterAt {d : ℕ} (v : ZLat d) (C₁ C₂ : SpatialCluster d)
    (hv₁ : v ∈ C₁.verts) (h0₂ : (0 : ZLat d) ∈ C₂.verts) : SpatialCluster d where
  verts := C₁.verts ∪ (shiftCluster v C₂).verts
  edges := C₁.edges ∪ (shiftCluster v C₂).edges
  verts_nonempty := ⟨v, Finset.mem_union_left _ hv₁⟩
  edges_valid := by
    intro e he
    rcases Finset.mem_union.mp he with he₁ | he₂
    · obtain ⟨x, y, rfl, hx, hy, hnn⟩ := C₁.edges_valid e he₁
      exact ⟨x, y, rfl, Finset.mem_union_left _ hx, Finset.mem_union_left _ hy, hnn⟩
    · obtain ⟨x, y, rfl, hx, hy, hnn⟩ := (shiftCluster v C₂).edges_valid e he₂
      exact ⟨x, y, rfl, Finset.mem_union_right _ hx, Finset.mem_union_right _ hy, hnn⟩
  connected := by
    intro x hx y hy
    have hv₂ : v ∈ (shiftCluster v C₂).verts := by
      simpa [shiftCluster] using Finset.mem_image_of_mem (· + v) h0₂
    have hto_v : ∀ u ∈ C₁.verts ∪ (shiftCluster v C₂).verts,
        Relation.ReflTransGen (fun a b => s(a, b) ∈ C₁.edges ∪ (shiftCluster v C₂).edges) u v := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu₁ | hu₂
      · exact reflTransGen_mono Finset.subset_union_left (C₁.connected u hu₁ v hv₁)
      · exact reflTransGen_mono Finset.subset_union_right ((shiftCluster v C₂).connected u hu₂ v hv₂)
    exact (hto_v x hx).trans (reflTransGen_symm (hto_v y hy))

private lemma glueClusterAt_cone_props {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) {v : ZLat d} {C₁ C₂ : SpatialCluster d}
    (hv₁ : v ∈ C₁.verts) (h0₂ : (0 : ZLat d) ∈ C₂.verts)
    (hleft : ∀ u ∈ C₁.verts, u = v ∨ zToR v - zToR u ∈ Y)
    (hright : ∀ w ∈ C₂.verts, w = 0 ∨ zToR w ∈ Y) :
    let G := glueClusterAt v C₁ C₂ hv₁ h0₂
    C₁.verts ∩ (shiftCluster v C₂).verts = {v} ∧
    Disjoint C₁.edges (shiftCluster v C₂).edges ∧
    IsYConePoint Y G v ∧
    (∀ u ∈ C₁.verts, u ≠ v → (IsYConePoint Y G u ↔ IsYConePoint Y C₁ u)) ∧
    (∀ w ∈ C₂.verts, w ≠ 0 → (IsYConePoint Y G (w + v) ↔ IsYConePoint Y C₂ w)) := by
  intro G
  have hsh_right : ∀ u ∈ (shiftCluster v C₂).verts, u = v ∨ zToR u - zToR v ∈ Y := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    rcases hright w hw with rfl | hwY
    · left; simp
    · right; simpa [zToR_add] using hwY
  have hv₂ : v ∈ (shiftCluster v C₂).verts := by
    simpa [shiftCluster] using Finset.mem_image_of_mem (· + v) h0₂
  have hinter : C₁.verts ∩ (shiftCluster v C₂).verts = {v} := by
    ext u
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hu₁, hu₂⟩
      rcases hleft u hu₁ with rfl | h1
      · rfl
      · rcases hsh_right u hu₂ with rfl | h2
        · rfl
        · exfalso
          have : -(zToR v - zToR u) = zToR u - zToR v := by abel
          exact hY.neg_not_mem h1 (this ▸ h2)
    · rintro rfl; exact ⟨hv₁, hv₂⟩
  have hdisj : Disjoint C₁.edges (shiftCluster v C₂).edges := by
    refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
    obtain ⟨a, b, rfl, ha₁, hb₁, hnn⟩ := C₁.edges_valid e he₁
    rcases mem_edges_props (shiftCluster v C₂) he₂ with ⟨ha₂, hb₂, _, hab_ne⟩
    have ha_v : a = v := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨ha₁, ha₂⟩)
    have hb_v : b = v := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hb₁, hb₂⟩)
    exact hab_ne (ha_v.trans hb_v.symm)
  have hcone_v : IsYConePoint Y G v := by
    rw [isYConePoint_iff_verts_and_edges hY]
    refine ⟨Finset.mem_union_left _ hv₁, ?_, ?_⟩
    · intro u hu huv
      rcases Finset.mem_union.mp hu with hu₁ | hu₂
      · right; exact (hleft u hu₁).resolve_left huv
      · left; exact (hsh_right u hu₂).resolve_left huv
    · rintro a b hab ⟨haY, hbY⟩
      rcases Finset.mem_union.mp hab with hab₁ | hab₂
      · have ha₁ := (mem_edges_props C₁ hab₁).1
        rcases hleft a ha₁ with rfl | haL
        · rw [sub_self] at haY; exact hY.zero_not_mem haY
        · have : -(zToR a - zToR v) = zToR v - zToR a := by abel
          exact hY.neg_not_mem haY (this ▸ haL)
      · have hb₂ := (mem_edges_props (shiftCluster v C₂) hab₂).2.1
        rcases hsh_right b hb₂ with rfl | hbR
        · rw [sub_self] at hbY; exact hY.zero_not_mem hbY
        · have : -(zToR v - zToR b) = zToR b - zToR v := by abel
          exact hY.neg_not_mem hbY (this ▸ hbR)
  have hcone_left : ∀ u ∈ C₁.verts, u ≠ v → (IsYConePoint Y G u ↔ IsYConePoint Y C₁ u) := by
    intro u hu₁ huv
    have huL : zToR v - zToR u ∈ Y := (hleft u hu₁).resolve_left huv
    have hC2_gt_u : ∀ z ∈ (shiftCluster v C₂).verts, zToR z - zToR u ∈ Y := by
      intro z hz
      rcases hsh_right z hz with rfl | hzR
      · exact huL
      · have : zToR z - zToR u = (zToR z - zToR v) + (zToR v - zToR u) := by abel
        rw [this]; exact hY.add_mem _ hzR _ huL
    rw [isYConePoint_iff_verts_and_edges hY, isYConePoint_iff_verts_and_edges hY]
    constructor
    · rintro ⟨_, hverts, hedges⟩
      exact ⟨hu₁, fun z hz hzu => hverts z (Finset.mem_union_left _ hz) hzu,
        fun a b hab => hedges a b (Finset.mem_union_left _ hab)⟩
    · rintro ⟨_, hverts, hedges⟩
      refine ⟨Finset.mem_union_left _ hu₁, ?_, ?_⟩
      · intro z hz hzu
        rcases Finset.mem_union.mp hz with hz₁ | hz₂
        · exact hverts z hz₁ hzu
        · left; exact hC2_gt_u z hz₂
      · rintro a b hab ⟨haY, hbY⟩
        rcases Finset.mem_union.mp hab with hab₁ | hab₂
        · exact hedges a b hab₁ ⟨haY, hbY⟩
        · have hb₂ := (mem_edges_props (shiftCluster v C₂) hab₂).2.1
          have hbR := hC2_gt_u b hb₂
          have : -(zToR u - zToR b) = zToR b - zToR u := by abel
          exact hY.neg_not_mem hbY (this ▸ hbR)
  have hcone_right : ∀ w ∈ C₂.verts, w ≠ 0 → (IsYConePoint Y G (w + v) ↔ IsYConePoint Y C₂ w) := by
    intro w hw₂ hw0
    have hwR : zToR w ∈ Y := (hright w hw₂).resolve_left hw0
    have hC1_lt_w : ∀ z ∈ C₁.verts, zToR (w + v) - zToR z ∈ Y := by
      intro z hz
      rcases hleft z hz with rfl | hzL
      · simpa [zToR_add] using hwR
      · have : zToR (w + v) - zToR z = zToR w + (zToR v - zToR z) := by
          rw [zToR_add]; abel
        rw [this]; exact hY.add_mem _ hwR _ hzL
    rw [isYConePoint_iff_verts_and_edges hY, isYConePoint_iff_verts_and_edges hY]
    constructor
    · rintro ⟨_, hverts, hedges⟩
      refine ⟨hw₂, ?_, ?_⟩
      · intro z hz hzw
        have hz_mem : z + v ∈ G.verts :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem (· + v) hz)
        have hne : z + v ≠ w + v := fun h => hzw (add_right_cancel h)
        have h := hverts (z + v) hz_mem hne
        simpa [zToR_add, add_sub_add_right_eq_sub] using h
      · rintro a b hab ⟨haY, hbY⟩
        have hab_sh : s(a + v, b + v) ∈ G.edges := by
          refine Finset.mem_union_right _ ?_
          rw [← sym2_map_pair (· + v) a b]
          exact Finset.mem_image_of_mem _ hab
        refine hedges (a + v) (b + v) hab_sh ?_
        simpa [zToR_add, add_sub_add_right_eq_sub] using And.intro haY hbY
    · rintro ⟨_, hverts, hedges⟩
      refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem (· + v) hw₂), ?_, ?_⟩
      · intro z hz hzw
        rcases Finset.mem_union.mp hz with hz₁ | hz₂
        · right; exact hC1_lt_w z hz₁
        · rcases Finset.mem_image.mp hz₂ with ⟨z₀, hz₀, rfl⟩
          have hne : z₀ ≠ w := fun h => hzw (congrArg (· + v) h)
          simpa [zToR_add, add_sub_add_right_eq_sub] using hverts z₀ hz₀ hne
      · rintro a b hab ⟨haY, hbY⟩
        rcases Finset.mem_union.mp hab with hab₁ | hab₂
        · have ha₁ := (mem_edges_props C₁ hab₁).1
          have haL := hC1_lt_w a ha₁
          have : -(zToR a - zToR (w + v)) = zToR (w + v) - zToR a := by abel
          exact hY.neg_not_mem haY (this ▸ haL)
        · rcases Finset.mem_image.mp hab₂ with ⟨e₀, he₀, heq⟩
          obtain ⟨a₀, b₀, rfl, _, _, _⟩ := C₂.edges_valid e₀ he₀
          rw [sym2_map_pair, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine hedges a₀ b₀ he₀ ?_
            simpa [zToR_add, add_sub_add_right_eq_sub] using And.intro haY hbY
          · refine hedges b₀ a₀ (Sym2.eq_swap ▸ he₀) ?_
            simpa [zToR_add, add_sub_add_right_eq_sub] using And.intro haY hbY
  exact ⟨hinter, hdisj, hcone_v, hcone_left, hcone_right⟩

private noncomputable def splitClusterLeft {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (C : SpatialCluster d) (v : ZLat d)
    (hcone : IsYConePoint Y C v) : SpatialCluster d := by
  classical
  let hchar := (isYConePoint_iff_verts_and_edges hY C v).mp hcone
  let V₁ := C.verts.filter (fun u => u = v ∨ zToR v - zToR u ∈ Y)
  let V₂ := C.verts.filter (fun u => u = v ∨ zToR u - zToR v ∈ Y)
  let E₁ := C.edges.filter (fun e => ∀ u ∈ e, u ∈ V₁)
  let E₂ := C.edges.filter (fun e => ∀ u ∈ e, u ∈ V₂)
  have hv₁ : v ∈ V₁ := Finset.mem_filter.mpr ⟨hchar.1, Or.inl rfl⟩
  have hedges_split : ∀ e ∈ C.edges, e ∈ E₁ ∨ e ∈ E₂ := by
    intro e he
    obtain ⟨a, b, rfl, ha, hb, _⟩ := C.edges_valid e he
    by_cases ha₁ : a ∈ V₁
    · by_cases hb₁ : b ∈ V₁
      · left
        refine Finset.mem_filter.mpr ⟨he, fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
      · right
        have hav : a = v := by
          rcases (Finset.mem_filter.mp ha₁).2 with rfl | haL
          · rfl
          · have hbv : b ≠ v := fun h => hb₁ (Finset.mem_filter.mpr ⟨hb, Or.inl h⟩)
            rcases hchar.2.1 b hb hbv with hbR | hbL
            · exact (hchar.2.2 b a (Sym2.eq_swap ▸ he) ⟨hbR, haL⟩).elim
            · exact (hb₁ (Finset.mem_filter.mpr ⟨hb, Or.inr hbL⟩)).elim
        have hb₂ : b ∈ V₂ := by
          have hbv : b ≠ v := fun h => hb₁ (Finset.mem_filter.mpr ⟨hb, Or.inl h⟩)
          rcases hchar.2.1 b hb hbv with hbR | hbL
          · exact Finset.mem_filter.mpr ⟨hb, Or.inr hbR⟩
          · exact (hb₁ (Finset.mem_filter.mpr ⟨hb, Or.inr hbL⟩)).elim
        refine Finset.mem_filter.mpr ⟨he, fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨ha, Or.inl hav⟩
        · exact hb₂
    · right
      have hav : a ≠ v := fun h => ha₁ (Finset.mem_filter.mpr ⟨ha, Or.inl h⟩)
      have haR : zToR a - zToR v ∈ Y := by
        rcases hchar.2.1 a ha hav with haR | haL
        · exact haR
        · exact (ha₁ (Finset.mem_filter.mpr ⟨ha, Or.inr haL⟩)).elim
      have ha₂ : a ∈ V₂ := Finset.mem_filter.mpr ⟨ha, Or.inr haR⟩
      have hb₂ : b ∈ V₂ := by
        by_cases hbv : b = v
        · exact Finset.mem_filter.mpr ⟨hb, Or.inl hbv⟩
        · rcases hchar.2.1 b hb hbv with hbR | hbL
          · exact Finset.mem_filter.mpr ⟨hb, Or.inr hbR⟩
          · exact (hchar.2.2 a b he ⟨haR, hbL⟩).elim
      refine Finset.mem_filter.mpr ⟨he, fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
  have hto_v : ∀ z, Relation.ReflTransGen (fun a b => s(a, b) ∈ C.edges) z v →
      z ∈ V₁ → Relation.ReflTransGen (fun a b => s(a, b) ∈ E₁) z v := by
    intro z hwalk
    induction hwalk using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
      intro ha₁
      by_cases hav : a = v
      · subst hav; exact Relation.ReflTransGen.refl
      · have ha_not₂ : a ∉ V₂ := by
          intro ha₂
          have haL := (Finset.mem_filter.mp ha₁).2.resolve_left hav
          have haR := (Finset.mem_filter.mp ha₂).2.resolve_left hav
          have : -(zToR v - zToR a) = zToR a - zToR v := by abel
          exact hY.neg_not_mem haL (this ▸ haR)
        have hab₁ : s(a, b) ∈ E₁ := by
          rcases hedges_split s(a, b) hab with h1 | h2
          · exact h1
          · exfalso; exact ha_not₂ ((Finset.mem_filter.mp h2).2 a (Sym2.mem_mk_left a b))
        have hb₁ : b ∈ V₁ := (Finset.mem_filter.mp hab₁).2 b (Sym2.mem_mk_right a b)
        exact Relation.ReflTransGen.head hab₁ (ih hb₁)
  exact
    { verts := V₁
      edges := E₁
      verts_nonempty := ⟨v, hv₁⟩
      edges_valid := fun e he => by
        rcases Finset.mem_filter.mp he with ⟨heC, hV₁⟩
        obtain ⟨x, y, rfl, _, _, hnn⟩ := C.edges_valid e heC
        exact ⟨x, y, rfl, hV₁ x (Sym2.mem_mk_left x y), hV₁ y (Sym2.mem_mk_right x y), hnn⟩
      connected := fun x hx y hy =>
        (hto_v x (C.connected x (Finset.mem_filter.mp hx).1 v hchar.1) hx).trans
          (reflTransGen_symm (hto_v y (C.connected y (Finset.mem_filter.mp hy).1 v hchar.1) hy)) }

private noncomputable def splitClusterRightShifted {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (C : SpatialCluster d) (v : ZLat d)
    (hcone : IsYConePoint Y C v) : SpatialCluster d := by
  classical
  let hchar := (isYConePoint_iff_verts_and_edges hY C v).mp hcone
  let V₁ := C.verts.filter (fun u => u = v ∨ zToR v - zToR u ∈ Y)
  let V₂ := C.verts.filter (fun u => u = v ∨ zToR u - zToR v ∈ Y)
  let E₁ := C.edges.filter (fun e => ∀ u ∈ e, u ∈ V₁)
  let E₂ := C.edges.filter (fun e => ∀ u ∈ e, u ∈ V₂)
  have hv₂ : v ∈ V₂ := Finset.mem_filter.mpr ⟨hchar.1, Or.inl rfl⟩
  have hedges_split : ∀ e ∈ C.edges, e ∈ E₁ ∨ e ∈ E₂ := by
    intro e he
    obtain ⟨a, b, rfl, ha, hb, _⟩ := C.edges_valid e he
    by_cases ha₂ : a ∈ V₂
    · by_cases hb₂ : b ∈ V₂
      · right
        refine Finset.mem_filter.mpr ⟨he, fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
      · left
        have hav : a = v := by
          rcases (Finset.mem_filter.mp ha₂).2 with rfl | haR
          · rfl
          · have hbv : b ≠ v := fun h => hb₂ (Finset.mem_filter.mpr ⟨hb, Or.inl h⟩)
            rcases hchar.2.1 b hb hbv with hbR | hbL
            · exact (hb₂ (Finset.mem_filter.mpr ⟨hb, Or.inr hbR⟩)).elim
            · exact (hchar.2.2 a b he ⟨haR, hbL⟩).elim
        have hb₁ : b ∈ V₁ := by
          have hbv : b ≠ v := fun h => hb₂ (Finset.mem_filter.mpr ⟨hb, Or.inl h⟩)
          rcases hchar.2.1 b hb hbv with hbR | hbL
          · exact (hb₂ (Finset.mem_filter.mpr ⟨hb, Or.inr hbR⟩)).elim
          · exact Finset.mem_filter.mpr ⟨hb, Or.inr hbL⟩
        refine Finset.mem_filter.mpr ⟨he, fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨ha, Or.inl hav⟩
        · exact hb₁
    · left
      have hav : a ≠ v := fun h => ha₂ (Finset.mem_filter.mpr ⟨ha, Or.inl h⟩)
      have haL : zToR v - zToR a ∈ Y := by
        rcases hchar.2.1 a ha hav with haR | haL
        · exact (ha₂ (Finset.mem_filter.mpr ⟨ha, Or.inr haR⟩)).elim
        · exact haL
      have ha₁ : a ∈ V₁ := Finset.mem_filter.mpr ⟨ha, Or.inr haL⟩
      have hb₁ : b ∈ V₁ := by
        by_cases hbv : b = v
        · exact Finset.mem_filter.mpr ⟨hb, Or.inl hbv⟩
        · rcases hchar.2.1 b hb hbv with hbR | hbL
          · exact (hchar.2.2 b a (Sym2.eq_swap ▸ he) ⟨hbR, haL⟩).elim
          · exact Finset.mem_filter.mpr ⟨hb, Or.inr hbL⟩
      refine Finset.mem_filter.mpr ⟨he, fun u hu => ?_⟩
      rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
  have hto_v : ∀ z, Relation.ReflTransGen (fun a b => s(a, b) ∈ C.edges) z v →
      z ∈ V₂ → Relation.ReflTransGen (fun a b => s(a, b) ∈ E₂) z v := by
    intro z hwalk
    induction hwalk using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
      intro ha₂
      by_cases hav : a = v
      · subst hav; exact Relation.ReflTransGen.refl
      · have ha_not₁ : a ∉ V₁ := by
          intro ha₁
          have haL := (Finset.mem_filter.mp ha₁).2.resolve_left hav
          have haR := (Finset.mem_filter.mp ha₂).2.resolve_left hav
          have : -(zToR v - zToR a) = zToR a - zToR v := by abel
          exact hY.neg_not_mem haL (this ▸ haR)
        have hab₂ : s(a, b) ∈ E₂ := by
          rcases hedges_split s(a, b) hab with h1 | h2
          · exfalso; exact ha_not₁ ((Finset.mem_filter.mp h1).2 a (Sym2.mem_mk_left a b))
          · exact h2
        have hb₂ : b ∈ V₂ := (Finset.mem_filter.mp hab₂).2 b (Sym2.mem_mk_right a b)
        exact Relation.ReflTransGen.head hab₂ (ih hb₂)
  exact
    { verts := V₂
      edges := E₂
      verts_nonempty := ⟨v, hv₂⟩
      edges_valid := fun e he => by
        rcases Finset.mem_filter.mp he with ⟨heC, hV₂⟩
        obtain ⟨x, y, rfl, _, _, hnn⟩ := C.edges_valid e heC
        exact ⟨x, y, rfl, hV₂ x (Sym2.mem_mk_left x y), hV₂ y (Sym2.mem_mk_right x y), hnn⟩
      connected := fun x hx y hy =>
        (hto_v x (C.connected x (Finset.mem_filter.mp hx).1 v hchar.1) hx).trans
          (reflTransGen_symm (hto_v y (C.connected y (Finset.mem_filter.mp hy).1 v hchar.1) hy)) }

private noncomputable def splitClusterRight {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (C : SpatialCluster d) (v : ZLat d)
    (hcone : IsYConePoint Y C v) : SpatialCluster d :=
  shiftCluster (-v) (splitClusterRightShifted hY C v hcone)

private lemma split_glue_roundtrip {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) :
    (∀ (C : SpatialCluster d) (v : ZLat d) (hcone : IsYConePoint Y C v),
      let C₁ := splitClusterLeft hY C v hcone
      let C₂ := splitClusterRight hY C v hcone
      ∃ (hv₁ : v ∈ C₁.verts) (h0₂ : (0 : ZLat d) ∈ C₂.verts),
        (∀ u ∈ C₁.verts, u = v ∨ zToR v - zToR u ∈ Y) ∧
        (∀ w ∈ C₂.verts, w = 0 ∨ zToR w ∈ Y) ∧
        glueClusterAt v C₁ C₂ hv₁ h0₂ = C) ∧
    (∀ (v : ZLat d) (C₁ C₂ : SpatialCluster d)
      (hv₁ : v ∈ C₁.verts) (h0₂ : (0 : ZLat d) ∈ C₂.verts)
      (hleft : ∀ u ∈ C₁.verts, u = v ∨ zToR v - zToR u ∈ Y)
      (hright : ∀ w ∈ C₂.verts, w = 0 ∨ zToR w ∈ Y),
      let G := glueClusterAt v C₁ C₂ hv₁ h0₂
      let hcone := (glueClusterAt_cone_props hY hv₁ h0₂ hleft hright).2.2.1
      splitClusterLeft hY G v hcone = C₁ ∧
      splitClusterRight hY G v hcone = C₂) := by
  classical
  constructor
  · intro C v hcone
    let C₁ := splitClusterLeft hY C v hcone
    let C₂ := splitClusterRight hY C v hcone
    have hchar := (isYConePoint_iff_verts_and_edges hY C v).mp hcone
    have hv₁ : v ∈ C₁.verts := Finset.mem_filter.mpr ⟨hchar.1, Or.inl rfl⟩
    have hv_sh : v ∈ (splitClusterRightShifted hY C v hcone).verts :=
      Finset.mem_filter.mpr ⟨hchar.1, Or.inl rfl⟩
    have h0₂ : (0 : ZLat d) ∈ C₂.verts := by
      have : v + (-v) ∈ C₂.verts := Finset.mem_image_of_mem (· + (-v)) hv_sh
      simpa using this
    have hleft : ∀ u ∈ C₁.verts, u = v ∨ zToR v - zToR u ∈ Y :=
      fun u hu => (Finset.mem_filter.mp hu).2
    have hright : ∀ w ∈ C₂.verts, w = 0 ∨ zToR w ∈ Y := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
      rcases (Finset.mem_filter.mp hu).2 with rfl | huR
      · left; simp
      · right; simpa [zToR_add, zToR_neg, sub_eq_add_neg] using huR
    refine ⟨hv₁, h0₂, hleft, hright, ?_⟩
    have hsh_cancel : shiftCluster v C₂ = splitClusterRightShifted hY C v hcone := by
      dsimp [C₂, splitClusterRight]
      rw [shiftCluster_add, neg_add_cancel, shiftCluster_zero]
    apply spatialCluster_ext
    · change C₁.verts ∪ (shiftCluster v C₂).verts = C.verts
      rw [hsh_cancel]
      ext u
      simp only [C₁, splitClusterLeft, splitClusterRightShifted, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu
        by_cases huv : u = v
        · exact Or.inl ⟨hu, Or.inl huv⟩
        · rcases hchar.2.1 u hu huv with huR | huL
          · exact Or.inr ⟨hu, Or.inr huR⟩
          · exact Or.inl ⟨hu, Or.inr huL⟩
    · change C₁.edges ∪ (shiftCluster v C₂).edges = C.edges
      rw [hsh_cancel]
      ext e
      simp only [C₁, splitClusterLeft, splitClusterRightShifted, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        obtain ⟨a, b, rfl, ha, hb, _⟩ := C.edges_valid e he
        by_cases hav : a = v
        · by_cases hbv : b = v
          · left; refine ⟨he, fun u hu => ?_⟩
            rcases Sym2.mem_iff.mp hu with hua | hub
            · rw [hua]; exact ⟨ha, Or.inl hav⟩
            · rw [hub]; exact ⟨hb, Or.inl hbv⟩
          · rcases hchar.2.1 b hb hbv with hbR | hbL
            · right; refine ⟨he, fun u hu => ?_⟩
              rcases Sym2.mem_iff.mp hu with hua | hub
              · rw [hua]; exact ⟨ha, Or.inl hav⟩
              · rw [hub]; exact ⟨hb, Or.inr hbR⟩
            · left; refine ⟨he, fun u hu => ?_⟩
              rcases Sym2.mem_iff.mp hu with hua | hub
              · rw [hua]; exact ⟨ha, Or.inl hav⟩
              · rw [hub]; exact ⟨hb, Or.inr hbL⟩
        · rcases hchar.2.1 a ha hav with haR | haL
          · right; refine ⟨he, fun u hu => ?_⟩
            rcases Sym2.mem_iff.mp hu with hua | hub
            · rw [hua]; exact ⟨ha, Or.inr haR⟩
            · rw [hub]
              by_cases hbv : b = v
              · exact ⟨hb, Or.inl hbv⟩
              · rcases hchar.2.1 b hb hbv with hbR | hbL
                · exact ⟨hb, Or.inr hbR⟩
                · exact (hchar.2.2 a b he ⟨haR, hbL⟩).elim
          · left; refine ⟨he, fun u hu => ?_⟩
            rcases Sym2.mem_iff.mp hu with hua | hub
            · rw [hua]; exact ⟨ha, Or.inr haL⟩
            · rw [hub]
              by_cases hbv : b = v
              · exact ⟨hb, Or.inl hbv⟩
              · rcases hchar.2.1 b hb hbv with hbR | hbL
                · exact (hchar.2.2 b a (Sym2.eq_swap ▸ he) ⟨hbR, haL⟩).elim
                · exact ⟨hb, Or.inr hbL⟩
  · intro v C₁ C₂ hv₁ h0₂ hleft hright G hcone
    have hprops := glueClusterAt_cone_props hY hv₁ h0₂ hleft hright
    have hsh_right : ∀ u ∈ (shiftCluster v C₂).verts, u = v ∨ zToR u - zToR v ∈ Y := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases hright w hw with rfl | hwY
      · left; simp
      · right; simpa [zToR_add] using hwY
    have hV₁_eq : G.verts.filter (fun u => u = v ∨ zToR v - zToR u ∈ Y) = C₁.verts := by
      ext u
      simp only [G, glueClusterAt, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu₁ | hu₂, hcond⟩
        · exact hu₁
        · rcases hsh_right u hu₂ with rfl | huR
          · exact hv₁
          · rcases hcond with rfl | huL
            · exact hv₁
            · have : -(zToR v - zToR u) = zToR u - zToR v := by abel
              exact (hY.neg_not_mem huL (this ▸ huR)).elim
      · intro hu₁
        exact ⟨Or.inl hu₁, hleft u hu₁⟩
    have hV₂_eq : G.verts.filter (fun u => u = v ∨ zToR u - zToR v ∈ Y) = (shiftCluster v C₂).verts := by
      ext u
      simp only [G, glueClusterAt, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu₁ | hu₂, hcond⟩
        · rcases hleft u hu₁ with hu_eq | huL
          · rw [hu_eq]; simpa [shiftCluster] using Finset.mem_image_of_mem (· + v) h0₂
          · rcases hcond with hu_eq | huR
            · rw [hu_eq]; simpa [shiftCluster] using Finset.mem_image_of_mem (· + v) h0₂
            · have : -(zToR v - zToR u) = zToR u - zToR v := by abel
              exact (hY.neg_not_mem huL (this ▸ huR)).elim
        · exact hu₂
      · intro hu₂
        exact ⟨Or.inr hu₂, hsh_right u hu₂⟩
    have hleft_eq : splitClusterLeft hY G v hcone = C₁ := by
      apply spatialCluster_ext
      · exact hV₁_eq
      · change G.edges.filter (fun e => ∀ u ∈ e, u ∈ G.verts.filter _) = C₁.edges
        rw [hV₁_eq]
        ext e
        simp only [G, glueClusterAt, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨he₁ | he₂, hall⟩
          · exact he₁
          · obtain ⟨a, b, rfl, ha₂, hb₂, _⟩ := (shiftCluster v C₂).edges_valid e he₂
            have hab_ne := (mem_edges_props (shiftCluster v C₂) he₂).2.2.2
            have ha₁ := hall a (Sym2.mem_mk_left a b)
            have hb₁ := hall b (Sym2.mem_mk_right a b)
            have ha_v : a = v := Finset.mem_singleton.mp (hprops.1 ▸ Finset.mem_inter.mpr ⟨ha₁, ha₂⟩)
            have hb_v : b = v := Finset.mem_singleton.mp (hprops.1 ▸ Finset.mem_inter.mpr ⟨hb₁, hb₂⟩)
            exact (hab_ne (ha_v.trans hb_v.symm)).elim
        · intro he₁
          obtain ⟨a, b, rfl, ha₁, hb₁, _⟩ := C₁.edges_valid e he₁
          refine ⟨Or.inl he₁, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
    have hright_sh_eq : splitClusterRightShifted hY G v hcone = shiftCluster v C₂ := by
      apply spatialCluster_ext
      · exact hV₂_eq
      · change G.edges.filter (fun e => ∀ u ∈ e, u ∈ G.verts.filter _) = (shiftCluster v C₂).edges
        rw [hV₂_eq]
        ext e
        simp only [G, glueClusterAt, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨he₁ | he₂, hall⟩
          · obtain ⟨a, b, rfl, ha₁, hb₁, _⟩ := C₁.edges_valid e he₁
            have hab_ne := (mem_edges_props C₁ he₁).2.2.2
            have ha₂ := hall a (Sym2.mem_mk_left a b)
            have hb₂ := hall b (Sym2.mem_mk_right a b)
            have ha_v : a = v := Finset.mem_singleton.mp (hprops.1 ▸ Finset.mem_inter.mpr ⟨ha₁, ha₂⟩)
            have hb_v : b = v := Finset.mem_singleton.mp (hprops.1 ▸ Finset.mem_inter.mpr ⟨hb₁, hb₂⟩)
            exact (hab_ne (ha_v.trans hb_v.symm)).elim
          · exact he₂
        · intro he₂
          obtain ⟨a, b, rfl, ha₂, hb₂, _⟩ := (shiftCluster v C₂).edges_valid e he₂
          refine ⟨Or.inr he₂, fun u hu => ?_⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl <;> assumption
    refine ⟨hleft_eq, ?_⟩
    unfold splitClusterRight
    rw [hright_sh_eq, shiftCluster_neg_cancel]

/-! ### Section 2.3: Fixed-Cone Irreducible Alphabets, Word Bijection, and `a_cluster` Factorization -/

structure BLIrr {d : ℕ} (Y : Set (RVec d)) where
  C : SpatialCluster d
  y : ZLat d
  zero_mem : (0 : ZLat d) ∈ C.verts
  y_mem : y ∈ C.verts
  y_cone : y = 0 ∨ zToR y ∈ Y
  verts_left : ∀ u ∈ C.verts, u = y ∨ zToR y - zToR u ∈ Y
  irred : decompCount Y C y = 1

structure AIrr {d : ℕ} (Y : Set (RVec d)) where
  C : SpatialCluster d
  y : ZLat d
  zero_mem : (0 : ZLat d) ∈ C.verts
  y_mem : y ∈ C.verts
  y_cone : zToR y ∈ Y
  verts_mid : ∀ u ∈ C.verts, (u = 0 ∨ zToR u ∈ Y) ∧ (u = y ∨ zToR y - zToR u ∈ Y)
  irred : decompCount Y C y = 2

structure BRIrr {d : ℕ} (Y : Set (RVec d)) where
  C : SpatialCluster d
  y : ZLat d
  zero_mem : (0 : ZLat d) ∈ C.verts
  y_mem : y ∈ C.verts
  y_cone : y = 0 ∨ zToR y ∈ Y
  verts_right : ∀ u ∈ C.verts, u = 0 ∨ zToR u ∈ Y
  irred : decompCount Y C y = 1

private lemma bLIrr_ext {d : ℕ} {Y : Set (RVec d)} {a b : BLIrr Y}
    (hC : a.C = b.C) (hy : a.y = b.y) : a = b := by
  cases a; cases b; cases hC; cases hy; rfl

private lemma aIrr_ext {d : ℕ} {Y : Set (RVec d)} {a b : AIrr Y}
    (hC : a.C = b.C) (hy : a.y = b.y) : a = b := by
  cases a; cases b; cases hC; cases hy; rfl

private lemma bRIrr_ext {d : ℕ} {Y : Set (RVec d)} {a b : BRIrr Y}
    (hC : a.C = b.C) (hy : a.y = b.y) : a = b := by
  cases a; cases b; cases hC; cases hy; rfl

@[expose] def singletonOriginCluster (d : ℕ) : SpatialCluster d where
  verts := {(0 : ZLat d)}
  edges := ∅
  verts_nonempty := Finset.singleton_nonempty _
  edges_valid := fun _ h => (Finset.notMem_empty _ h).elim
  connected := fun x hx y hy => by
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]

lemma decompCount_singletonOrigin {d : ℕ} (Y : Set (RVec d)) :
    decompCount Y (singletonOriginCluster d) (0 : ZLat d) = 1 := by
  classical
  unfold decompCount
  have hverts : (singletonOriginCluster d).verts = {(0 : ZLat d)} := rfl
  have hedges : (singletonOriginCluster d).edges = ∅ := rfl
  have hfilt : (singletonOriginCluster d).verts.filter
      (fun v => IsYDecompPoint Y (singletonOriginCluster d) 0 v) = {0} := by
    ext v
    rw [Finset.mem_filter, hverts, Finset.mem_singleton]
    refine ⟨fun h => h.1, ?_⟩
    rintro rfl
    refine ⟨rfl, ⟨by rw [hverts]; exact Finset.mem_singleton_self 0, fun p hp hp0 => ?_⟩,
      Or.inl rfl, Or.inl rfl⟩
    rcases hp with ⟨u, hu, rfl⟩ | ⟨_, _, hab, _⟩
    · rw [hverts] at hu
      exact (hp0 (congrArg zToR (Finset.mem_singleton.mp hu))).elim
    · rw [hedges] at hab
      exact (Finset.notMem_empty _ hab).elim
  rw [hfilt, Finset.card_singleton]

@[expose] def emptyBL {d : ℕ} (Y : Set (RVec d)) : BLIrr Y where
  C := singletonOriginCluster d
  y := 0
  zero_mem := Finset.mem_singleton_self 0
  y_mem := Finset.mem_singleton_self 0
  y_cone := Or.inl rfl
  verts_left := fun _ hu => Or.inl (Finset.mem_singleton.mp hu)
  irred := decompCount_singletonOrigin Y

@[expose] def emptyBR {d : ℕ} (Y : Set (RVec d)) : BRIrr Y where
  C := singletonOriginCluster d
  y := 0
  zero_mem := Finset.mem_singleton_self 0
  y_mem := Finset.mem_singleton_self 0
  y_cone := Or.inl rfl
  verts_right := fun _ hu => Or.inl (Finset.mem_singleton.mp hu)
  irred := decompCount_singletonOrigin Y

/-- Right-cone spatial cluster with `n + 1` `Y`-decomposition points. -/
structure RightCluster {d : ℕ} (Y : Set (RVec d)) (n : ℕ) where
  C : SpatialCluster d
  y : ZLat d
  zero_mem : (0 : ZLat d) ∈ C.verts
  y_mem : y ∈ C.verts
  y_cone : y = 0 ∨ zToR y ∈ Y
  verts_right : ∀ u ∈ C.verts, u = 0 ∨ zToR u ∈ Y
  count_eq : decompCount Y C y = n + 1

private lemma rightCluster_ext {d : ℕ} {Y : Set (RVec d)} {n : ℕ} {a b : RightCluster Y n}
    (hC : a.C = b.C) (hy : a.y = b.y) : a = b := by
  cases a; cases b; cases hC; cases hy; rfl

lemma zero_isYDecompPoint_of_verts_right {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (C : SpatialCluster d) (y : ZLat d)
    (h0 : (0 : ZLat d) ∈ C.verts) (hy : y = 0 ∨ zToR y ∈ Y)
    (hright : ∀ u ∈ C.verts, u = 0 ∨ zToR u ∈ Y) :
    IsYDecompPoint Y C y 0 := by
  refine ⟨?_, Or.inl rfl, hy.imp Eq.symm fun h => by simpa [zToR_zero] using h⟩
  rw [isYConePoint_iff_verts_and_edges hY]
  refine ⟨h0, fun u hu hu0 => Or.inl (by simpa [zToR_zero] using (hright u hu).resolve_left hu0), ?_⟩
  rintro a b hab ⟨_, hbY⟩
  have hb := (mem_edges_props C hab).2.1
  rcases hright b hb with rfl | hbR
  · rw [sub_self] at hbY; exact hY.zero_not_mem hbY
  · simp only [zToR_zero, zero_sub] at hbY
    exact hY.neg_not_mem hbR hbY

lemma endpoint_isYDecompPoint_of_verts_left {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (C : SpatialCluster d) (y : ZLat d)
    (hy_mem : y ∈ C.verts) (hy : y = 0 ∨ zToR y ∈ Y)
    (hleft : ∀ u ∈ C.verts, u = y ∨ zToR y - zToR u ∈ Y) :
    IsYDecompPoint Y C y y := by
  refine ⟨?_, hy, Or.inl rfl⟩
  rw [isYConePoint_iff_verts_and_edges hY]
  refine ⟨hy_mem, fun u hu huy => Or.inr ((hleft u hu).resolve_left huy), ?_⟩
  rintro a b hab ⟨haY, _⟩
  have ha := (mem_edges_props C hab).1
  rcases hleft a ha with rfl | haL
  · rw [sub_self] at haY; exact hY.zero_not_mem haY
  · have : -(zToR a - zToR y) = zToR y - zToR a := by abel
    exact hY.neg_not_mem haY (this ▸ haL)

private lemma min_decompPt_unique {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) {C : SpatialCluster d} {x : ZLat d}
    {S : Finset (ZLat d)} (hS_sub : ∀ v ∈ S, IsYDecompPoint Y C x v)
    {v₁ v₂ : ZLat d} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S)
    (hmin₁ : ∀ w ∈ S, dotR ξ₀ (zToR v₁) ≤ dotR ξ₀ (zToR w))
    (hmin₂ : ∀ w ∈ S, dotR ξ₀ (zToR v₂) ≤ dotR ξ₀ (zToR w)) :
    v₁ = v₂ := by
  by_contra hne
  have hcone₁ := ((isYConePoint_iff_verts_and_edges hY C v₁).mp (hS_sub v₁ hv₁).1)
  have hv₂_mem : v₂ ∈ C.verts := (hS_sub v₂ hv₂).1.1
  have hdot_eq : dotR ξ₀ (zToR v₁) = dotR ξ₀ (zToR v₂) :=
    le_antisymm (hmin₁ v₂ hv₂) (hmin₂ v₁ hv₁)
  rcases hcone₁.2.1 v₂ hv₂_mem (Ne.symm hne) with hR | hL
  · have := hY.dot_pos _ hR
    rw [dotR_sub_right, ← hdot_eq, sub_self] at this
    exact lt_irrefl 0 this
  · have := hY.dot_pos _ hL
    rw [dotR_sub_right, hdot_eq, sub_self] at this
    exact lt_irrefl 0 this

private lemma glue_decompSet_left {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (bL : BLIrr Y) {n : ℕ} (R : RightCluster Y n) :
    open Classical in
    let G := glueClusterAt bL.y bL.C R.C bL.y_mem R.zero_mem
    let x := R.y + bL.y
    G.verts.filter (fun v => IsYDecompPoint Y G x v) =
      (R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w)).image (· + bL.y) := by
  classical
  intro G x
  have hprops := glueClusterAt_cone_props hY bL.y_mem R.zero_mem bL.verts_left R.verts_right
  have hbL_only : bL.C.verts.filter (fun u => IsYDecompPoint Y bL.C bL.y u) = {bL.y} := by
    have hmem : bL.y ∈ bL.C.verts.filter (fun u => IsYDecompPoint Y bL.C bL.y u) :=
      Finset.mem_filter.mpr ⟨bL.y_mem,
        endpoint_isYDecompPoint_of_verts_left hY bL.C bL.y bL.y_mem bL.y_cone bL.verts_left⟩
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp bL.irred
    rw [hz] at hmem ⊢
    rw [Finset.mem_singleton.mp hmem]
  have hy_in_R : (0 : ZLat d) ∈ R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w) :=
    Finset.mem_filter.mpr ⟨R.zero_mem,
      zero_isYDecompPoint_of_verts_right hY R.C R.y R.zero_mem R.y_cone R.verts_right⟩
  ext u
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨huG, hdec⟩
    rcases Finset.mem_union.mp huG with hu₁ | hu₂
    · by_cases huy : u = bL.y
      · subst huy
        exact ⟨0, Finset.mem_filter.mp hy_in_R, zero_add _⟩
      · exfalso
        have hcone₁ : IsYConePoint Y bL.C u := (hprops.2.2.2.1 u hu₁ huy).mp hdec.1
        have huL : zToR bL.y - zToR u ∈ Y := (bL.verts_left u hu₁).resolve_left huy
        have hdec₁ : IsYDecompPoint Y bL.C bL.y u := ⟨hcone₁, hdec.2.1, Or.inr huL⟩
        have : u ∈ ({bL.y} : Finset (ZLat d)) := hbL_only ▸ Finset.mem_filter.mpr ⟨hu₁, hdec₁⟩
        exact huy (Finset.mem_singleton.mp this)
    · rcases Finset.mem_image.mp hu₂ with ⟨w, hw, rfl⟩
      refine ⟨w, ⟨hw, ?_⟩, rfl⟩
      by_cases hw0 : w = 0
      · subst hw0
        exact zero_isYDecompPoint_of_verts_right hY R.C R.y R.zero_mem R.y_cone R.verts_right
      · have hcone₂ : IsYConePoint Y R.C w := (hprops.2.2.2.2 w hw hw0).mp hdec.1
        have hwR : zToR w ∈ Y := (R.verts_right w hw).resolve_left hw0
        have hwx : w = R.y ∨ zToR R.y - zToR w ∈ Y := by
          rcases hdec.2.2 with heq | hdiff
          · exact Or.inl (add_right_cancel heq)
          · exact Or.inr (by simpa [x, zToR_add, add_sub_add_right_eq_sub] using hdiff)
        exact ⟨hcone₂, Or.inr hwR, hwx⟩
  · rintro ⟨w, ⟨hw, hdecR⟩, rfl⟩
    have hmemG : w + bL.y ∈ G.verts :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (· + bL.y) hw)
    refine ⟨hmemG, ?_⟩
    by_cases hw0 : w = 0
    · subst hw0
      rw [zero_add]
      have hx_diff : bL.y = x ∨ zToR x - zToR bL.y ∈ Y := by
        rcases R.y_cone with hRy | hRy
        · left; simp [x, hRy]
        · right; simpa [x, zToR_add] using hRy
      exact ⟨hprops.2.2.1, bL.y_cone, hx_diff⟩
    · have hconeG : IsYConePoint Y G (w + bL.y) := (hprops.2.2.2.2 w hw hw0).mpr hdecR.1
      have hwY : zToR w ∈ Y := (R.verts_right w hw).resolve_left hw0
      have h0_diff : w + bL.y = 0 ∨ zToR (w + bL.y) ∈ Y := by
        right
        rcases bL.y_cone with hb0 | hbY
        · simpa [hb0] using hwY
        · rw [zToR_add]; exact hY.add_mem _ hwY _ hbY
      have hx_diff : w + bL.y = x ∨ zToR x - zToR (w + bL.y) ∈ Y := by
        rcases hdecR.2.2 with rfl | hdiff
        · exact Or.inl rfl
        · right; simpa [x, zToR_add, add_sub_add_right_eq_sub] using hdiff
      exact ⟨hconeG, h0_diff, hx_diff⟩

private lemma glue_decompSet_mid {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (γ : AIrr Y) {n : ℕ} (R : RightCluster Y n) :
    open Classical in
    let G := glueClusterAt γ.y γ.C R.C γ.y_mem R.zero_mem
    let x := R.y + γ.y
    G.verts.filter (fun v => IsYDecompPoint Y G x v) =
      insert (0 : ZLat d)
        ((R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w)).image (· + γ.y)) := by
  classical
  intro G x
  have hleft_γ : ∀ u ∈ γ.C.verts, u = γ.y ∨ zToR γ.y - zToR u ∈ Y :=
    fun u hu => (γ.verts_mid u hu).2
  have hright_γ : ∀ u ∈ γ.C.verts, u = 0 ∨ zToR u ∈ Y :=
    fun u hu => (γ.verts_mid u hu).1
  have hprops := glueClusterAt_cone_props hY γ.y_mem R.zero_mem hleft_γ R.verts_right
  have hγ_pair : γ.C.verts.filter (fun u => IsYDecompPoint Y γ.C γ.y u) = {0, γ.y} := by
    have h0_in : (0 : ZLat d) ∈ γ.C.verts.filter (fun u => IsYDecompPoint Y γ.C γ.y u) :=
      Finset.mem_filter.mpr ⟨γ.zero_mem,
        zero_isYDecompPoint_of_verts_right hY γ.C γ.y γ.zero_mem (Or.inr γ.y_cone) hright_γ⟩
    have hy_in : γ.y ∈ γ.C.verts.filter (fun u => IsYDecompPoint Y γ.C γ.y u) :=
      Finset.mem_filter.mpr ⟨γ.y_mem,
        endpoint_isYDecompPoint_of_verts_left hY γ.C γ.y γ.y_mem (Or.inr γ.y_cone) hleft_γ⟩
    have h0_ne_y : (0 : ZLat d) ≠ γ.y := fun h => hY.zero_not_mem (by rw [← zToR_zero, h]; exact γ.y_cone)
    have hsub : ({0, γ.y} : Finset (ZLat d)) ⊆ γ.C.verts.filter (fun u => IsYDecompPoint Y γ.C γ.y u) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact h0_in
      · rw [Finset.mem_singleton.mp hu']; exact hy_in
    have hirr : (γ.C.verts.filter (fun u => IsYDecompPoint Y γ.C γ.y u)).card = 2 := γ.irred
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hirr, Finset.card_pair h0_ne_y])).symm
  have h0_in_R : (0 : ZLat d) ∈ R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w) :=
    Finset.mem_filter.mpr ⟨R.zero_mem,
      zero_isYDecompPoint_of_verts_right hY R.C R.y R.zero_mem R.y_cone R.verts_right⟩
  have hG_right : ∀ u ∈ G.verts, u = 0 ∨ zToR u ∈ Y := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu₁ | hu₂
    · exact hright_γ u hu₁
    · rcases Finset.mem_image.mp hu₂ with ⟨w, hw, rfl⟩
      rcases R.verts_right w hw with rfl | hwY
      · right; simpa using γ.y_cone
      · right; rw [zToR_add]; exact hY.add_mem _ hwY _ γ.y_cone
  have hx_cone : zToR x ∈ Y := by
    rcases R.y_cone with hRy | hRy
    · simpa [x, hRy] using γ.y_cone
    · dsimp [x]; rw [zToR_add]; exact hY.add_mem _ hRy _ γ.y_cone
  ext u
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨huG, hdec⟩
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · right
      rcases Finset.mem_union.mp huG with hu₁ | hu₂
      · by_cases huy : u = γ.y
        · subst huy
          exact ⟨0, Finset.mem_filter.mp h0_in_R, zero_add _⟩
        · exfalso
          have hcone₁ : IsYConePoint Y γ.C u := (hprops.2.2.2.1 u hu₁ huy).mp hdec.1
          have huL : zToR γ.y - zToR u ∈ Y := (hleft_γ u hu₁).resolve_left huy
          have hdec₁ : IsYDecompPoint Y γ.C γ.y u := ⟨hcone₁, hdec.2.1, Or.inr huL⟩
          have : u ∈ ({0, γ.y} : Finset (ZLat d)) := hγ_pair ▸ Finset.mem_filter.mpr ⟨hu₁, hdec₁⟩
          rcases Finset.mem_insert.mp this with rfl | h'
          · exact hu0 rfl
          · exact huy (Finset.mem_singleton.mp h')
      · rcases Finset.mem_image.mp hu₂ with ⟨w, hw, rfl⟩
        refine ⟨w, ⟨hw, ?_⟩, rfl⟩
        by_cases hw0 : w = 0
        · subst hw0; exact (Finset.mem_filter.mp h0_in_R).2
        · have hcone₂ : IsYConePoint Y R.C w := (hprops.2.2.2.2 w hw hw0).mp hdec.1
          have hwR : zToR w ∈ Y := (R.verts_right w hw).resolve_left hw0
          have hwx : w = R.y ∨ zToR R.y - zToR w ∈ Y := by
            rcases hdec.2.2 with heq | hdiff
            · exact Or.inl (add_right_cancel heq)
            · exact Or.inr (by simpa [x, zToR_add, add_sub_add_right_eq_sub] using hdiff)
          exact ⟨hcone₂, Or.inr hwR, hwx⟩
  · rintro (rfl | ⟨w, ⟨hw, hdecR⟩, rfl⟩)
    · exact ⟨Finset.mem_union_left _ γ.zero_mem,
        zero_isYDecompPoint_of_verts_right hY G x (Finset.mem_union_left _ γ.zero_mem)
          (Or.inr hx_cone) hG_right⟩
    · have hmemG : w + γ.y ∈ G.verts :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem (· + γ.y) hw)
      refine ⟨hmemG, ?_⟩
      by_cases hw0 : w = 0
      · subst hw0
        rw [zero_add]
        have hx_diff : γ.y = x ∨ zToR x - zToR γ.y ∈ Y := by
          rcases R.y_cone with hRy | hRy
          · left; simp [x, hRy]
          · right; simpa [x, zToR_add] using hRy
        exact ⟨hprops.2.2.1, Or.inr γ.y_cone, hx_diff⟩
      · have hconeG : IsYConePoint Y G (w + γ.y) := (hprops.2.2.2.2 w hw hw0).mpr hdecR.1
        have hwY : zToR w ∈ Y := (R.verts_right w hw).resolve_left hw0
        have h0_diff : w + γ.y = 0 ∨ zToR (w + γ.y) ∈ Y :=
          Or.inr (by rw [zToR_add]; exact hY.add_mem _ hwY _ γ.y_cone)
        have hx_diff : w + γ.y = x ∨ zToR x - zToR (w + γ.y) ∈ Y := by
          rcases hdecR.2.2 with rfl | hdiff
          · exact Or.inl rfl
          · right; simpa [x, zToR_add, add_sub_add_right_eq_sub] using hdiff
        exact ⟨hconeG, h0_diff, hx_diff⟩

private lemma glueClusterAt_eq_of_split {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (C : SpatialCluster d) {v : ZLat d} {hcone : IsYConePoint Y C v}
    {hv₁ : v ∈ (splitClusterLeft hY C v hcone).verts}
    {h0₂ : (0 : ZLat d) ∈ (splitClusterRight hY C v hcone).verts} :
    glueClusterAt v (splitClusterLeft hY C v hcone) (splitClusterRight hY C v hcone) hv₁ h0₂ = C := by
  have hrt := (split_glue_roundtrip hY).1 C v hcone
  exact (spatialCluster_ext rfl rfl).trans hrt.choose_spec.choose_spec.2.2

private lemma splitClusterLeft_congr_pt {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (C : SpatialCluster d) {v₁ v₂ : ZLat d} (hv : v₁ = v₂)
    (hc₁ : IsYConePoint Y C v₁) (hc₂ : IsYConePoint Y C v₂) :
    splitClusterLeft hY C v₁ hc₁ = splitClusterLeft hY C v₂ hc₂ := by
  subst hv; rfl

private lemma splitClusterRight_congr_pt {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (C : SpatialCluster d) {v₁ v₂ : ZLat d} (hv : v₁ = v₂)
    (hc₁ : IsYConePoint Y C v₁) (hc₂ : IsYConePoint Y C v₂) :
    splitClusterRight hY C v₁ hc₁ = splitClusterRight hY C v₂ hc₂ := by
  subst hv; rfl

private def bRIrrEquivRightZero {d : ℕ} (Y : Set (RVec d)) :
    BRIrr Y ≃ RightCluster Y 0 where
  toFun b := ⟨b.C, b.y, b.zero_mem, b.y_mem, b.y_cone, b.verts_right, b.irred⟩
  invFun R := ⟨R.C, R.y, R.zero_mem, R.y_mem, R.y_cone, R.verts_right, R.count_eq⟩
  left_inv _b := bRIrr_ext rfl rfl
  right_inv _R := rightCluster_ext rfl rfl

private noncomputable def rightClusterStepEquiv {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (n : ℕ) :
    AIrr Y × RightCluster Y n ≃ RightCluster Y (n + 1) where
  toFun p :=
    let γ := p.1
    let R := p.2
    let G := glueClusterAt γ.y γ.C R.C γ.y_mem R.zero_mem
    let x := R.y + γ.y
    { C := G
      y := x
      zero_mem := Finset.mem_union_left _ γ.zero_mem
      y_mem := Finset.mem_union_right _ (Finset.mem_image_of_mem (· + γ.y) R.y_mem)
      y_cone := Or.inr (by
        rcases R.y_cone with hRy | hRy
        · simpa [x, hRy] using γ.y_cone
        · dsimp [x]; rw [zToR_add]; exact hY.add_mem _ hRy _ γ.y_cone)
      verts_right := fun u hu => by
        rcases Finset.mem_union.mp hu with hu₁ | hu₂
        · exact (γ.verts_mid u hu₁).1
        · rcases Finset.mem_image.mp hu₂ with ⟨w, hw, rfl⟩
          rcases R.verts_right w hw with rfl | hwY
          · exact Or.inr (by simpa using γ.y_cone)
          · exact Or.inr (by rw [zToR_add]; exact hY.add_mem _ hwY _ γ.y_cone)
      count_eq := by
        classical
        unfold decompCount
        rw [glue_decompSet_mid hY γ R]
        have hnot0 : (0 : ZLat d) ∉
            (R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w)).image (· + γ.y) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨w, hw, hw_eq⟩
          rcases R.verts_right w (Finset.mem_filter.mp hw).1 with rfl | hwY
          · simp only [zero_add] at hw_eq
            exact hY.zero_not_mem (by rw [← zToR_zero, ← hw_eq]; exact γ.y_cone)
          · have : zToR (w + γ.y) ∈ Y := by rw [zToR_add]; exact hY.add_mem _ hwY _ γ.y_cone
            rw [hw_eq, zToR_zero] at this
            exact hY.zero_not_mem this
        rw [Finset.card_insert_of_notMem hnot0,
          Finset.card_image_of_injective _ (add_left_injective γ.y)]
        have hcard : (R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w)).card = n + 1 :=
          R.count_eq
        omega }
  invFun R' := by
    classical
    let D' := R'.C.verts.filter (fun v => IsYDecompPoint Y R'.C R'.y v)
    let S := D'.erase 0
    have h0_in_D' : (0 : ZLat d) ∈ D' :=
      Finset.mem_filter.mpr ⟨R'.zero_mem,
        zero_isYDecompPoint_of_verts_right hY R'.C R'.y R'.zero_mem R'.y_cone R'.verts_right⟩
    have hD'_card : D'.card = n + 2 := R'.count_eq
    have hS_card : S.card = n + 1 := by
      dsimp [S]; rw [Finset.card_erase_of_mem h0_in_D', hD'_card]; rfl
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let hmin_ex := S.exists_min_image (fun v => dotR ξ₀ (zToR v)) hS_ne
    let y₁ := Classical.choose hmin_ex
    have hy₁_S : y₁ ∈ S := (Classical.choose_spec hmin_ex).1
    have hy₁_min : ∀ w ∈ S, dotR ξ₀ (zToR y₁) ≤ dotR ξ₀ (zToR w) :=
      (Classical.choose_spec hmin_ex).2
    have hy₁_ne0 : y₁ ≠ 0 := Finset.ne_of_mem_erase hy₁_S
    have hy₁_D' : y₁ ∈ D' := Finset.mem_of_mem_erase hy₁_S
    have hy₁_dec : IsYDecompPoint Y R'.C R'.y y₁ := (Finset.mem_filter.mp hy₁_D').2
    have hy₁_cone : zToR y₁ ∈ Y := (R'.verts_right y₁ hy₁_dec.1.1).resolve_left hy₁_ne0
    let C₁ := splitClusterLeft hY R'.C y₁ hy₁_dec.1
    let C₂ := splitClusterRight hY R'.C y₁ hy₁_dec.1
    have hrt := (split_glue_roundtrip hY).1 R'.C y₁ hy₁_dec.1
    let hv₁ := hrt.choose
    let h0₂ := hrt.choose_spec.choose
    have hleft₁ := hrt.choose_spec.choose_spec.1
    have hright₂ := hrt.choose_spec.choose_spec.2.1
    have hglue_eq := hrt.choose_spec.choose_spec.2.2
    have hprops := glueClusterAt_cone_props hY hv₁ h0₂ hleft₁ hright₂
    have h0_in_C₁ : (0 : ZLat d) ∈ C₁.verts :=
      Finset.mem_filter.mpr ⟨R'.zero_mem, Or.inr (by simpa [zToR_zero] using hy₁_cone)⟩
    have hy_in_C₂ : R'.y - y₁ ∈ C₂.verts := by
      have hy_sh : R'.y ∈ (splitClusterRightShifted hY R'.C y₁ hy₁_dec.1).verts :=
        Finset.mem_filter.mpr ⟨R'.y_mem, hy₁_dec.2.2.imp Eq.symm id⟩
      rw [sub_eq_add_neg]
      exact Finset.mem_image_of_mem (· + (-y₁)) hy_sh
    have hy₂_cone : R'.y - y₁ = 0 ∨ zToR (R'.y - y₁) ∈ Y := by
      rcases hy₁_dec.2.2 with heq | hdiff
      · left; rw [heq, sub_self]
      · right; simpa [zToR_sub] using hdiff
    have hmid₁ : ∀ u ∈ C₁.verts, (u = 0 ∨ zToR u ∈ Y) ∧ (u = y₁ ∨ zToR y₁ - zToR u ∈ Y) :=
      fun u hu => ⟨R'.verts_right u (Finset.mem_filter.mp hu).1, hleft₁ u hu⟩
    have hC₁_irred : decompCount Y C₁ y₁ = 2 := by
      unfold decompCount
      have hset : C₁.verts.filter (fun u => IsYDecompPoint Y C₁ y₁ u) = {0, y₁} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hu₁, hdec₁⟩
          by_cases hu0 : u = 0
          · exact Or.inl hu0
          · by_cases huy : u = y₁
            · exact Or.inr huy
            · exfalso
              have hconeG : IsYConePoint Y (glueClusterAt y₁ C₁ C₂ hv₁ h0₂) u :=
                (hprops.2.2.2.1 u hu₁ huy).mpr hdec₁.1
              rw [hglue_eq] at hconeG
              have huL : zToR y₁ - zToR u ∈ Y := (hleft₁ u hu₁).resolve_left huy
              have hux : u = R'.y ∨ zToR R'.y - zToR u ∈ Y := by
                rcases hy₁_dec.2.2 with heq | hyR
                · rw [← heq]; exact Or.inr huL
                · right
                  have : zToR R'.y - zToR u = (zToR R'.y - zToR y₁) + (zToR y₁ - zToR u) := by abel
                  rw [this]; exact hY.add_mem _ hyR _ huL
              have hu_in_S : u ∈ S := Finset.mem_erase.mpr
                ⟨hu0, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu₁).1, hconeG, hdec₁.2.1, hux⟩⟩
              have hle := hy₁_min u hu_in_S
              have hgt := hY.dot_pos _ huL
              rw [dotR_sub_right] at hgt
              linarith
        · rintro (rfl | rfl)
          · exact ⟨h0_in_C₁, zero_isYDecompPoint_of_verts_right hY C₁ y₁ h0_in_C₁
              (Or.inr hy₁_cone) (fun z hz => (hmid₁ z hz).1)⟩
          · exact ⟨hv₁, endpoint_isYDecompPoint_of_verts_left hY C₁ y₁ hv₁
              (Or.inr hy₁_cone) hleft₁⟩
      rw [hset, Finset.card_pair hy₁_ne0.symm]
    let γ_out : AIrr Y := ⟨C₁, y₁, h0_in_C₁, hv₁, hy₁_cone, hmid₁, hC₁_irred⟩
    -- Count decomposition points of (C₂, R'.y - y₁)
    have hD₂_eq : (C₂.verts.filter (fun w => IsYDecompPoint Y C₂ (R'.y - y₁) w)).image (· + y₁) = S := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, S, D', Finset.mem_erase]
      constructor
      · rintro ⟨w, ⟨hw, hdec₂⟩, rfl⟩
        have hwy_ne0 : w + y₁ ≠ 0 := by
          intro h0
          rcases hright₂ w hw with rfl | hwY
          · simp only [zero_add] at h0; exact hy₁_ne0 h0
          · have : zToR (w + y₁) ∈ Y := by rw [zToR_add]; exact hY.add_mem _ hwY _ hy₁_cone
            rw [h0, zToR_zero] at this; exact hY.zero_not_mem this
        refine ⟨hwy_ne0, ?_, ?_⟩
        · rw [← hglue_eq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem (· + y₁) hw)
        · by_cases hw0 : w = 0
          · subst hw0; rw [zero_add]; exact hy₁_dec
          · have hconeG : IsYConePoint Y R'.C (w + y₁) := by
              rw [← hglue_eq]; exact (hprops.2.2.2.2 w hw hw0).mpr hdec₂.1
            have hwY : zToR w ∈ Y := (hright₂ w hw).resolve_left hw0
            have h0_diff : w + y₁ = 0 ∨ zToR (w + y₁) ∈ Y :=
              Or.inr (by rw [zToR_add]; exact hY.add_mem _ hwY _ hy₁_cone)
            have hx_diff : w + y₁ = R'.y ∨ zToR R'.y - zToR (w + y₁) ∈ Y := by
              rcases hdec₂.2.2 with heq | hdiff
              · left; rw [heq, sub_add_cancel]
              · right
                have : zToR R'.y - zToR (w + y₁) = zToR (R'.y - y₁) - zToR w := by
                  rw [zToR_sub, zToR_add]; abel
                rw [this]; exact hdiff
            exact ⟨hconeG, h0_diff, hx_diff⟩
      · rintro ⟨hu0, hu_mem, hdec'⟩
        have huR : u = y₁ ∨ zToR u - zToR y₁ ∈ Y := by
          by_cases huy : u = y₁
          · exact Or.inl huy
          · right
            have hchar := (isYConePoint_iff_verts_and_edges hY R'.C y₁).mp hy₁_dec.1
            rcases hchar.2.1 u hu_mem huy with hR | hL
            · exact hR
            · exfalso
              have hle := hy₁_min u (Finset.mem_erase.mpr ⟨hu0, Finset.mem_filter.mpr ⟨hu_mem, hdec'⟩⟩)
              have hgt := hY.dot_pos _ hL
              rw [dotR_sub_right] at hgt; linarith
        have hw_mem : u - y₁ ∈ C₂.verts := by
          have hsh : u ∈ (splitClusterRightShifted hY R'.C y₁ hy₁_dec.1).verts :=
            Finset.mem_filter.mpr ⟨hu_mem, huR⟩
          rw [sub_eq_add_neg]
          exact Finset.mem_image_of_mem (· + (-y₁)) hsh
        refine ⟨u - y₁, ⟨hw_mem, ?_⟩, sub_add_cancel u y₁⟩
        by_cases huy : u = y₁
        · rw [huy, sub_self]
          exact zero_isYDecompPoint_of_verts_right hY C₂ (R'.y - y₁) h0₂ hy₂_cone hright₂
        · have hw0 : u - y₁ ≠ 0 := sub_ne_zero.mpr huy
          have hconeG : IsYConePoint Y (glueClusterAt y₁ C₁ C₂ hv₁ h0₂) ((u - y₁) + y₁) := by
            rw [sub_add_cancel, hglue_eq]; exact hdec'.1
          have hcone₂ : IsYConePoint Y C₂ (u - y₁) := (hprops.2.2.2.2 (u - y₁) hw_mem hw0).mp hconeG
          have hwY : zToR (u - y₁) ∈ Y := (hright₂ (u - y₁) hw_mem).resolve_left hw0
          have hwx : u - y₁ = R'.y - y₁ ∨ zToR (R'.y - y₁) - zToR (u - y₁) ∈ Y := by
            rcases hdec'.2.2 with rfl | hdiff
            · exact Or.inl rfl
            · right; simpa [zToR_sub] using hdiff
          exact ⟨hcone₂, Or.inr hwY, hwx⟩
    have hC₂_count : decompCount Y C₂ (R'.y - y₁) = n + 1 := by
      unfold decompCount
      have hcard := congrArg Finset.card hD₂_eq
      rwa [Finset.card_image_of_injective _ (add_left_injective y₁), hS_card] at hcard
    exact (γ_out, ⟨C₂, R'.y - y₁, h0₂, hy_in_C₂, hy₂_cone, hright₂, hC₂_count⟩)
  left_inv := by
    rintro ⟨γ, R⟩
    classical
    dsimp only
    let G := glueClusterAt γ.y γ.C R.C γ.y_mem R.zero_mem
    let x := R.y + γ.y
    let D' := G.verts.filter (fun v => IsYDecompPoint Y G x v)
    let S := D'.erase 0
    have hD'_eq : D' = insert (0 : ZLat d)
        ((R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w)).image (· + γ.y)) :=
      glue_decompSet_mid hY γ R
    have hnot0 : (0 : ZLat d) ∉
        ((R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w)).image (· + γ.y)) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨w, hw, hw_eq⟩
      rcases R.verts_right w (Finset.mem_filter.mp hw).1 with rfl | hwY
      · simp only [zero_add] at hw_eq
        exact hY.zero_not_mem (by rw [← zToR_zero, ← hw_eq]; exact γ.y_cone)
      · have : zToR (w + γ.y) ∈ Y := by rw [zToR_add]; exact hY.add_mem _ hwY _ γ.y_cone
        rw [hw_eq, zToR_zero] at this; exact hY.zero_not_mem this
    have hS_eq : S = (R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w)).image (· + γ.y) := by
      dsimp [S]; rw [hD'_eq, Finset.erase_insert hnot0]
    have h0_in_R : (0 : ZLat d) ∈ R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w) :=
      Finset.mem_filter.mpr ⟨R.zero_mem,
        zero_isYDecompPoint_of_verts_right hY R.C R.y R.zero_mem R.y_cone R.verts_right⟩
    have hy_in_S : γ.y ∈ S := by
      rw [hS_eq]
      simpa using Finset.mem_image_of_mem (· + γ.y) h0_in_R
    have hy_min : ∀ w ∈ S, dotR ξ₀ (zToR γ.y) ≤ dotR ξ₀ (zToR w) := by
      intro w hw
      rw [hS_eq] at hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rcases R.verts_right z (Finset.mem_filter.mp hz).1 with rfl | hzY
      · simp
      · have := hY.dot_pos _ hzY
        rw [zToR_add, dotR_add_right]
        linarith
    have hS_ne : S.Nonempty := ⟨γ.y, hy_in_S⟩
    let hmin_ex := S.exists_min_image (fun v => dotR ξ₀ (zToR v)) hS_ne
    have hy_choose : Classical.choose hmin_ex = γ.y :=
      min_decompPt_unique hY (fun v hv => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2)
        (Classical.choose_spec hmin_ex).1 hy_in_S
        (Classical.choose_spec hmin_ex).2 hy_min
    have hc_choose : IsYConePoint Y G (Classical.choose hmin_ex) :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Classical.choose_spec hmin_ex).1)).2.1
    have hrt2 := (split_glue_roundtrip hY).2 γ.y γ.C R.C γ.y_mem R.zero_mem
      (fun u hu => (γ.verts_mid u hu).2) R.verts_right
    apply Prod.ext
    · apply aIrr_ext _ hy_choose
      exact (splitClusterLeft_congr_pt hY G hy_choose hc_choose _).trans hrt2.1
    · apply rightCluster_ext _ (by
        change x - Classical.choose hmin_ex = R.y
        rw [hy_choose]
        exact add_sub_cancel_right R.y γ.y)
      exact (splitClusterRight_congr_pt hY G hy_choose hc_choose _).trans hrt2.2
  right_inv := fun R' => by
    apply rightCluster_ext _ (sub_add_cancel R'.y _)
    dsimp only
    apply glueClusterAt_eq_of_split

noncomputable def topClusterEquiv {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (n : ℕ) :
    BLIrr Y × RightCluster Y n ≃
      {p : SpatialCluster d × ZLat d //
        (0 : ZLat d) ∈ p.1.verts ∧ p.2 ∈ p.1.verts ∧ decompCount Y p.1 p.2 = n + 1} where
  toFun p :=
    let bL := p.1
    let R := p.2
    let G := glueClusterAt bL.y bL.C R.C bL.y_mem R.zero_mem
    let x := R.y + bL.y
    ⟨(G, x), Finset.mem_union_left _ bL.zero_mem,
      Finset.mem_union_right _ (Finset.mem_image_of_mem (· + bL.y) R.y_mem), by
        classical
        unfold decompCount
        rw [glue_decompSet_left hY bL R,
          Finset.card_image_of_injective _ (add_left_injective bL.y)]
        exact R.count_eq⟩
  invFun q := by
    classical
    rcases q with ⟨⟨C, x⟩, h0C, hxC, hcnt⟩
    dsimp only at h0C hxC hcnt
    let D := C.verts.filter (fun v => IsYDecompPoint Y C x v)
    have hD_card : D.card = n + 1 := hcnt
    have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
    let hmin_ex := D.exists_min_image (fun v => dotR ξ₀ (zToR v)) hD_ne
    let v₀ := Classical.choose hmin_ex
    have hv₀_D : v₀ ∈ D := (Classical.choose_spec hmin_ex).1
    have hv₀_min : ∀ w ∈ D, dotR ξ₀ (zToR v₀) ≤ dotR ξ₀ (zToR w) :=
      (Classical.choose_spec hmin_ex).2
    have hv₀_dec : IsYDecompPoint Y C x v₀ := (Finset.mem_filter.mp hv₀_D).2
    let C₁ := splitClusterLeft hY C v₀ hv₀_dec.1
    let C₂ := splitClusterRight hY C v₀ hv₀_dec.1
    have hrt := (split_glue_roundtrip hY).1 C v₀ hv₀_dec.1
    let hv₁ := hrt.choose
    let h0₂ := hrt.choose_spec.choose
    have hleft₁ := hrt.choose_spec.choose_spec.1
    have hright₂ := hrt.choose_spec.choose_spec.2.1
    have hglue_eq := hrt.choose_spec.choose_spec.2.2
    have hprops := glueClusterAt_cone_props hY hv₁ h0₂ hleft₁ hright₂
    have h0_in_C₁ : (0 : ZLat d) ∈ C₁.verts :=
      Finset.mem_filter.mpr ⟨h0C, hv₀_dec.2.1.imp Eq.symm fun h => by simpa [zToR_zero] using h⟩
    have hx_in_C₂ : x - v₀ ∈ C₂.verts := by
      have hx_sh : x ∈ (splitClusterRightShifted hY C v₀ hv₀_dec.1).verts :=
        Finset.mem_filter.mpr ⟨hxC, hv₀_dec.2.2.imp Eq.symm id⟩
      rw [sub_eq_add_neg]
      exact Finset.mem_image_of_mem (· + (-v₀)) hx_sh
    have hx₂_cone : x - v₀ = 0 ∨ zToR (x - v₀) ∈ Y := by
      rcases hv₀_dec.2.2 with heq | hdiff
      · left; rw [heq, sub_self]
      · right; simpa [zToR_sub] using hdiff
    have hC₁_irred : decompCount Y C₁ v₀ = 1 := by
      unfold decompCount
      have hset : C₁.verts.filter (fun u => IsYDecompPoint Y C₁ v₀ u) = {v₀} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hu₁, hdec₁⟩
          by_cases huv : u = v₀
          · exact huv
          · exfalso
            have hconeG : IsYConePoint Y (glueClusterAt v₀ C₁ C₂ hv₁ h0₂) u :=
              (hprops.2.2.2.1 u hu₁ huv).mpr hdec₁.1
            rw [hglue_eq] at hconeG
            have huL : zToR v₀ - zToR u ∈ Y := (hleft₁ u hu₁).resolve_left huv
            have hux : u = x ∨ zToR x - zToR u ∈ Y := by
              rcases hv₀_dec.2.2 with heq | hxR
              · rw [← heq]; exact Or.inr huL
              · right
                have : zToR x - zToR u = (zToR x - zToR v₀) + (zToR v₀ - zToR u) := by abel
                rw [this]; exact hY.add_mem _ hxR _ huL
            have hu_D : u ∈ D := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu₁).1, hconeG, hdec₁.2.1, hux⟩
            have hle := hv₀_min u hu_D
            have hgt := hY.dot_pos _ huL
            rw [dotR_sub_right] at hgt; linarith
        · rintro rfl
          exact ⟨hv₁, endpoint_isYDecompPoint_of_verts_left hY C₁ v₀ hv₁ hv₀_dec.2.1 hleft₁⟩
      rw [hset, Finset.card_singleton]
    let bL_out : BLIrr Y := ⟨C₁, v₀, h0_in_C₁, hv₁, hv₀_dec.2.1, hleft₁, hC₁_irred⟩
    have hD₂_eq : (C₂.verts.filter (fun w => IsYDecompPoint Y C₂ (x - v₀) w)).image (· + v₀) = D := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, D]
      constructor
      · rintro ⟨w, ⟨hw, hdec₂⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [← hglue_eq]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem (· + v₀) hw)
        · by_cases hw0 : w = 0
          · subst hw0; rw [zero_add]; exact hv₀_dec
          · have hconeG : IsYConePoint Y C (w + v₀) := by
              rw [← hglue_eq]; exact (hprops.2.2.2.2 w hw hw0).mpr hdec₂.1
            have hwY : zToR w ∈ Y := (hright₂ w hw).resolve_left hw0
            have h0_diff : w + v₀ = 0 ∨ zToR (w + v₀) ∈ Y := by
              right
              rcases hv₀_dec.2.1 with hv0 | hvY
              · simpa [hv0] using hwY
              · rw [zToR_add]; exact hY.add_mem _ hwY _ hvY
            have hx_diff : w + v₀ = x ∨ zToR x - zToR (w + v₀) ∈ Y := by
              rcases hdec₂.2.2 with heq | hdiff
              · left; rw [heq, sub_add_cancel]
              · right
                have : zToR x - zToR (w + v₀) = zToR (x - v₀) - zToR w := by
                  rw [zToR_sub, zToR_add]; abel
                rw [this]; exact hdiff
            exact ⟨hconeG, h0_diff, hx_diff⟩
      · rintro ⟨hu_mem, hdec'⟩
        have huR : u = v₀ ∨ zToR u - zToR v₀ ∈ Y := by
          by_cases huv : u = v₀
          · exact Or.inl huv
          · right
            have hchar := (isYConePoint_iff_verts_and_edges hY C v₀).mp hv₀_dec.1
            rcases hchar.2.1 u hu_mem huv with hR | hL
            · exact hR
            · exfalso
              have hle := hv₀_min u (Finset.mem_filter.mpr ⟨hu_mem, hdec'⟩)
              have hgt := hY.dot_pos _ hL
              rw [dotR_sub_right] at hgt; linarith
        have hw_mem : u - v₀ ∈ C₂.verts := by
          have hsh : u ∈ (splitClusterRightShifted hY C v₀ hv₀_dec.1).verts :=
            Finset.mem_filter.mpr ⟨hu_mem, huR⟩
          rw [sub_eq_add_neg]
          exact Finset.mem_image_of_mem (· + (-v₀)) hsh
        refine ⟨u - v₀, ⟨hw_mem, ?_⟩, sub_add_cancel u v₀⟩
        by_cases huv : u = v₀
        · rw [huv, sub_self]
          exact zero_isYDecompPoint_of_verts_right hY C₂ (x - v₀) h0₂ hx₂_cone hright₂
        · have hw0 : u - v₀ ≠ 0 := sub_ne_zero.mpr huv
          have hconeG : IsYConePoint Y (glueClusterAt v₀ C₁ C₂ hv₁ h0₂) ((u - v₀) + v₀) := by
            rw [sub_add_cancel, hglue_eq]; exact hdec'.1
          have hcone₂ : IsYConePoint Y C₂ (u - v₀) := (hprops.2.2.2.2 (u - v₀) hw_mem hw0).mp hconeG
          have hwY : zToR (u - v₀) ∈ Y := (hright₂ (u - v₀) hw_mem).resolve_left hw0
          have hwx : u - v₀ = x - v₀ ∨ zToR (x - v₀) - zToR (u - v₀) ∈ Y := by
            rcases hdec'.2.2 with rfl | hdiff
            · exact Or.inl rfl
            · right; simpa [zToR_sub] using hdiff
          exact ⟨hcone₂, Or.inr hwY, hwx⟩
    have hC₂_count : decompCount Y C₂ (x - v₀) = n + 1 := by
      unfold decompCount
      have hcard := congrArg Finset.card hD₂_eq
      rwa [Finset.card_image_of_injective _ (add_left_injective v₀), hD_card] at hcard
    exact (bL_out, ⟨C₂, x - v₀, h0₂, hx_in_C₂, hx₂_cone, hright₂, hC₂_count⟩)
  left_inv := by
    rintro ⟨bL, R⟩
    classical
    dsimp only
    let G := glueClusterAt bL.y bL.C R.C bL.y_mem R.zero_mem
    let x := R.y + bL.y
    let D := G.verts.filter (fun v => IsYDecompPoint Y G x v)
    have hD_eq : D = (R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w)).image (· + bL.y) :=
      glue_decompSet_left hY bL R
    have h0_in_R : (0 : ZLat d) ∈ R.C.verts.filter (fun w => IsYDecompPoint Y R.C R.y w) :=
      Finset.mem_filter.mpr ⟨R.zero_mem,
        zero_isYDecompPoint_of_verts_right hY R.C R.y R.zero_mem R.y_cone R.verts_right⟩
    have hy_in_D : bL.y ∈ D := by
      rw [hD_eq]; simpa using Finset.mem_image_of_mem (· + bL.y) h0_in_R
    have hy_min : ∀ w ∈ D, dotR ξ₀ (zToR bL.y) ≤ dotR ξ₀ (zToR w) := by
      intro w hw
      rw [hD_eq] at hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rcases R.verts_right z (Finset.mem_filter.mp hz).1 with rfl | hzY
      · simp
      · have := hY.dot_pos _ hzY
        rw [zToR_add, dotR_add_right]; linarith
    have hD_ne : D.Nonempty := ⟨bL.y, hy_in_D⟩
    let hmin_ex := D.exists_min_image (fun v => dotR ξ₀ (zToR v)) hD_ne
    have hy_choose : Classical.choose hmin_ex = bL.y :=
      min_decompPt_unique hY (fun v hv => (Finset.mem_filter.mp hv).2)
        (Classical.choose_spec hmin_ex).1 hy_in_D
        (Classical.choose_spec hmin_ex).2 hy_min
    have hc_choose : IsYConePoint Y G (Classical.choose hmin_ex) :=
      (Finset.mem_filter.mp (Classical.choose_spec hmin_ex).1).2.1
    have hrt2 := (split_glue_roundtrip hY).2 bL.y bL.C R.C bL.y_mem R.zero_mem
      bL.verts_left R.verts_right
    apply Prod.ext
    · apply bLIrr_ext _ hy_choose
      exact (splitClusterLeft_congr_pt hY G hy_choose hc_choose _).trans hrt2.1
    · apply rightCluster_ext _ (by
        change x - Classical.choose hmin_ex = R.y
        rw [hy_choose]; exact add_sub_cancel_right R.y bL.y)
      exact (splitClusterRight_congr_pt hY G hy_choose hc_choose _).trans hrt2.2
  right_inv := fun ⟨⟨C, x⟩, _, _, _⟩ => by
    apply Subtype.ext
    apply Prod.ext _ (sub_add_cancel x _)
    dsimp only
    apply glueClusterAt_eq_of_split

/-! ### Exact `a_cluster` Factorization Across a Cut-Vertex -/

lemma a_cluster_singletonOrigin {d : ℕ} (β : ℝ) :
    a_cluster d β (singletonOriginCluster d) (0 : ZLat d) = 1 := by
  classical
  unfold a_cluster
  have hmem : (0 : ZLat d) ∈ (singletonOriginCluster d).verts ∧
      (0 : ZLat d) ∈ (singletonOriginCluster d).verts :=
    ⟨Finset.mem_singleton_self 0, Finset.mem_singleton_self 0⟩
  rw [ite_true hmem]
  have hsub : Subsingleton ((singletonOriginCluster d).edges → Fin 3) :=
    ⟨fun f g => funext fun ⟨e, he⟩ => (Finset.notMem_empty e he).elim⟩
  let f₀ : (singletonOriginCluster d).edges → Fin 3 := fun ⟨e, he⟩ => (Finset.notMem_empty e he).elim
  have huniv : (Finset.univ : Finset ((singletonOriginCluster d).edges → Fin 3)) = {f₀} := by
    ext f; simp [Subsingleton.elim f f₀]
  rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
  have hsrc : paritySources (singletonOriginCluster d) f₀ = ∅ := by
    ext v
    rw [paritySources, Finset.mem_filter]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro _ hodd
    unfold hasOddDegree at hodd
    have hempty : (Finset.univ : Finset (singletonOriginCluster d).edges) = ∅ := by
      ext ⟨e, he⟩; exact (Finset.notMem_empty e he).elim
    simp [hempty] at hodd
  have hcond : paritySources (singletonOriginCluster d) f₀ = ∅ ∧
      paritySources (singletonOriginCluster d) f₀ = (if (0 : ZLat d) = 0 then ∅ else {0, 0}) ∧
      (∀ e : (singletonOriginCluster d).edges, f₀ e ≠ 0 ∨ f₀ e ≠ 0) :=
    ⟨hsrc, by simpa using hsrc, fun ⟨e, he⟩ => (Finset.notMem_empty e he).elim⟩
  rw [ite_true hcond]
  have hempty : (Finset.univ : Finset (singletonOriginCluster d).edges) = ∅ := by
    ext ⟨e, he⟩; exact (Finset.notMem_empty e he).elim
  simp [hempty]

private lemma even_card_paritySources {d : ℕ} (H : SpatialCluster d) (k : H.edges → Fin 3) :
    Even (paritySources H k).card := by
  classical
  let deg : ZLat d → ℕ := fun v =>
    (Finset.univ.filter (fun e : H.edges => v ∈ e.1 ∧ k e = 1)).card
  have hsum_even : Even (∑ v ∈ H.verts, deg v) := by
    have hswap : ∑ v ∈ H.verts, deg v =
        ∑ e : H.edges, (H.verts.filter (fun v => v ∈ e.1 ∧ k e = 1)).card := by
      dsimp [deg]
      simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.even_sum _ fun e _ => ?_
    by_cases hke : k e = 1
    · obtain ⟨a, b, heq, ha, hb, hnn⟩ := H.edges_valid e.1 e.2
      have hab_ne : a ≠ b := fun h => isNearestNeighbor_irrefl a (h ▸ hnn)
      have hpair : H.verts.filter (fun v => v ∈ e.1 ∧ k e = 1) = {a, b} := by
        ext v
        simp only [Finset.mem_filter, heq, hke, and_true, Sym2.mem_iff, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      rw [hpair, Finset.card_pair hab_ne]
      exact even_two
    · have hempty : H.verts.filter (fun v => v ∈ e.1 ∧ k e = 1) = ∅ := by
        ext v; simp [hke]
      rw [hempty, Finset.card_empty]
      exact Even.zero
  have hmod : (∑ v ∈ H.verts, deg v) % 2 = (paritySources H k).card % 2 := by
    have hps_eq : paritySources H k = H.verts.filter (fun v => Odd (deg v)) := by
      ext v
      rw [paritySources, Finset.mem_filter, Finset.mem_filter]
      rfl
    rw [hps_eq]
    rw [Finset.sum_nat_mod, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : Odd (deg v)
    · simp [hv, Nat.odd_iff.mp hv]
    · simp [hv, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hv)]
  rw [Nat.even_iff, ← hmod, ← Nat.even_iff]
  exact hsum_even

private lemma sym2_map_add_injective {d : ℕ} (v : ZLat d) :
    Function.Injective (Sym2.map (· + v)) := by
  intro e₁ e₂ h
  have hcancel : Sym2.map (· + (-v)) (Sym2.map (· + v) e₁) =
      Sym2.map (· + (-v)) (Sym2.map (· + v) e₂) := congrArg _ h
  have hid : ∀ e : Sym2 (ZLat d), Sym2.map (· + (-v)) (Sym2.map (· + v) e) = e :=
    fun e => Sym2.ind (fun x y => by simp) e
  rwa [hid, hid] at hcancel

set_option maxHeartbeats 400000 in
private lemma a_cluster_glueClusterAt_mul {d : ℕ} (β : ℝ) (v : ZLat d)
    (C₁ C₂ : SpatialCluster d) (hv₁ : v ∈ C₁.verts) (h0₂ : (0 : ZLat d) ∈ C₂.verts)
    (hinter : C₁.verts ∩ (shiftCluster v C₂).verts = {v})
    (hdisj : Disjoint C₁.edges (shiftCluster v C₂).edges)
    (h0₁ : (0 : ZLat d) ∈ C₁.verts) (y : ZLat d) (hy₂ : y ∈ C₂.verts) :
    let G := glueClusterAt v C₁ C₂ hv₁ h0₂
    a_cluster d β G (y + v) = a_cluster d β C₁ v * a_cluster d β C₂ y := by
  classical
  intro G
  unfold a_cluster
  have hmemG : (0 : ZLat d) ∈ G.verts ∧ y + v ∈ G.verts :=
    ⟨Finset.mem_union_left _ h0₁, Finset.mem_union_right _ (Finset.mem_image_of_mem (· + v) hy₂)⟩
  have hmem₁ : (0 : ZLat d) ∈ C₁.verts ∧ v ∈ C₁.verts := ⟨h0₁, hv₁⟩
  have hmem₂ : (0 : ZLat d) ∈ C₂.verts ∧ y ∈ C₂.verts := ⟨h0₂, hy₂⟩
  rw [ite_true hmemG, ite_true hmem₁, ite_true hmem₂]
  -- Edge bijection G.edges ≃ C₁.edges ⊕ C₂.edges
  let mapEdge₂ : C₂.edges → G.edges := fun e =>
    ⟨Sym2.map (· + v) e.1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.2)⟩
  have hmap₂_inj : Function.Injective mapEdge₂ := fun e₁ e₂ h =>
    Subtype.ext (sym2_map_add_injective v (congrArg Subtype.val h))
  obtain ⟨edgeEquiv, hedge_inl, hedge_inr⟩ :
      ∃ (e : C₁.edges ⊕ C₂.edges ≃ G.edges),
        (∀ e₁ : C₁.edges, (e (Sum.inl e₁)).1 = e₁.1) ∧
        (∀ e₂ : C₂.edges, (e (Sum.inr e₂)).1 = Sym2.map (· + v) e₂.1) :=
    ⟨Equiv.ofBijective
      (Sum.elim (fun e => ⟨e.1, Finset.mem_union_left _ e.2⟩) mapEdge₂)
      ⟨by
        rintro (e₁ | e₁) (e₂ | e₂) h
        · dsimp only [Sum.elim] at h
          exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : G.edges → _) h))
        · exfalso
          have h1 : e₁.1 ∈ C₁.edges := e₁.2
          have h2 : e₁.1 ∈ (shiftCluster v C₂).edges := by
            have heq : e₁.1 = Sym2.map (· + v) e₂.1 := congrArg Subtype.val h
            rw [heq]; exact Finset.mem_image_of_mem _ e₂.2
          exact Finset.disjoint_left.mp hdisj h1 h2
        · exfalso
          have h2 : e₂.1 ∈ C₁.edges := e₂.2
          have h1 : e₂.1 ∈ (shiftCluster v C₂).edges := by
            have heq : Sym2.map (· + v) e₁.1 = e₂.1 := congrArg Subtype.val h
            rw [← heq]; exact Finset.mem_image_of_mem _ e₁.2
          exact Finset.disjoint_left.mp hdisj h2 h1
        · exact congrArg Sum.inr (hmap₂_inj h),
       by
        rintro ⟨e, he⟩
        rcases Finset.mem_union.mp he with he₁ | he₂
        · exact ⟨Sum.inl ⟨e, he₁⟩, rfl⟩
        · rcases Finset.mem_image.mp he₂ with ⟨e₀, he₀, rfl⟩
          exact ⟨Sum.inr ⟨e₀, he₀⟩, rfl⟩⟩,
     fun _ => rfl, fun _ => rfl⟩
  let assignEquiv : (G.edges → Fin 3) ≃ (C₁.edges → Fin 3) × (C₂.edges → Fin 3) :=
    (Equiv.arrowCongr edgeEquiv (Equiv.refl (Fin 3))).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  -- Degree parity relation at every vertex of G
  have hdeg_split : ∀ (k : G.edges → Fin 3),
      let k₁ := (assignEquiv k).1
      let k₂ := (assignEquiv k).2
      (∀ u ∈ C₁.verts, u ≠ v → (hasOddDegree G k u ↔ hasOddDegree C₁ k₁ u)) ∧
      (∀ w ∈ C₂.verts, w ≠ 0 → (hasOddDegree G k (w + v) ↔ hasOddDegree C₂ k₂ w)) ∧
      (hasOddDegree G k v ↔ (hasOddDegree C₁ k₁ v ↔ ¬ hasOddDegree C₂ k₂ 0)) := by
    intro k k₁ k₂
    have hk_card : ∀ u : ZLat d,
        (Finset.univ.filter (fun e : G.edges => u ∈ e.1 ∧ k e = 1)).card =
        (Finset.univ.filter (fun e₁ : C₁.edges => u ∈ e₁.1 ∧ k₁ e₁ = 1)).card +
        (Finset.univ.filter (fun e₂ : C₂.edges => (u - v) ∈ e₂.1 ∧ k₂ e₂ = 1)).card := by
      intro u
      have hcard_eq : (Finset.univ.filter (fun e : G.edges => u ∈ e.1 ∧ k e = 1)).card =
          (Finset.univ.filter (fun s : C₁.edges ⊕ C₂.edges =>
            u ∈ (edgeEquiv s).1 ∧ k (edgeEquiv s) = 1)).card := by
        refine Finset.card_bij (fun e _ => edgeEquiv.symm e)
          (fun e he => by
            rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
            simp [h1, h2])
          (fun _ _ _ _ h => edgeEquiv.symm.injective h)
          (fun s hs => ⟨edgeEquiv s, by
            rcases Finset.mem_filter.mp hs with ⟨_, h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩,
            edgeEquiv.symm_apply_apply s⟩)
      rw [hcard_eq]
      let S₁ : Finset (C₁.edges ⊕ C₂.edges) :=
        (Finset.univ.filter (fun e₁ : C₁.edges => u ∈ e₁.1 ∧ k₁ e₁ = 1)).map
          ⟨Sum.inl, Sum.inl_injective⟩
      let S₂ : Finset (C₂.edges ⊕ C₂.edges) := ∅
      have hunion : Finset.univ.filter (fun s : C₁.edges ⊕ C₂.edges =>
          u ∈ (edgeEquiv s).1 ∧ k (edgeEquiv s) = 1) =
          S₁ ∪ (Finset.univ.filter (fun e₂ : C₂.edges => (u - v) ∈ e₂.1 ∧ k₂ e₂ = 1)).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
        have hk₁_eq : ∀ e₁ : C₁.edges, k₁ e₁ = k (edgeEquiv (Sum.inl e₁)) := fun _ => rfl
        have hk₂_eq : ∀ e₂ : C₂.edges, k₂ e₂ = k (edgeEquiv (Sum.inr e₂)) := fun _ => rfl
        ext (e₁ | e₂)
        · simp [S₁, hedge_inl, hk₁_eq]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁,
            Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false,
            Sum.inr.injEq, exists_eq_right, false_or, hedge_inr, hk₂_eq]
          have hmem_iff : u ∈ Sym2.map (· + v) e₂.1 ↔ (u - v) ∈ e₂.1 := by
            refine Sym2.ind (fun a b => ?_) e₂.1
            simp [Sym2.mem_iff, sub_eq_iff_eq_add]
          exact and_congr hmem_iff Iff.rfl
      have hdisj_S : Disjoint S₁
          ((Finset.univ.filter (fun e₂ : C₂.edges => (u - v) ∈ e₂.1 ∧ k₂ e₂ = 1)).map
            ⟨Sum.inr, Sum.inr_injective⟩) := by
        refine Finset.disjoint_left.mpr fun s hs₁ hs₂ => ?_
        rcases Finset.mem_map.mp hs₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hs₂ with ⟨_, _, h⟩
        cases h
      rw [hunion, Finset.card_union_of_disjoint hdisj_S, Finset.card_map, Finset.card_map]
    refine ⟨?_, ?_, ?_⟩
    · intro u hu₁ huv
      unfold hasOddDegree
      rw [hk_card u]
      have hzero₂ : (Finset.univ.filter (fun e₂ : C₂.edges => (u - v) ∈ e₂.1 ∧ k₂ e₂ = 1)) = ∅ := by
        ext e₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hmem _
        obtain ⟨a, b, heq, ha, hb, _⟩ := C₂.edges_valid e₂.1 e₂.2
        rw [heq, Sym2.mem_iff] at hmem
        have huv_sh : u ∈ (shiftCluster v C₂).verts := by
          rcases hmem with h | h
          · have : u = a + v := sub_eq_iff_eq_add.mp h
            rw [this]; exact Finset.mem_image_of_mem (· + v) ha
          · have : u = b + v := sub_eq_iff_eq_add.mp h
            rw [this]; exact Finset.mem_image_of_mem (· + v) hb
        exact huv (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hu₁, huv_sh⟩))
      rw [hzero₂, Finset.card_empty, add_zero]
    · intro w hw₂ hw0
      unfold hasOddDegree
      rw [hk_card (w + v), add_sub_cancel_right]
      have hzero₁ : (Finset.univ.filter (fun e₁ : C₁.edges => (w + v) ∈ e₁.1 ∧ k₁ e₁ = 1)) = ∅ := by
        ext e₁
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hmem _
        obtain ⟨a, b, heq, ha, hb, _⟩ := C₁.edges_valid e₁.1 e₁.2
        rw [heq, Sym2.mem_iff] at hmem
        have hwv₁ : w + v ∈ C₁.verts := by rcases hmem with rfl | rfl <;> assumption
        have hwv₂ : w + v ∈ (shiftCluster v C₂).verts := Finset.mem_image_of_mem (· + v) hw₂
        have : w + v = v := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hwv₁, hwv₂⟩)
        exact hw0 (add_right_cancel (this.trans (zero_add v).symm))
      rw [hzero₁, Finset.card_empty, zero_add]
    · unfold hasOddDegree
      rw [hk_card v, sub_self, Nat.odd_add, ← Nat.not_odd_iff_even]
  -- Source set equivalences
  have hsrc_empty : ∀ (n : G.edges → Fin 3),
      let n₁ := (assignEquiv n).1
      let n₂ := (assignEquiv n).2
      paritySources G n = ∅ ↔ paritySources C₁ n₁ = ∅ ∧ paritySources C₂ n₂ = ∅ := by
    intro n n₁ n₂
    rcases hdeg_split n with ⟨hd₁, hd₂, hdv⟩
    constructor
    · intro hG
      have hnotG : ∀ u ∈ G.verts, ¬ hasOddDegree G n u := fun u hu hodd => by
        have : u ∈ (∅ : Finset (ZLat d)) := hG ▸ Finset.mem_filter.mpr ⟨hu, hodd⟩
        exact Finset.notMem_empty u this
      have hsub₁ : paritySources C₁ n₁ ⊆ {v} := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu₁, hodd₁⟩
        by_contra huv
        exact hnotG u (Finset.mem_union_left _ hu₁) ((hd₁ u hu₁ (Finset.mem_singleton.not.mp huv)).mpr hodd₁)
      have he₁ : paritySources C₁ n₁ = ∅ := by
        have hcard_le : (paritySources C₁ n₁).card ≤ 1 :=
          (Finset.card_le_card hsub₁).trans (by rw [Finset.card_singleton])
        rcases even_card_paritySources C₁ n₁ with ⟨m, hm⟩
        exact Finset.card_eq_zero.mp (by omega)
      have hnv₁ : ¬ hasOddDegree C₁ n₁ v := fun hodd => by
        have : v ∈ (∅ : Finset (ZLat d)) := he₁ ▸ Finset.mem_filter.mpr ⟨hv₁, hodd⟩
        exact Finset.notMem_empty v this
      have hnvG : ¬ hasOddDegree G n v := hnotG v (Finset.mem_union_left _ hv₁)
      have hnv₂ : ¬ hasOddDegree C₂ n₂ 0 := by tauto
      have he₂ : paritySources C₂ n₂ = ∅ := by
        ext w
        simp only [paritySources, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hw₂ hodd₂
        by_cases hw0 : w = 0
        · subst hw0; exact hnv₂ hodd₂
        · exact hnotG (w + v)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem (· + v) hw₂))
            ((hd₂ w hw₂ hw0).mpr hodd₂)
      exact ⟨he₁, he₂⟩
    · rintro ⟨he₁, he₂⟩
      have hnot₁ : ∀ u ∈ C₁.verts, ¬ hasOddDegree C₁ n₁ u := fun u hu h =>
        Finset.notMem_empty u (he₁ ▸ Finset.mem_filter.mpr ⟨hu, h⟩)
      have hnot₂ : ∀ w ∈ C₂.verts, ¬ hasOddDegree C₂ n₂ w := fun w hw h =>
        Finset.notMem_empty w (he₂ ▸ Finset.mem_filter.mpr ⟨hw, h⟩)
      ext u
      simp only [paritySources, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro huG
      by_cases huv : u = v
      · subst huv; have h1 := hnot₁ u hv₁; have h2 := hnot₂ 0 h0₂; tauto
      · rcases Finset.mem_union.mp huG with hu₁ | hu₂
        · rw [hd₁ u hu₁ huv]; exact hnot₁ u hu₁
        · rcases Finset.mem_image.mp hu₂ with ⟨w, hw₂, rfl⟩
          have hw0 : w ≠ 0 := fun h => huv (by simp [h])
          rw [hd₂ w hw₂ hw0]; exact hnot₂ w hw₂
  have hsrc_pair : ∀ (m : G.edges → Fin 3),
      let m₁ := (assignEquiv m).1
      let m₂ := (assignEquiv m).2
      paritySources G m = (if y + v = 0 then ∅ else {0, y + v}) ↔
      paritySources C₁ m₁ = (if v = 0 then ∅ else {0, v}) ∧
      paritySources C₂ m₂ = (if y = 0 then ∅ else {0, y}) := by
    intro m m₁ m₂
    by_cases hyv0 : y + v = 0
    · have hv_eq0 : v = 0 := by
        have h0_in₂ : (0 : ZLat d) ∈ (shiftCluster v C₂).verts := by
          rw [← hyv0]; exact Finset.mem_image_of_mem (· + v) hy₂
        exact (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h0₁, h0_in₂⟩)).symm
      have hy_eq0 : y = 0 := by rw [hv_eq0, add_zero] at hyv0; exact hyv0
      simp only [hv_eq0, hy_eq0, add_zero, ↓reduceIte]
      exact hsrc_empty m
    · rcases hdeg_split m with ⟨hd₁, hd₂, hdv⟩
      rw [ite_false hyv0]
      have h0_not_C2sh : v ≠ 0 → (0 : ZLat d) ∉ (shiftCluster v C₂).verts := by
        intro hv0 hmem
        exact hv0 (Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨h0₁, hmem⟩)).symm
      have hyv_not_C1 : y ≠ 0 → y + v ∉ C₁.verts := by
        intro hy0 hmem
        have hsh : y + v ∈ (shiftCluster v C₂).verts := Finset.mem_image_of_mem (· + v) hy₂
        have : y + v = v := Finset.mem_singleton.mp (hinter ▸ Finset.mem_inter.mpr ⟨hmem, hsh⟩)
        exact hy0 (add_right_cancel (this.trans (zero_add v).symm))
      constructor
      · intro hG
        have hG_iff : ∀ u ∈ G.verts, hasOddDegree G m u ↔ (u = 0 ∨ u = y + v) := by
          intro u hu
          have : u ∈ paritySources G m ↔ u ∈ ({0, y + v} : Finset (ZLat d)) := by rw [hG]
          simpa [paritySources, hu] using this
        by_cases hv0 : v = 0
        · subst hv0
          rw [add_zero] at hyv0 hG_iff
          rw [ite_true rfl, ite_false hyv0]
          have hsub₁ : paritySources C₁ m₁ ⊆ {0} := by
            intro u hu
            rcases Finset.mem_filter.mp hu with ⟨hu₁, hodd₁⟩
            by_contra hu0
            have hu_ne_0 : u ≠ 0 := Finset.mem_singleton.not.mp hu0
            have hoddG := (hd₁ u hu₁ hu_ne_0).mpr hodd₁
            rcases (hG_iff u (Finset.mem_union_left _ hu₁)).mp hoddG with rfl | rfl
            · exact hu_ne_0 rfl
            · exact hyv_not_C1 hyv0 (by simpa using hu₁)
          have he₁ : paritySources C₁ m₁ = ∅ := by
            have hle : (paritySources C₁ m₁).card ≤ 1 :=
              (Finset.card_le_card hsub₁).trans (by rw [Finset.card_singleton])
            rcases even_card_paritySources C₁ m₁ with ⟨k, hk⟩
            exact Finset.card_eq_zero.mp (by omega)
          have hnv₁ : ¬ hasOddDegree C₁ m₁ 0 := by
            intro h
            have hmem : (0 : ZLat d) ∈ paritySources C₁ m₁ := Finset.mem_filter.mpr ⟨hv₁, h⟩
            rw [he₁] at hmem
            exact Finset.notMem_empty 0 hmem
          have hvG : hasOddDegree G m 0 := (hG_iff 0 (Finset.mem_union_left _ h0₁)).mpr (Or.inl rfl)
          have hv₂ : hasOddDegree C₂ m₂ 0 := by tauto
          have he₂ : paritySources C₂ m₂ = {0, y} := by
            ext w
            simp only [paritySources, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hw₂, hodd₂⟩
              by_cases hw0 : w = 0
              · exact Or.inl hw0
              · have hoddG := (hd₂ w hw₂ hw0).mpr hodd₂
                simpa using (hG_iff (w + 0)
                  (Finset.mem_union_right _ (Finset.mem_image_of_mem (· + 0) hw₂))).mp hoddG
            · rintro (rfl | hwy)
              · exact ⟨h0₂, hv₂⟩
              · rw [hwy]
                refine ⟨hy₂, (hd₂ y hy₂ hyv0).mp ?_⟩
                have hy_sh : y + (0 : ZLat d) ∈ (shiftCluster 0 C₂).verts :=
                  Finset.mem_image_of_mem (· + 0) hy₂
                rw [add_zero] at hy_sh ⊢
                exact (hG_iff y (Finset.mem_union_right _ hy_sh)).mpr (Or.inr rfl)
          exact ⟨he₁, he₂⟩
        · rw [ite_false hv0]
          by_cases hy0 : y = 0
          · subst hy0
            rw [zero_add] at hyv0 hG_iff
            rw [ite_true rfl]
            have hsub₂ : paritySources C₂ m₂ ⊆ {0} := by
              intro w hw
              rcases Finset.mem_filter.mp hw with ⟨hw₂, hodd₂⟩
              by_contra hw_ne
              have hw0 : w ≠ 0 := Finset.mem_singleton.not.mp hw_ne
              have hoddG := (hd₂ w hw₂ hw0).mpr hodd₂
              rcases (hG_iff (w + v) (Finset.mem_union_right _
                (Finset.mem_image_of_mem (· + v) hw₂))).mp hoddG with h0 | hv_eq
              · exact h0_not_C2sh hv0 (h0 ▸ Finset.mem_image_of_mem (· + v) hw₂)
              · exact hw0 (add_right_cancel (hv_eq.trans (zero_add v).symm))
            have he₂ : paritySources C₂ m₂ = ∅ := by
              have hle : (paritySources C₂ m₂).card ≤ 1 :=
                (Finset.card_le_card hsub₂).trans (by rw [Finset.card_singleton])
              rcases even_card_paritySources C₂ m₂ with ⟨k, hk⟩
              exact Finset.card_eq_zero.mp (by omega)
            have hnv₂ : ¬ hasOddDegree C₂ m₂ 0 := by
              intro h
              have hmem : (0 : ZLat d) ∈ paritySources C₂ m₂ := Finset.mem_filter.mpr ⟨h0₂, h⟩
              rw [he₂] at hmem
              exact Finset.notMem_empty 0 hmem
            have hvG : hasOddDegree G m v := (hG_iff v (Finset.mem_union_left _ hv₁)).mpr (Or.inr rfl)
            have hv₁_odd : hasOddDegree C₁ m₁ v := by tauto
            have he₁ : paritySources C₁ m₁ = {0, v} := by
              ext u
              simp only [paritySources, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hu₁, hodd₁⟩
                by_cases huv : u = v
                · exact Or.inr huv
                · exact (hG_iff u (Finset.mem_union_left _ hu₁)).mp ((hd₁ u hu₁ huv).mpr hodd₁)
              · rintro (rfl | rfl)
                · exact ⟨h0₁, (hd₁ 0 h0₁ (Ne.symm hv0)).mp
                    ((hG_iff 0 (Finset.mem_union_left _ h0₁)).mpr (Or.inl rfl))⟩
                · exact ⟨hv₁, hv₁_odd⟩
            exact ⟨he₁, he₂⟩
          · rw [ite_false hy0]
            -- v ≠ 0 and y ≠ 0: on C₁ \ {v}, only 0 is odd, so paritySources C₁ m₁ = {0, v}
            have honC₁ : ∀ u ∈ C₁.verts, u ≠ v → (hasOddDegree C₁ m₁ u ↔ u = 0) := by
              intro u hu₁ huv
              rw [← hd₁ u hu₁ huv, hG_iff u (Finset.mem_union_left _ hu₁)]
              exact ⟨fun h => h.resolve_right (fun heq => hyv_not_C1 hy0 (heq ▸ hu₁)),
                fun h => Or.inl h⟩
            have h0_in₁ : (0 : ZLat d) ∈ paritySources C₁ m₁ :=
              Finset.mem_filter.mpr ⟨h0₁, (honC₁ 0 h0₁ (Ne.symm hv0)).mpr rfl⟩
            have hsub₁ : paritySources C₁ m₁ ⊆ {0, v} := by
              intro u hu
              rcases Finset.mem_filter.mp hu with ⟨hu₁, hodd₁⟩
              by_cases huv : u = v
              · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr huv)
              · exact Finset.mem_insert.mpr (Or.inl ((honC₁ u hu₁ huv).mp hodd₁))
            have hv_in₁ : v ∈ paritySources C₁ m₁ := by
              by_contra hv_not
              have honly0 : paritySources C₁ m₁ = {0} := by
                ext u
                simp only [Finset.mem_singleton]
                refine ⟨fun hu => ?_, fun h => h ▸ h0_in₁⟩
                rcases Finset.mem_insert.mp (hsub₁ hu) with rfl | hv_eq
                · rfl
                · exact (hv_not (Finset.mem_singleton.mp hv_eq ▸ hu)).elim
              rcases even_card_paritySources C₁ m₁ with ⟨k, hk⟩
              rw [honly0, Finset.card_singleton] at hk
              omega
            have he₁ : paritySources C₁ m₁ = {0, v} := by
              refine Finset.Subset.antisymm hsub₁ fun u hu => ?_
              rcases Finset.mem_insert.mp hu with rfl | hv_eq
              · exact h0_in₁
              · rw [Finset.mem_singleton.mp hv_eq]; exact hv_in₁
            have hv₁_odd : hasOddDegree C₁ m₁ v := (Finset.mem_filter.mp hv_in₁).2
            have hv_ne_yv : v ≠ y + v := fun h => hy0 (add_right_cancel ((zero_add v).trans h).symm)
            have hnvG : ¬ hasOddDegree G m v := by
              rw [hG_iff v (Finset.mem_union_left _ hv₁)]
              push Not; exact ⟨hv0, hv_ne_yv⟩
            have hv₂_odd : hasOddDegree C₂ m₂ 0 := by tauto
            have he₂ : paritySources C₂ m₂ = {0, y} := by
              ext w
              simp only [paritySources, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hw₂, hodd₂⟩
                by_cases hw0 : w = 0
                · exact Or.inl hw0
                · have hoddG := (hd₂ w hw₂ hw0).mpr hodd₂
                  rcases (hG_iff (w + v) (Finset.mem_union_right _
                    (Finset.mem_image_of_mem (· + v) hw₂))).mp hoddG with h0 | hy_eq
                  · exact (h0_not_C2sh hv0 (h0 ▸ Finset.mem_image_of_mem (· + v) hw₂)).elim
                  · exact Or.inr (add_right_cancel hy_eq)
              · rintro (rfl | hwy)
                · exact ⟨h0₂, hv₂_odd⟩
                · rw [hwy]
                  refine ⟨hy₂, (hd₂ y hy₂ hy0).mp ?_⟩
                  exact (hG_iff (y + v) (Finset.mem_union_right _
                    (Finset.mem_image_of_mem (· + v) hy₂))).mpr (Or.inr rfl)
            exact ⟨he₁, he₂⟩
      · rintro ⟨he₁, he₂⟩
        have h1_iff : ∀ u ∈ C₁.verts,
            hasOddDegree C₁ m₁ u ↔ u ∈ (if v = 0 then (∅ : Finset (ZLat d)) else {0, v}) := by
          intro u hu₁
          have : u ∈ paritySources C₁ m₁ ↔
              u ∈ (if v = 0 then (∅ : Finset (ZLat d)) else {0, v}) := by rw [he₁]
          simpa [paritySources, hu₁] using this
        have h2_iff : ∀ w ∈ C₂.verts,
            hasOddDegree C₂ m₂ w ↔ w ∈ (if y = 0 then (∅ : Finset (ZLat d)) else {0, y}) := by
          intro w hw₂
          have : w ∈ paritySources C₂ m₂ ↔
              w ∈ (if y = 0 then (∅ : Finset (ZLat d)) else {0, y}) := by rw [he₂]
          simpa [paritySources, hw₂] using this
        ext u
        simp only [paritySources, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨huG, hoddG⟩
          by_cases huv : u = v
          · subst huv
            have hm1v := h1_iff u hv₁
            have hm20 := h2_iff 0 h0₂
            by_cases hu0 : u = 0
            · exact Or.inl hu0
            · by_cases hy0 : y = 0
              · subst hy0; exact Or.inr (zero_add u).symm
              · rw [ite_false hu0] at hm1v
                rw [ite_false hy0] at hm20
                have h1true : hasOddDegree C₁ m₁ u := hm1v.mpr (by simp)
                have h2true : hasOddDegree C₂ m₂ 0 := hm20.mpr (by simp)
                exfalso; tauto
          · rcases Finset.mem_union.mp huG with hu₁ | hu₂
            · have hodd₁ := (hd₁ u hu₁ huv).mp hoddG
              have hmem₁ := (h1_iff u hu₁).mp hodd₁
              by_cases hv0 : v = 0
              · rw [ite_true hv0] at hmem₁; exact (Finset.notMem_empty u hmem₁).elim
              · rw [ite_false hv0] at hmem₁
                rcases Finset.mem_insert.mp hmem₁ with rfl | hv_eq
                · exact Or.inl rfl
                · exact (huv (Finset.mem_singleton.mp hv_eq)).elim
            · rcases Finset.mem_image.mp hu₂ with ⟨w, hw₂, rfl⟩
              have hw0 : w ≠ 0 := fun h => huv (by simp [h])
              have hodd₂ := (hd₂ w hw₂ hw0).mp hoddG
              have hmem₂ := (h2_iff w hw₂).mp hodd₂
              by_cases hy0 : y = 0
              · rw [ite_true hy0] at hmem₂; exact (Finset.notMem_empty w hmem₂).elim
              · rw [ite_false hy0] at hmem₂
                rcases Finset.mem_insert.mp hmem₂ with rfl | hy_eq
                · exact (hw0 rfl).elim
                · rw [Finset.mem_singleton.mp hy_eq]; exact Or.inr rfl
        · rintro (rfl | rfl)
          · refine ⟨Finset.mem_union_left _ h0₁, ?_⟩
            by_cases hv0 : v = 0
            · subst hv0
              have hy0 : y ≠ 0 := by simpa using hyv0
              have h1f : ¬ hasOddDegree C₁ m₁ 0 := by
                rw [h1_iff 0 hv₁, ite_true rfl]; exact Finset.notMem_empty 0
              have h2t : hasOddDegree C₂ m₂ 0 := by
                rw [h2_iff 0 h0₂, ite_false hy0]; simp
              tauto
            · rw [hd₁ 0 h0₁ (Ne.symm hv0), h1_iff 0 h0₁, ite_false hv0]; simp
          · refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem (· + v) hy₂), ?_⟩
            by_cases hy0 : y = 0
            · subst hy0; rw [zero_add] at hyv0 ⊢
              have h1t : hasOddDegree C₁ m₁ v := by
                rw [h1_iff v hv₁, ite_false hyv0]; simp
              have h2f : ¬ hasOddDegree C₂ m₂ 0 := by
                rw [h2_iff 0 h0₂, ite_true rfl]; exact Finset.notMem_empty 0
              tauto
            · rw [hd₂ y hy₂ hy0, h2_iff y hy₂, ite_false hy0]; simp
  -- Combine product of double sums via assignEquiv
  let term₁ : (C₁.edges → Fin 3) → (C₁.edges → Fin 3) → ℝ := fun n₁ m₁ =>
    if paritySources C₁ n₁ = ∅ ∧
       paritySources C₁ m₁ = (if v = 0 then ∅ else {0, v}) ∧
       (∀ e : C₁.edges, n₁ e ≠ 0 ∨ m₁ e ≠ 0) then
      ∏ e : C₁.edges, edgeParityWeight β (n₁ e) * edgeParityWeight β (m₁ e)
    else 0
  let term₂ : (C₂.edges → Fin 3) → (C₂.edges → Fin 3) → ℝ := fun n₂ m₂ =>
    if paritySources C₂ n₂ = ∅ ∧
       paritySources C₂ m₂ = (if y = 0 then ∅ else {0, y}) ∧
       (∀ e : C₂.edges, n₂ e ≠ 0 ∨ m₂ e ≠ 0) then
      ∏ e : C₂.edges, edgeParityWeight β (n₂ e) * edgeParityWeight β (m₂ e)
    else 0
  trans (∑ p : (C₁.edges → Fin 3) × (C₂.edges → Fin 3),
    ∑ q : (C₁.edges → Fin 3) × (C₂.edges → Fin 3), term₁ p.1 q.1 * term₂ p.2 q.2)
  · rw [← Equiv.sum_comp assignEquiv.symm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp assignEquiv.symm]
    refine Finset.sum_congr rfl fun q _ => ?_
    let n := assignEquiv.symm p
    let m := assignEquiv.symm q
    have hn_eq : assignEquiv n = p := assignEquiv.apply_symm_apply p
    have hm_eq : assignEquiv m = q := assignEquiv.apply_symm_apply q
    let n₁ := (assignEquiv n).1
    let n₂ := (assignEquiv n).2
    let m₁ := (assignEquiv m).1
    let m₂ := (assignEquiv m).2
    have hn1_p : p.1 = n₁ := (congrArg Prod.fst hn_eq).symm
    have hn2_p : p.2 = n₂ := (congrArg Prod.snd hn_eq).symm
    have hm1_q : q.1 = m₁ := (congrArg Prod.fst hm_eq).symm
    have hm2_q : q.2 = m₂ := (congrArg Prod.snd hm_eq).symm
    rw [hn1_p, hn2_p, hm1_q, hm2_q]
    have hsupp_iff : (∀ e : G.edges, n e ≠ 0 ∨ m e ≠ 0) ↔
        (∀ e₁ : C₁.edges, n₁ e₁ ≠ 0 ∨ m₁ e₁ ≠ 0) ∧
        (∀ e₂ : C₂.edges, n₂ e₂ ≠ 0 ∨ m₂ e₂ ≠ 0) := by
      constructor
      · intro hall
        exact ⟨fun e₁ => hall (edgeEquiv (Sum.inl e₁)),
          fun e₂ => hall (edgeEquiv (Sum.inr e₂))⟩
      · rintro ⟨h1, h2⟩ e
        obtain ⟨s, rfl⟩ := edgeEquiv.surjective e
        rcases s with e₁ | e₂
        · exact h1 e₁
        · exact h2 e₂
    have hprod_eq : (∏ e : G.edges, edgeParityWeight β (n e) * edgeParityWeight β (m e)) =
        (∏ e₁ : C₁.edges, edgeParityWeight β (n₁ e₁) * edgeParityWeight β (m₁ e₁)) *
        (∏ e₂ : C₂.edges, edgeParityWeight β (n₂ e₂) * edgeParityWeight β (m₂ e₂)) := by
      rw [← Equiv.prod_comp edgeEquiv]
      exact Fintype.prod_sum_type _
    have hcond_iff :
        (paritySources G n = ∅ ∧
         paritySources G m = (if y + v = 0 then ∅ else {0, y + v}) ∧
         (∀ e : G.edges, n e ≠ 0 ∨ m e ≠ 0)) ↔
        (paritySources C₁ n₁ = ∅ ∧
         paritySources C₁ m₁ = (if v = 0 then ∅ else {0, v}) ∧
         (∀ e : C₁.edges, n₁ e ≠ 0 ∨ m₁ e ≠ 0)) ∧
        (paritySources C₂ n₂ = ∅ ∧
         paritySources C₂ m₂ = (if y = 0 then ∅ else {0, y}) ∧
         (∀ e : C₂.edges, n₂ e ≠ 0 ∨ m₂ e ≠ 0)) := by
      have hse : paritySources G n = ∅ ↔
          paritySources C₁ n₁ = ∅ ∧ paritySources C₂ n₂ = ∅ := hsrc_empty n
      have hsp : paritySources G m = (if y + v = 0 then ∅ else {0, y + v}) ↔
          paritySources C₁ m₁ = (if v = 0 then ∅ else {0, v}) ∧
          paritySources C₂ m₂ = (if y = 0 then ∅ else {0, y}) := hsrc_pair m
      rw [hse, hsp, hsupp_iff]
      exact ⟨fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ => ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩,
        fun ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩⟩ => ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩⟩
    dsimp only [term₁, term₂]
    dsimp only [n, m] at hcond_iff hprod_eq
    by_cases hc : paritySources G (assignEquiv.symm p) = ∅ ∧
        paritySources G (assignEquiv.symm q) = (if y + v = 0 then ∅ else {0, y + v}) ∧
        (∀ e : G.edges, assignEquiv.symm p e ≠ 0 ∨ assignEquiv.symm q e ≠ 0)
    · rcases hcond_iff.mp hc with ⟨hc1, hc2⟩
      rw [ite_true hc, ite_true hc1, ite_true hc2]
      exact hprod_eq
    · by_cases hc1 : paritySources C₁ n₁ = ∅ ∧
          paritySources C₁ m₁ = (if v = 0 then ∅ else {0, v}) ∧
          (∀ e : C₁.edges, n₁ e ≠ 0 ∨ m₁ e ≠ 0)
      · have hc2 : ¬ (paritySources C₂ n₂ = ∅ ∧
            paritySources C₂ m₂ = (if y = 0 then ∅ else {0, y}) ∧
            (∀ e : C₂.edges, n₂ e ≠ 0 ∨ m₂ e ≠ 0)) := fun h => hc (hcond_iff.mpr ⟨hc1, h⟩)
        simp only [hc, hc1, hc2, ↓reduceIte, mul_zero]
      · simp only [hc, hc1, ↓reduceIte, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    simp_rw [← Finset.mul_sum]
    rfl

/-! ### Section 2.4: Full Word Bijection, Transition Kernel `Φ_u`, Deletion Bound (3.17),
    Uniform Exponential Forgetting (H2, 3.18), and Bounded History Ratios (3.19) -/

@[expose] abbrev Word {d : ℕ} (Y : Set (RVec d)) (n : ℕ) : Type :=
  BLIrr Y × (Fin n → AIrr Y) × BRIrr Y

@[expose] def wordDisp {d : ℕ} {Y : Set (RVec d)} {n : ℕ} (w : Word Y n) : ZLat d :=
  w.1.y + (∑ k : Fin n, (w.2.1 k).y) + w.2.2.y

@[expose] def consTupleEquiv (α β : Type*) (n : ℕ) :
    (Fin (n + 1) → α) × β ≃ α × ((Fin n → α) × β) where
  toFun p := (p.1 0, (fun i => p.1 i.succ, p.2))
  invFun q := (Fin.cons q.1 q.2.1, q.2.2)
  left_inv _p := Prod.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i) rfl
  right_inv _q := rfl

noncomputable def rightWordEquiv {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) : ∀ (n : ℕ), (Fin n → AIrr Y) × BRIrr Y ≃ RightCluster Y n
  | 0 =>
    { toFun := fun p => bRIrrEquivRightZero Y p.2
      invFun := fun R => (Fin.elim0, (bRIrrEquivRightZero Y).symm R)
      left_inv := fun ⟨_f, bR⟩ =>
        Prod.ext (funext fun i => Fin.elim0 i) ((bRIrrEquivRightZero Y).left_inv bR)
      right_inv := fun R => (bRIrrEquivRightZero Y).right_inv R }
  | n + 1 =>
    (consTupleEquiv (AIrr Y) (BRIrr Y) n).trans
      ((Equiv.prodCongr (Equiv.refl (AIrr Y)) (rightWordEquiv hY n)).trans
        (rightClusterStepEquiv hY n))

private lemma rightClusterStepEquiv_C {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (n : ℕ) (γ : AIrr Y) (R : RightCluster Y n) :
    (rightClusterStepEquiv hY n (γ, R)).C = glueClusterAt γ.y γ.C R.C γ.y_mem R.zero_mem := by
  simp [rightClusterStepEquiv]

private lemma rightClusterStepEquiv_y {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (n : ℕ) (γ : AIrr Y) (R : RightCluster Y n) :
    (rightClusterStepEquiv hY n (γ, R)).y = R.y + γ.y := by
  simp [rightClusterStepEquiv]

lemma topClusterEquiv_val {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (n : ℕ) (bL : BLIrr Y) (R : RightCluster Y n) :
    (topClusterEquiv hY n (bL, R)).1 =
      (glueClusterAt bL.y bL.C R.C bL.y_mem R.zero_mem, R.y + bL.y) := by
  simp [topClusterEquiv]

private lemma consTupleEquiv_apply {α β : Type*} (n : ℕ) (p : (Fin (n + 1) → α) × β) :
    consTupleEquiv α β n p = (p.1 0, (fun i => p.1 i.succ, p.2)) := rfl

@[expose] noncomputable def wordClusterEquiv {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (n : ℕ) :
    Word Y n ≃
      {p : SpatialCluster d × ZLat d //
        (0 : ZLat d) ∈ p.1.verts ∧ p.2 ∈ p.1.verts ∧ decompCount Y p.1 p.2 = n + 1} :=
  (Equiv.prodCongr (Equiv.refl (BLIrr Y)) (rightWordEquiv hY n)).trans (topClusterEquiv hY n)

lemma rightWordEquiv_disp_and_a {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (β : ℝ) :
    ∀ (n : ℕ) (γ : Fin n → AIrr Y) (bR : BRIrr Y),
      let R := rightWordEquiv hY n (γ, bR)
      R.y = (∑ k : Fin n, (γ k).y) + bR.y ∧
      a_cluster d β R.C R.y =
        (∏ k : Fin n, a_cluster d β (γ k).C (γ k).y) * a_cluster d β bR.C bR.y
  | 0, _γ, bR => by
    simp [rightWordEquiv, bRIrrEquivRightZero]
  | n + 1, γ, bR => by
    let γ' : Fin n → AIrr Y := fun i => γ i.succ
    let R' := rightWordEquiv hY n (γ', bR)
    rcases rightWordEquiv_disp_and_a hY β n γ' bR with ⟨hdisp', ha'⟩
    have hR_eq : rightWordEquiv hY (n + 1) (γ, bR) = rightClusterStepEquiv hY n (γ 0, R') := by
      simp [rightWordEquiv, consTupleEquiv_apply, γ', R']
    rw [hR_eq]
    have hprops := glueClusterAt_cone_props hY (γ 0).y_mem R'.zero_mem
      (fun u hu => ((γ 0).verts_mid u hu).2) R'.verts_right
    have ha_mul := a_cluster_glueClusterAt_mul β (γ 0).y (γ 0).C R'.C (γ 0).y_mem R'.zero_mem
      hprops.1 hprops.2.1 (γ 0).zero_mem R'.y R'.y_mem
    refine ⟨?_, ?_⟩
    · rw [rightClusterStepEquiv_y, hdisp', Fin.sum_univ_succ]
      abel
    · rw [rightClusterStepEquiv_C, rightClusterStepEquiv_y, ha_mul, ha', Fin.prod_univ_succ, mul_assoc]

/-- Left-to-right history of irreducible pieces shifted so its current right cut-vertex is `0`. -/
inductive Hist {d : ℕ} (Y : Set (RVec d))
  | base (bL : BLIrr Y) : Hist Y
  | snoc (h : Hist Y) (γ : AIrr Y) : Hist Y

@[expose] def Hist.verts {d : ℕ} {Y : Set (RVec d)} : Hist Y → Finset (ZLat d)
  | .base bL => bL.C.verts.image (· + (-bL.y))
  | .snoc h γ => (h.verts ∪ γ.C.verts).image (· + (-γ.y))

@[expose] def Hist.appendList {d : ℕ} {Y : Set (RVec d)} : Hist Y → List (AIrr Y) → Hist Y
  | h, [] => h
  | h, γ :: rest => (h.snoc γ).appendList rest

lemma Hist.appendList_append {d : ℕ} {Y : Set (RVec d)}
    (h : Hist Y) (L₁ L₂ : List (AIrr Y)) :
    h.appendList (L₁ ++ L₂) = (h.appendList L₁).appendList L₂ := by
  induction L₁ generalizing h with
  | nil => rfl
  | cons γ rest ih => exact ih (h.snoc γ)

lemma Hist.zero_mem_verts {d : ℕ} {Y : Set (RVec d)} :
    ∀ h : Hist Y, (0 : ZLat d) ∈ h.verts
  | .base bL => by
    have : bL.y + (-bL.y) ∈ (Hist.base bL).verts := Finset.mem_image_of_mem _ bL.y_mem
    simpa using this
  | .snoc h γ => by
    have : γ.y + (-γ.y) ∈ (h.snoc γ).verts :=
      Finset.mem_image_of_mem _ (Finset.mem_union_right _ γ.y_mem)
    simpa using this

lemma Hist.verts_left_cone {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) :
    ∀ (h : Hist Y) (z : ZLat d), z ∈ h.verts → z = 0 ∨ -zToR z ∈ Y
  | .base bL, z, hz => by
    rcases Finset.mem_image.mp hz with ⟨u, hu, rfl⟩
    rcases bL.verts_left u hu with rfl | huL
    · left; simp
    · right
      have : -zToR (u + (-bL.y)) = zToR bL.y - zToR u := by
        rw [zToR_add, zToR_neg]; abel
      rwa [this]
  | .snoc h γ, z, hz => by
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rcases Finset.mem_union.mp hw with hw_h | hw_γ
    · rcases Hist.verts_left_cone hY h w hw_h with rfl | hwL
      · right
        have : -zToR ((0 : ZLat d) + (-γ.y)) = zToR γ.y := by
          rw [zero_add, zToR_neg, neg_neg]
        rw [this]; exact γ.y_cone
      · right
        have : -zToR (w + (-γ.y)) = zToR γ.y + (-zToR w) := by
          rw [zToR_add, zToR_neg]; abel
        rw [this]; exact hY.add_mem _ γ.y_cone _ hwL
    · rcases (γ.verts_mid w hw_γ).2 with rfl | hwL
      · left; simp
      · right
        have : -zToR (w + (-γ.y)) = zToR γ.y - zToR w := by
          rw [zToR_add, zToR_neg]; abel
        rwa [this]

lemma emptyBL_hist_verts {d : ℕ} {Y : Set (RVec d)} :
    (Hist.base (emptyBL Y)).verts = {(0 : ZLat d)} := by
  ext z
  simp [Hist.verts, emptyBL, singletonOriginCluster]

@[expose] def sufDisp {d : ℕ} {Y : Set (RVec d)} : List (AIrr Y) → ZLat d
  | [] => 0
  | γ :: rest => γ.y + sufDisp rest

lemma Hist.appendList_verts_decomp {d : ℕ} {Y : Set (RVec d)}
    (h : Hist Y) (suf : List (AIrr Y)) :
    (h.appendList suf).verts =
      ((Hist.base (emptyBL Y)).appendList suf).verts ∪
      h.verts.image (· + (-sufDisp suf)) := by
  induction suf generalizing h with
  | nil =>
    rw [Hist.appendList, Hist.appendList, emptyBL_hist_verts, sufDisp, neg_zero]
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, add_zero, exists_eq_right]
    exact ⟨fun hz => Or.inr hz, fun h' => h'.elim (fun hz0 => hz0 ▸ h.zero_mem_verts) id⟩
  | cons γ rest ih =>
    change ((h.snoc γ).appendList rest).verts =
      (((Hist.base (emptyBL Y)).snoc γ).appendList rest).verts ∪
      h.verts.image (· + (-(γ.y + sufDisp rest)))
    rw [ih (h.snoc γ), ih ((Hist.base (emptyBL Y)).snoc γ)]
    have hshift_union : ∀ A B : Finset (ZLat d),
        ((A ∪ B).image (· + (-γ.y))).image (· + (-sufDisp rest)) =
          A.image (· + (-(γ.y + sufDisp rest))) ∪ B.image (· + (-(γ.y + sufDisp rest))) := by
      intro A B
      ext z
      simp only [Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨_, ⟨w, hw | hw, rfl⟩, rfl⟩
        · exact Or.inl ⟨w, hw, by abel⟩
        · exact Or.inr ⟨w, hw, by abel⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact ⟨w + (-γ.y), ⟨w, Or.inl hw, rfl⟩, by abel⟩
        · exact ⟨w + (-γ.y), ⟨w, Or.inr hw, rfl⟩, by abel⟩
    have hempty_sub : (Hist.base (emptyBL Y)).verts ∪ γ.C.verts = γ.C.verts := by
      rw [emptyBL_hist_verts]
      ext z
      simp only [Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun h' => h'.elim (fun hz0 => hz0 ▸ γ.zero_mem) id, Or.inr⟩
    have hsnoc_verts : ∀ a : Hist Y, (a.snoc γ).verts = (a.verts ∪ γ.C.verts).image (· + (-γ.y)) :=
      fun _ => rfl
    rw [hsnoc_verts h, hsnoc_verts (Hist.base (emptyBL Y)), hshift_union h.verts γ.C.verts, hempty_sub]
    have hγ_shift : (γ.C.verts.image (· + (-γ.y))).image (· + (-sufDisp rest)) =
        γ.C.verts.image (· + (-(γ.y + sufDisp rest))) := by
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, by abel⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w + (-γ.y), ⟨w, hw, rfl⟩, by abel⟩
    rw [hγ_shift]
    ext z
    simp only [Finset.mem_union]
    tauto

/-- Prefix histories at transitions `0, ..., n` starting from initial history `h`. -/
@[expose] def histPrefix {d : ℕ} {Y : Set (RVec d)} (h : Hist Y) :
    ∀ {n : ℕ}, (Fin n → AIrr Y) → Fin (n + 1) → Hist Y
  | 0, _γ => fun _ => h
  | _ + 1, γ => Fin.cons h (histPrefix (h.snoc (γ 0)) (fun i => γ i.succ))

private def takeTupleList {d : ℕ} {Y : Set (RVec d)} :
    ∀ {n : ℕ}, (Fin n → AIrr Y) → ℕ → List (AIrr Y)
  | 0, _γ, _ => []
  | _ + 1, _γ, 0 => []
  | _ + 1, γ, k + 1 => γ 0 :: takeTupleList (fun i => γ i.succ) k

private lemma takeTupleList_length {d : ℕ} {Y : Set (RVec d)} :
    ∀ {n : ℕ} (γ : Fin n → AIrr Y) {k : ℕ}, k ≤ n → (takeTupleList γ k).length = k
  | 0, _γ, k, hk => by
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    rfl
  | _ + 1, _γ, 0, _ => rfl
  | n + 1, γ, k + 1, hk => by
    dsimp [takeTupleList]
    rw [takeTupleList_length (fun i => γ i.succ) (Nat.le_of_succ_le_succ hk)]

private lemma histPrefix_eq_appendList {d : ℕ} {Y : Set (RVec d)} :
    ∀ {n : ℕ} (h : Hist Y) (γ : Fin n → AIrr Y) (k : Fin (n + 1)),
      histPrefix h γ k = h.appendList (takeTupleList γ (k : ℕ))
  | 0, h, _γ, k => by
    obtain rfl : k = 0 := Fin.eq_zero k
    rfl
  | n + 1, h, γ, k => by
    refine Fin.cases ?_ (fun i => ?_) k
    · rfl
    · change histPrefix (h.snoc (γ 0)) (fun j => γ j.succ) i =
        (h.snoc (γ 0)).appendList (takeTupleList (fun j => γ j.succ) (i : ℕ))
      exact histPrefix_eq_appendList (h.snoc (γ 0)) (fun j => γ j.succ) i

/-- Initial exclusion factor `Φ_u(b_L) = q_u(V(b_L))` and conditional transition kernel
`Φ_u(s | h) = q_u(V(h) ∪ V(s)) / q_u(V(h))`. -/
@[expose] noncomputable def phiInit (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)} (bL : BLIrr Y) : ℝ :=
  q_inf d u (Hist.base bL).verts

@[expose] noncomputable def phiTrans (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (S_piece : Finset (ZLat d)) (h : Hist Y) : ℝ :=
  q_inf d u (h.verts ∪ S_piece) / q_inf d u h.verts

lemma phiInit_emptyBL (d : ℕ) (u : ℝ × ℝ) (Y : Set (RVec d)) :
    phiInit d u (emptyBL Y) = q_inf d u {(0 : ZLat d)} := by
  unfold phiInit
  rw [emptyBL_hist_verts]

lemma phiTrans_emptyBR (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)} (h : Hist Y)
    (hq_pos : 0 < q_inf d u h.verts) :
    phiTrans d u (emptyBR Y).C.verts h = 1 := by
  unfold phiTrans
  have hunion : h.verts ∪ (emptyBR Y).C.verts = h.verts := by
    have : (emptyBR Y).C.verts = {(0 : ZLat d)} := rfl
    rw [this]
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun hz => hz.elim id fun hz0 => hz0 ▸ h.zero_mem_verts, Or.inl⟩
  rw [hunion, div_self hq_pos.ne']

private lemma q_inf_rightWord_telescope {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) {u : ℝ × ℝ}
    (hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S)
    (hq_trans : ∀ (S : Finset (ZLat d)) (x : ZLat d), q_inf d u (S.image (· + x)) = q_inf d u S) :
    ∀ (n : ℕ) (h : Hist Y) (γ : Fin n → AIrr Y) (bR : BRIrr Y),
      q_inf d u h.verts *
        ((∏ i : Fin n, phiTrans d u (γ i).C.verts (histPrefix h γ i.castSucc)) *
          phiTrans d u bR.C.verts (histPrefix h γ (Fin.last n))) =
      q_inf d u (h.verts ∪ (rightWordEquiv hY n (γ, bR)).C.verts)
  | 0, h, _γ, bR => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    change q_inf d u h.verts * (q_inf d u (h.verts ∪ bR.C.verts) / q_inf d u h.verts) =
      q_inf d u (h.verts ∪ bR.C.verts)
    exact mul_div_cancel₀ _ (hq_pos h.verts).ne'
  | n + 1, h, γ, bR => by
    let γ' : Fin n → AIrr Y := fun i => γ i.succ
    let R' := rightWordEquiv hY n (γ', bR)
    have hprod : (∏ i : Fin (n + 1), phiTrans d u (γ i).C.verts (histPrefix h γ i.castSucc)) =
        phiTrans d u (γ 0).C.verts h *
          ∏ i : Fin n, phiTrans d u (γ' i).C.verts (histPrefix (h.snoc (γ 0)) γ' i.castSucc) := by
      rw [Fin.prod_univ_succ]
      rfl
    have hlast : histPrefix h γ (Fin.last (n + 1)) = histPrefix (h.snoc (γ 0)) γ' (Fin.last n) := rfl
    rw [hprod, hlast]
    have hstep1 : q_inf d u h.verts * phiTrans d u (γ 0).C.verts h =
        q_inf d u (h.snoc (γ 0)).verts := by
      unfold phiTrans
      rw [mul_div_cancel₀ _ (hq_pos h.verts).ne']
      exact (hq_trans (h.verts ∪ (γ 0).C.verts) (-(γ 0).y)).symm
    calc q_inf d u h.verts *
          ((phiTrans d u (γ 0).C.verts h *
              ∏ i : Fin n, phiTrans d u (γ' i).C.verts (histPrefix (h.snoc (γ 0)) γ' i.castSucc)) *
            phiTrans d u bR.C.verts (histPrefix (h.snoc (γ 0)) γ' (Fin.last n)))
        = (q_inf d u h.verts * phiTrans d u (γ 0).C.verts h) *
          ((∏ i : Fin n, phiTrans d u (γ' i).C.verts (histPrefix (h.snoc (γ 0)) γ' i.castSucc)) *
            phiTrans d u bR.C.verts (histPrefix (h.snoc (γ 0)) γ' (Fin.last n))) := by ring
      _ = q_inf d u ((h.snoc (γ 0)).verts ∪ R'.C.verts) := by
          rw [hstep1]
          exact q_inf_rightWord_telescope hY hq_pos hq_trans n (h.snoc (γ 0)) γ' bR
      _ = q_inf d u (h.verts ∪ (rightWordEquiv hY (n + 1) (γ, bR)).C.verts) := by
          have hset : (h.snoc (γ 0)).verts ∪ R'.C.verts =
              (h.verts ∪ ((γ 0).C.verts ∪ R'.C.verts.image (· + (γ 0).y))).image (· + (-(γ 0).y)) := by
            ext z
            simp only [Hist.verts, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro (⟨w, hw1 | hw2, rfl⟩ | hzR)
              · exact ⟨w, Or.inl hw1, rfl⟩
              · exact ⟨w, Or.inr (Or.inl hw2), rfl⟩
              · exact ⟨z + (γ 0).y, Or.inr (Or.inr ⟨z, hzR, rfl⟩), by abel⟩
            · rintro ⟨w, hw1 | (hw2 | ⟨u, hu, rfl⟩), rfl⟩
              · exact Or.inl ⟨w, Or.inl hw1, rfl⟩
              · exact Or.inl ⟨w, Or.inr hw2, rfl⟩
              · exact Or.inr (by simpa [add_assoc] using hu)
          rw [hset, hq_trans]
          have hR_eq : rightWordEquiv hY (n + 1) (γ, bR) = rightClusterStepEquiv hY n (γ 0, R') := by
            simp [rightWordEquiv, consTupleEquiv_apply, γ', R']
          rw [hR_eq, rightClusterStepEquiv_C]
          rfl

lemma word_w_cluster_factorization {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) {u : ℝ × ℝ}
    (hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S)
    (hq_trans : ∀ (S : Finset (ZLat d)) (x : ZLat d), q_inf d u (S.image (· + x)) = q_inf d u S)
    (n : ℕ) (w : Word Y n) :
    let p := (wordClusterEquiv hY n w).1
    p.2 = wordDisp w ∧
    w_cluster d u p.1 p.2 =
      (a_cluster d u.1 w.1.C w.1.y * phiInit d u w.1) *
      (∏ i : Fin n,
        a_cluster d u.1 (w.2.1 i).C (w.2.1 i).y *
          phiTrans d u (w.2.1 i).C.verts (histPrefix (Hist.base w.1) w.2.1 i.castSucc)) *
      (a_cluster d u.1 w.2.2.C w.2.2.y *
        phiTrans d u w.2.2.C.verts (histPrefix (Hist.base w.1) w.2.1 (Fin.last n))) := by
  rcases w with ⟨bL, γ, bR⟩
  let R := rightWordEquiv hY n (γ, bR)
  have hw_eq : (wordClusterEquiv hY n (bL, γ, bR)).1 =
      (glueClusterAt bL.y bL.C R.C bL.y_mem R.zero_mem, R.y + bL.y) := by
    simp [wordClusterEquiv, topClusterEquiv_val, R]
  rcases rightWordEquiv_disp_and_a hY u.1 n γ bR with ⟨hR_disp, hR_a⟩
  have hdisp : R.y + bL.y = wordDisp (bL, γ, bR) := by
    unfold wordDisp
    rw [hR_disp]
    abel
  dsimp only
  rw [hw_eq]
  refine ⟨hdisp, ?_⟩
  have hprops := glueClusterAt_cone_props hY bL.y_mem R.zero_mem bL.verts_left R.verts_right
  have ha_top := a_cluster_glueClusterAt_mul u.1 bL.y bL.C R.C bL.y_mem R.zero_mem
    hprops.1 hprops.2.1 bL.zero_mem R.y R.y_mem
  have hq_top : q_inf d u (glueClusterAt bL.y bL.C R.C bL.y_mem R.zero_mem).verts =
      phiInit d u bL *
        ((∏ i : Fin n, phiTrans d u (γ i).C.verts (histPrefix (Hist.base bL) γ i.castSucc)) *
          phiTrans d u bR.C.verts (histPrefix (Hist.base bL) γ (Fin.last n))) := by
    rw [phiInit, q_inf_rightWord_telescope hY hq_pos hq_trans n (Hist.base bL) γ bR]
    have hset : (glueClusterAt bL.y bL.C R.C bL.y_mem R.zero_mem).verts =
        ((Hist.base bL).verts ∪ R.C.verts).image (· + bL.y) := by
      ext z
      simp only [glueClusterAt, shiftCluster, Hist.verts, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (hz1 | ⟨w, hw, rfl⟩)
        · exact ⟨z + (-bL.y), Or.inl ⟨z, hz1, rfl⟩, by abel⟩
        · exact ⟨w, Or.inr hw, rfl⟩
      · rintro ⟨w, ⟨u, hu, rfl⟩ | hw, rfl⟩
        · exact Or.inl (by simpa [add_assoc] using hu)
        · exact Or.inr ⟨w, hw, rfl⟩
    rw [hset, hq_trans]
  unfold w_cluster
  dsimp only
  rw [ha_top, hR_a, hq_top, Finset.prod_mul_distrib]
  ring

/-! ### Deletion Bound (eq. (3.17)) -/

private lemma card_nn_neighbors_le {d : ℕ} (V : Finset (ZLat d)) (z : ZLat d) :
    (V.filter (fun y => isNearestNeighbor z y)).card ≤ 2 * d := by
  let step : Fin d → ℤ → ZLat d := fun i s j => if j = i then z j + s else z j
  let neighSet : Finset (ZLat d) :=
    (Finset.univ : Finset (Fin d)).biUnion fun i => {step i 1, step i (-1)}
  have hcard : neighSet.card ≤ 2 * d := by
    calc neighSet.card
        ≤ ∑ i : Fin d, ({step i 1, step i (-1)} : Finset (ZLat d)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun i _ =>
          (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
      _ = 2 * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  refine (Finset.card_le_card fun y hy => ?_).trans hcard
  have hnn : isNearestNeighbor z y := (Finset.mem_filter.mp hy).2
  unfold isNearestNeighbor l1NormZ at hnn
  simp only [Pi.sub_apply] at hnn
  have hex : ∃ i : Fin d, (z i - y i).natAbs = 1 := by
    by_contra hnone
    push Not at hnone
    have hpos : ∃ i : Fin d, 0 < (z i - y i).natAbs := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin d, (z i - y i).natAbs = 0 :=
        Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
      rw [h0] at hnn; exact Nat.zero_ne_one hnn
    rcases hpos with ⟨i, hi⟩
    have hge2 : 2 ≤ (z i - y i).natAbs := by have := hnone i; omega
    have hle := Finset.single_le_sum (f := fun j : Fin d => (z j - y j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [hnn] at hle; omega
  rcases hex with ⟨i, hi⟩
  have hothers : ∀ j : Fin d, j ≠ i → y j = z j := by
    intro j hji
    have hsub2 : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin d => (z k - y k).natAbs)
      hsub2 (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hji.symm, hnn] at hle
    have hj0 : (z j - y j).natAbs = 0 := by omega
    have : z j - y j = 0 := Int.natAbs_eq_zero.mp hj0
    omega
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
  rcases Int.natAbs_eq (z i - y i) with h | h
  · rw [Finset.mem_insert, Finset.mem_singleton]; right
    funext j
    by_cases hj : j = i
    · subst hj; dsimp [step]; omega
    · simp [step, hj, hothers j hj]
  · rw [Finset.mem_insert]; left
    funext j
    by_cases hj : j = i
    · subst hj; dsimp [step]; omega
    · simp [step, hj, hothers j hj]

private lemma z_tilde_erase_bounds {d : ℕ} (V : Finset (ZLat d)) {z : ZLat d} (hz : z ∈ V)
    {β β_max h h_max : ℝ} (hβ : 0 ≤ β ∧ β ≤ β_max) (hh : 0 ≤ h ∧ h ≤ h_max) :
    let V' := V.erase z
    Z_tilde V' (β • nnAdj V') h ≤ Z_tilde V (β • nnAdj V) h ∧
    Z_tilde V (β • nnAdj V) h ≤
      Real.exp (2 * (d : ℝ) * β_max + h_max) * Z_tilde V' (β • nnAdj V') h := by
  classical
  intro V'
  let zV : V := ⟨z, hz⟩
  let emb : V' → V := fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩
  have hemb_ne : ∀ x : V', emb x ≠ zV := fun x h =>
    (Finset.ne_of_mem_erase x.2) (congrArg Subtype.val h)
  let splitEquiv : (V → Bool) ≃ (V' → Bool) × Bool :=
    { toFun := fun ω => (fun x => ω (emb x), ω zV)
      invFun := fun p v =>
        if hv : v.1 = z then p.2 else p.1 ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩
      left_inv := fun ω => by
        funext v
        dsimp
        split_ifs with hv
        · have : v = zV := Subtype.ext hv
          rw [this]
        · rfl
      right_inv := fun ⟨ω₁, b⟩ => by
        apply Prod.ext
        · funext x
          have hne : x.1 ≠ z := Finset.ne_of_mem_erase x.2
          simp [emb, hne]
        · simp [zV] }
  let A : (V' → Bool) → ℝ := fun ω₁ =>
    β * (∑ y : V', (if isNearestNeighbor z y.1 then (1 : ℝ) else 0) * isingSpin (ω₁ y)) + h
  have hboltz : ∀ (ω₁ : V' → Bool) (b : Bool),
      isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => h) (splitEquiv.symm (ω₁, b)) =
      isingBoltzmannWeight 1 (β • nnAdj V') (fun _ => h) ω₁ * Real.exp (A ω₁ * isingSpin b) := by
    intro ω₁ b
    let ω := splitEquiv.symm (ω₁, b)
    have hω_z : ω zV = b := by simp [ω, splitEquiv, zV]
    have hω_emb : ∀ x : V', ω (emb x) = ω₁ x := by
      intro x
      have hne : x.1 ≠ z := Finset.ne_of_mem_erase x.2
      simp [ω, splitEquiv, emb, hne]
    have hsum_V : ∀ f : V → ℝ, ∑ v : V, f v = f zV + ∑ x : V', f (emb x) := by
      intro f
      have huniv : (Finset.univ : Finset V) = insert zV (Finset.univ.image emb) := by
        ext v
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
        by_cases hv : v.1 = z
        · exact Or.inl (Subtype.ext hv)
        · exact Or.inr ⟨⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩, trivial, rfl⟩
      have hnot : zV ∉ (Finset.univ : Finset V').image emb := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact hemb_ne
      have hinj : Function.Injective emb := fun x₁ x₂ h =>
        Subtype.ext (congrArg (Subtype.val : V → _) h)
      rw [huniv, Finset.sum_insert hnot, Finset.sum_image (fun x _ y _ h => hinj h)]
    rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_add]
    congr 1
    rw [neg_one_mul, neg_one_mul, isingHamiltonian_def, isingHamiltonian_def]
    have hfield : ∑ v : V, h * isingSpin (ω v) =
        h * isingSpin b + ∑ x : V', h * isingSpin (ω₁ x) := by
      rw [hsum_V]; simp_rw [hω_z, hω_emb]
    have hcoup : ∑ u : V, ∑ v : V, (β • nnAdj V) u v * isingSpin (ω u) * isingSpin (ω v) =
        2 * isingSpin b *
          (β * ∑ y : V', (if isNearestNeighbor z y.1 then (1 : ℝ) else 0) * isingSpin (ω₁ y)) +
        ∑ x : V', ∑ y : V', (β • nnAdj V') x y * isingSpin (ω₁ x) * isingSpin (ω₁ y) := by
      rw [hsum_V]
      simp_rw [hsum_V]
      have hdiag : (β • nnAdj V) zV zV = 0 := by
        simp [nnAdj, isNearestNeighbor_irrefl]
      have hrow : ∑ y : V', (β • nnAdj V) zV (emb y) * isingSpin (ω zV) * isingSpin (ω (emb y)) =
          isingSpin b *
            (β * ∑ y : V', (if isNearestNeighbor z y.1 then (1 : ℝ) else 0) * isingSpin (ω₁ y)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hω_z, hω_emb, Matrix.smul_apply, nnAdj, smul_eq_mul, zV, emb]
        ring
      have hcol : ∑ x : V', (β • nnAdj V) (emb x) zV * isingSpin (ω (emb x)) * isingSpin (ω zV) =
          isingSpin b *
            (β * ∑ x : V', (if isNearestNeighbor z x.1 then (1 : ℝ) else 0) * isingSpin (ω₁ x)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hsym : isNearestNeighbor x.1 z ↔ isNearestNeighbor z x.1 :=
          ⟨isNearestNeighbor_symm, isNearestNeighbor_symm⟩
        simp only [hω_z, hω_emb, Matrix.smul_apply, nnAdj, smul_eq_mul, zV, emb, hsym]
        ring
      have hsub_mat : ∀ x y : V', (β • nnAdj V) (emb x) (emb y) = (β • nnAdj V') x y :=
        fun _ _ => rfl
      rw [hdiag, zero_mul, zero_mul, zero_add, hrow, Finset.sum_add_distrib, hcol]
      simp_rw [hω_emb, hsub_mat]
      ring
    rw [hcoup, hfield]
    dsimp [A]
    ring
  have hpart_eq : isingPartition 1 (β • nnAdj V) (fun _ => h) =
      2 * ∑ ω₁ : V' → Bool,
        isingBoltzmannWeight 1 (β • nnAdj V') (fun _ => h) ω₁ * Real.cosh (A ω₁) := by
    have hpi1 : isingPartition 1 (β • nnAdj V) (fun _ => h) =
        ∑ ω : V → Bool, isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => h) ω := by
      rw [isingPartition_def]
      exact congrArg (fun s => Finset.sum s _) (congrArg (@Finset.univ (V → Bool)) (Subsingleton.elim _ _))
    rw [hpi1, ← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    rw [Fintype.sum_bool, hboltz ω₁ true, hboltz ω₁ false]
    simp only [isingSpin_true, isingSpin_false, mul_one, mul_neg, Real.cosh_eq]
    ring
  have hpi2 : isingPartition 1 (β • nnAdj V') (fun _ => h) =
      ∑ ω₁ : V' → Bool, isingBoltzmannWeight 1 (β • nnAdj V') (fun _ => h) ω₁ := by
    rw [isingPartition_def]
    exact congrArg (fun s => Finset.sum s _) (congrArg (@Finset.univ (V' → Bool)) (Subsingleton.elim _ _))
  have hcard : V.card = V'.card + 1 := (Finset.card_erase_add_one hz).symm
  have hZt_eq : Z_tilde V (β • nnAdj V) h =
      (2 : ℝ)⁻¹ ^ V'.card *
        ∑ ω₁ : V' → Bool, isingBoltzmannWeight 1 (β • nnAdj V') (fun _ => h) ω₁ * Real.cosh (A ω₁) := by
    unfold Z_tilde
    rw [hcard, pow_succ, hpart_eq]
    ring
  have hZt'_eq : Z_tilde V' (β • nnAdj V') h =
      (2 : ℝ)⁻¹ ^ V'.card *
        ∑ ω₁ : V' → Bool, isingBoltzmannWeight 1 (β • nnAdj V') (fun _ => h) ω₁ := by
    unfold Z_tilde; rw [hpi2]
  have hA_bound : ∀ ω₁ : V' → Bool, Real.cosh (A ω₁) ≤ Real.exp (2 * (d : ℝ) * β_max + h_max) := by
    intro ω₁
    have hsum_abs : |∑ y : V', (if isNearestNeighbor z y.1 then (1 : ℝ) else 0) * isingSpin (ω₁ y)| ≤
        2 * (d : ℝ) := by
      calc |∑ y : V', (if isNearestNeighbor z y.1 then (1 : ℝ) else 0) * isingSpin (ω₁ y)|
          ≤ ∑ y : V', |(if isNearestNeighbor z y.1 then (1 : ℝ) else 0) * isingSpin (ω₁ y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : V', (if isNearestNeighbor z y.1 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [abs_mul, abs_isingSpin, mul_one]
            split_ifs <;> norm_num
        _ = ((V'.filter (fun y => isNearestNeighbor z y)).card : ℝ) := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_attach V']
            push_cast
            refine Finset.sum_congr rfl fun y _ => by split_ifs <;> norm_num
        _ ≤ 2 * (d : ℝ) := by exact_mod_cast card_nn_neighbors_le V' z
    have hA_abs : |A ω₁| ≤ 2 * (d : ℝ) * β_max + h_max := by
      dsimp [A]
      calc |β * (∑ y : V', (if isNearestNeighbor z y.1 then (1 : ℝ) else 0) * isingSpin (ω₁ y)) + h|
          ≤ |β * (∑ y : V', (if isNearestNeighbor z y.1 then (1 : ℝ) else 0) * isingSpin (ω₁ y))| + |h| :=
            abs_add_le _ _
        _ = β * |∑ y : V', (if isNearestNeighbor z y.1 then (1 : ℝ) else 0) * isingSpin (ω₁ y)| + h := by
            rw [abs_mul, abs_of_nonneg hβ.1, abs_of_nonneg hh.1]
        _ ≤ β_max * (2 * (d : ℝ)) + h_max :=
            add_le_add (mul_le_mul hβ.2 hsum_abs (abs_nonneg _) (by linarith)) hh.2
        _ = 2 * (d : ℝ) * β_max + h_max := by ring
    rw [Real.cosh_eq]
    have h1 : Real.exp (A ω₁) ≤ Real.exp (2 * (d : ℝ) * β_max + h_max) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans hA_abs)
    have h2 : Real.exp (-A ω₁) ≤ Real.exp (2 * (d : ℝ) * β_max + h_max) :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans hA_abs)
    linarith
  have hone_le_cosh : ∀ t : ℝ, 1 ≤ Real.cosh t := by
    intro t
    rw [Real.cosh_eq, Real.exp_neg]
    have hp : 0 < Real.exp t := Real.exp_pos t
    have hid : (Real.exp t + (Real.exp t)⁻¹) / 2 - 1 =
        (Real.exp t - 1) ^ 2 / (2 * Real.exp t) := by
      field_simp [hp.ne']; ring
    have : 0 ≤ (Real.exp t - 1) ^ 2 / (2 * Real.exp t) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have h2inv_nn : 0 ≤ (2 : ℝ)⁻¹ ^ V'.card := pow_nonneg (by norm_num) _
  rw [hZt_eq, hZt'_eq]
  constructor
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω₁ _ => ?_) h2inv_nn
    exact le_mul_of_one_le_right (isingBoltzmannWeight_pos _ _ _ _).le (hone_le_cosh _)
  · calc (2 : ℝ)⁻¹ ^ V'.card *
          ∑ ω₁ : V' → Bool, isingBoltzmannWeight 1 (β • nnAdj V') (fun _ => h) ω₁ * Real.cosh (A ω₁)
        ≤ (2 : ℝ)⁻¹ ^ V'.card *
          ∑ ω₁ : V' → Bool, isingBoltzmannWeight 1 (β • nnAdj V') (fun _ => h) ω₁ *
            Real.exp (2 * (d : ℝ) * β_max + h_max) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω₁ _ =>
            mul_le_mul_of_nonneg_left (hA_bound ω₁) (isingBoltzmannWeight_pos _ _ _ _).le) h2inv_nn
      _ = Real.exp (2 * (d : ℝ) * β_max + h_max) *
          ((2 : ℝ)⁻¹ ^ V'.card *
            ∑ ω₁ : V' → Bool, isingBoltzmannWeight 1 (β • nnAdj V') (fun _ => h) ω₁) := by
          rw [← Finset.sum_mul]; ring

private lemma q_graph_deletion_bounds {d : ℕ} (Λ U W : Finset (ZLat d))
    {u : ℝ × ℝ} {β_max h_max : ℝ}
    (hβ : 0 ≤ u.1 ∧ u.1 ≤ β_max) (hh : 0 ≤ u.2 ∧ u.2 ≤ h_max) :
    Real.exp (-2 * (2 * (d : ℝ) * β_max + h_max) * (W.card : ℝ)) ≤
      q_graph Λ u (U ∪ W) / q_graph Λ u U ∧
    q_graph Λ u (U ∪ W) / q_graph Λ u U ≤ 1 := by
  classical
  have hZ_pos : ∀ A : Finset (ZLat d), 0 < Z_tilde A (u.1 • nnAdj A) u.2 :=
    fun A => mul_pos (pow_pos (by norm_num) _) (isingPartition_pos _ _ _)
  have hq_pos : ∀ S : Finset (ZLat d), 0 < q_graph Λ u S :=
    fun S => sq_pos_of_pos (div_pos (hZ_pos _) (hZ_pos _))
  have hc_nn : 0 ≤ 2 * (d : ℝ) * β_max + h_max := by
    have : 0 ≤ β_max := hβ.1.trans hβ.2
    have : 0 ≤ h_max := hh.1.trans hh.2
    positivity
  induction W using Finset.induction_on with
  | empty =>
    simp [div_self (hq_pos U).ne']
  | @insert z W' hz ih =>
    have hstep : Real.exp (-2 * (2 * (d : ℝ) * β_max + h_max)) ≤
        q_graph Λ u (U ∪ insert z W') / q_graph Λ u (U ∪ W') ∧
        q_graph Λ u (U ∪ insert z W') / q_graph Λ u (U ∪ W') ≤ 1 := by
      have hratio : q_graph Λ u (U ∪ insert z W') / q_graph Λ u (U ∪ W') =
          (Z_tilde (Λ \ (U ∪ insert z W')) (u.1 • nnAdj (Λ \ (U ∪ insert z W'))) u.2 /
           Z_tilde (Λ \ (U ∪ W')) (u.1 • nnAdj (Λ \ (U ∪ W'))) u.2) ^ 2 := by
        unfold q_graph
        have hZΛ := (hZ_pos Λ).ne'
        have hZ1 := (hZ_pos (Λ \ (U ∪ W'))).ne'
        field_simp [hZΛ, hZ1]
      rw [hratio]
      let V₀ := Λ \ (U ∪ W')
      have hsdiff_eq : Λ \ (U ∪ insert z W') = V₀.erase z := by
        ext x
        simp only [V₀, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [hsdiff_eq]
      by_cases hzV : z ∈ V₀
      · rcases z_tilde_erase_bounds V₀ hzV hβ hh with ⟨hle, hge⟩
        have hpos₀ : 0 < Z_tilde V₀ (u.1 • nnAdj V₀) u.2 := hZ_pos V₀
        have hpos₁ : 0 < Z_tilde (V₀.erase z) (u.1 • nnAdj (V₀.erase z)) u.2 := hZ_pos (V₀.erase z)
        have hdiv_le1 : Z_tilde (V₀.erase z) (u.1 • nnAdj (V₀.erase z)) u.2 /
            Z_tilde V₀ (u.1 • nnAdj V₀) u.2 ≤ 1 := (div_le_one hpos₀).mpr hle
        have hdiv_low : Real.exp (-(2 * (d : ℝ) * β_max + h_max)) ≤
            Z_tilde (V₀.erase z) (u.1 • nnAdj (V₀.erase z)) u.2 /
            Z_tilde V₀ (u.1 • nnAdj V₀) u.2 := by
          rw [le_div_iff₀ hpos₀]
          calc Real.exp (-(2 * (d : ℝ) * β_max + h_max)) * Z_tilde V₀ (u.1 • nnAdj V₀) u.2
              ≤ Real.exp (-(2 * (d : ℝ) * β_max + h_max)) *
                  (Real.exp (2 * (d : ℝ) * β_max + h_max) *
                    Z_tilde (V₀.erase z) (u.1 • nnAdj (V₀.erase z)) u.2) :=
                mul_le_mul_of_nonneg_left hge (Real.exp_pos _).le
            _ = Z_tilde (V₀.erase z) (u.1 • nnAdj (V₀.erase z)) u.2 := by
                rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        constructor
        · have hexp_sq : Real.exp (-2 * (2 * (d : ℝ) * β_max + h_max)) =
              (Real.exp (-(2 * (d : ℝ) * β_max + h_max))) ^ 2 := by
            rw [sq, ← Real.exp_add]; ring_nf
          rw [hexp_sq]
          exact pow_le_pow_left₀ (Real.exp_pos _).le hdiv_low 2
        · calc (Z_tilde (V₀.erase z) (u.1 • nnAdj (V₀.erase z)) u.2 /
                Z_tilde V₀ (u.1 • nnAdj V₀) u.2) ^ 2
              ≤ 1 ^ 2 := pow_le_pow_left₀ (div_pos hpos₁ hpos₀).le hdiv_le1 2
            _ = 1 := one_pow 2
      · rw [Finset.erase_eq_of_notMem hzV, div_self (hZ_pos V₀).ne', one_pow]
        exact ⟨Real.exp_le_one_iff.mpr (by linarith), le_rfl⟩
    have hprod : q_graph Λ u (U ∪ insert z W') / q_graph Λ u U =
        (q_graph Λ u (U ∪ insert z W') / q_graph Λ u (U ∪ W')) *
        (q_graph Λ u (U ∪ W') / q_graph Λ u U) := by
      have hne := (hq_pos (U ∪ W')).ne'
      field_simp [hne]
    rw [hprod, Finset.card_insert_of_notMem hz]
    push_cast
    constructor
    · have hexp_add : -2 * (2 * (d : ℝ) * β_max + h_max) * ((W'.card : ℝ) + 1) =
          (-2 * (2 * (d : ℝ) * β_max + h_max)) +
          (-2 * (2 * (d : ℝ) * β_max + h_max) * (W'.card : ℝ)) := by ring
      rw [hexp_add, Real.exp_add]
      exact mul_le_mul hstep.1 ih.1 (Real.exp_pos _).le
        (div_pos (hq_pos _) (hq_pos _)).le
    · calc (q_graph Λ u (U ∪ insert z W') / q_graph Λ u (U ∪ W')) *
            (q_graph Λ u (U ∪ W') / q_graph Λ u U)
          ≤ 1 * 1 := mul_le_mul hstep.2 ih.2 (div_pos (hq_pos _) (hq_pos _)).le zero_le_one
        _ = 1 := mul_one 1

lemma q_inf_deletion_bounds {d : ℕ} (U W : Finset (ZLat d))
    {u : ℝ × ℝ} {β_max h_max : ℝ}
    (hβ : 0 ≤ u.1 ∧ u.1 ≤ β_max) (hh : 0 ≤ u.2 ∧ u.2 ≤ h_max)
    (htend_UW : Tendsto (fun n : ℕ => q_graph (box d n) u (U ∪ W)) atTop (nhds (q_inf d u (U ∪ W))))
    (htend_U : Tendsto (fun n : ℕ => q_graph (box d n) u U) atTop (nhds (q_inf d u U)))
    (hqU_pos : 0 < q_inf d u U) :
    Real.exp (-2 * (2 * (d : ℝ) * β_max + h_max) * (W.card : ℝ)) ≤
      q_inf d u (U ∪ W) / q_inf d u U ∧
    q_inf d u (U ∪ W) / q_inf d u U ≤ 1 := by
  have htend_div : Tendsto (fun n : ℕ => q_graph (box d n) u (U ∪ W) / q_graph (box d n) u U)
      atTop (nhds (q_inf d u (U ∪ W) / q_inf d u U)) :=
    htend_UW.div htend_U hqU_pos.ne'
  exact ⟨ge_of_tendsto' htend_div fun n => (q_graph_deletion_bounds (box d n) U W hβ hh).1,
    le_of_tendsto' htend_div fun n => (q_graph_deletion_bounds (box d n) U W hβ hh).2⟩

lemma q_inf_singleton_zero_ge {d : ℕ}
    {u : ℝ × ℝ} {β_max h_max : ℝ}
    (hβ : 0 ≤ u.1 ∧ u.1 ≤ β_max) (hh : 0 ≤ u.2 ∧ u.2 ≤ h_max)
    (htend_0 : Tendsto (fun n : ℕ => q_graph (box d n) u {(0 : ZLat d)}) atTop
      (nhds (q_inf d u {(0 : ZLat d)}))) :
    Real.exp (-2 * (2 * (d : ℝ) * β_max + h_max)) ≤ q_inf d u {(0 : ZLat d)} ∧
    q_inf d u {(0 : ZLat d)} ≤ 1 := by
  have hq_empty : ∀ n : ℕ, q_graph (box d n) u ∅ = 1 := by
    intro n
    unfold q_graph
    have hZ : 0 < Z_tilde (box d n) (u.1 • nnAdj (box d n)) u.2 :=
      mul_pos (pow_pos (by norm_num) _) (isingPartition_pos _ _ _)
    rw [Finset.sdiff_empty, div_self hZ.ne', one_pow]
  have heq : (fun n : ℕ => q_graph (box d n) u {(0 : ZLat d)}) =
      fun n : ℕ => q_graph (box d n) u (∅ ∪ {(0 : ZLat d)}) / q_graph (box d n) u ∅ := by
    funext n; rw [Finset.empty_union, hq_empty n, div_one]
  rw [heq] at htend_0
  constructor
  · have hlow := ge_of_tendsto' htend_0 fun n =>
      (q_graph_deletion_bounds (box d n) ∅ {(0 : ZLat d)} hβ hh).1
    simpa using hlow
  · exact le_of_tendsto' htend_0 fun n =>
      (q_graph_deletion_bounds (box d n) ∅ {(0 : ZLat d)} hβ hh).2

/-! ### Uniform Exponential Forgetting (H2, eq. (3.18)) and Bounded History Ratios (eq. (3.19)) -/

private lemma abs_one_sub_exp_le_two_abs {r : ℝ} (hr : |r| ≤ 1 / 2) :
    |1 - Real.exp r| ≤ 2 * |r| := by
  rcases le_or_gt 0 r with hr0 | hr0
  · have hr_half : r ≤ 1 / 2 := (le_abs_self r).trans hr
    have hexp_ge1 : 1 ≤ Real.exp r := Real.one_le_exp hr0
    rw [abs_of_nonpos (by linarith), neg_sub, abs_of_nonneg hr0]
    have hinv : 1 - r ≤ Real.exp (-r) := by linarith [Real.add_one_le_exp (-r)]
    have hpos1r : 0 < 1 - r := by linarith
    have hexp_le : Real.exp r ≤ (1 - r)⁻¹ := by
      rw [Real.exp_neg] at hinv
      exact (le_inv_comm₀ hpos1r (Real.exp_pos r)).mp hinv
    have h1 : (1 - r)⁻¹ - 1 ≤ 2 * r := by
      rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hpos1r]
      nlinarith
    linarith
  · have hr_neg : -1 / 2 ≤ r := by linarith [neg_le_abs r]
    have hexp_le1 : Real.exp r ≤ 1 := Real.exp_le_one_iff.mpr hr0.le
    rw [abs_of_nonneg (by linarith), abs_of_neg hr0]
    have hlow : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    linarith

private lemma eventually_subset_box {d : ℕ} (A : Finset (ZLat d)) :
    ∀ᶠ n : ℕ in atTop, A ⊆ box d n := by
  rw [Filter.eventually_atTop]
  refine ⟨A.sup l1NormZ, fun n hn x hx => ?_⟩
  have hxl1 : l1NormZ x ≤ n := (Finset.le_sup hx).trans hn
  unfold box
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hi : (x i).natAbs ≤ n :=
    (Finset.single_le_sum (f := fun j : Fin d => (x j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hxl1
  have habs : |x i| ≤ (n : ℤ) := by
    have : ((x i).natAbs : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hi
    rwa [Int.natCast_natAbs] at this
  exact abs_le.mp habs

private lemma q_graph_sdiff_ratio {d : ℕ} (V S_base P T : Finset (ZLat d)) (u : ℝ × ℝ)
    (h0_base : (0 : ZLat d) ∈ S_base) :
    q_graph (V \ S_base) u (P ∪ (T \ {0})) /
      (q_graph (V \ S_base) u P * q_graph (V \ S_base) u (T \ {0})) =
    (q_graph V u ((S_base ∪ P) ∪ T) / q_graph V u (S_base ∪ P)) /
      (q_graph V u (S_base ∪ T) / q_graph V u S_base) := by
  have hZ_pos : ∀ A : Finset (ZLat d), 0 < Z_tilde A (u.1 • nnAdj A) u.2 :=
    fun A => mul_pos (pow_pos (by norm_num) _) (isingPartition_pos _ _ _)
  have hs1 : (V \ S_base) \ P = V \ (S_base ∪ P) := by
    ext x; simp [Finset.mem_sdiff, Finset.mem_union]; tauto
  have hs2 : (V \ S_base) \ (T \ {0}) = V \ (S_base ∪ T) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro ⟨⟨hxV, hnotB⟩, hnotT⟩
      refine ⟨hxV, fun h => ?_⟩
      rcases h with hB | hT
      · exact hnotB hB
      · by_cases hx0 : x = 0
        · exact hnotB (hx0 ▸ h0_base)
        · exact hnotT ⟨hT, hx0⟩
    · rintro ⟨hxV, hnot⟩
      push Not at hnot
      exact ⟨⟨hxV, hnot.1⟩, fun h => hnot.2 h.1⟩
  have hs3 : (V \ S_base) \ (P ∪ (T \ {0})) = V \ ((S_base ∪ P) ∪ T) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxV, hnotB⟩, hnotPT⟩
      push Not at hnotPT
      refine ⟨hxV, fun h => ?_⟩
      rcases h with (hB | hP) | hT
      · exact hnotB hB
      · exact hnotPT.1 hP
      · by_cases hx0 : x = 0
        · exact hnotB (hx0 ▸ h0_base)
        · exact hx0 (hnotPT.2 hT)
    · rintro ⟨hxV, hnot⟩
      push Not at hnot
      exact ⟨⟨hxV, hnot.1.1⟩, fun h => h.elim hnot.1.2 fun hT => hnot.2 hT.1⟩
  unfold q_graph
  rw [hs1, hs2, hs3]
  have hZV := (hZ_pos V).ne'
  have hZB := (hZ_pos (V \ S_base)).ne'
  have hZBP := (hZ_pos (V \ (S_base ∪ P))).ne'
  have hZBT := (hZ_pos (V \ (S_base ∪ T))).ne'
  field_simp [hZV, hZB, hZBP, hZBT]

private lemma cone_past_future_l1_sep {d : ℕ} (hd : 2 ≤ d)
    {ξ₀ : RVec d} (hξ₀_ne : ξ₀ ≠ 0)
    {Y : Set (RVec d)} (hY : IsGoodCone ξ₀ Y)
    {c_cone : ℝ} (hc_cone : 0 < c_cone)
    (hY_dot : ∀ y ∈ Y, c_cone * l2NormR y ≤ dotR ξ₀ y) :
    ∃ c₄ : ℝ, 0 < c₄ ∧
      ∀ (p : Hist Y) (suf : List (AIrr Y)) (z y : ZLat d),
        z ∈ p.verts.image (· + (-sufDisp suf)) →
        zToR y ∈ Y →
        c₄ * ((suf.length : ℝ) + (l1NormZ z : ℝ) + (l1NormZ y : ℝ)) ≤ (l1NormZ (z - y) : ℝ) := by
  let c₄ : ℝ := c_cone / (2 * l2NormR ξ₀ * Real.sqrt (d : ℝ))
  have hξ_pos : 0 < l2NormR ξ₀ := l2NormR_pos_of_ne_zero hξ₀_ne
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := lt_of_lt_of_le one_pos hsqrt_ge1
  have hc₄_pos : 0 < c₄ := div_pos hc_cone (mul_pos (mul_pos (by norm_num) hξ_pos) hsqrt_pos)
  refine ⟨c₄, hc₄_pos, fun p suf z y hz hyY => ?_⟩
  rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
  have hw_dot : (c_cone / 2) * l2NormR (zToR w) ≤ dotR ξ₀ (-zToR w) := by
    rcases p.verts_left_cone hY w hw with rfl | hwL
    · simp [zToR_zero, l2NormR_zero, dotR_zero_right]
    · have := hY_dot (-zToR w) hwL
      have hnn := l2NormR_nonneg (zToR w)
      rw [l2NormR_neg] at this
      nlinarith
  have hsuf_dot : ∀ L : List (AIrr Y),
      (c_cone / 2) * ((L.length : ℝ) + l2NormR (zToR (sufDisp L))) ≤
        dotR ξ₀ (zToR (sufDisp L)) := by
    intro L
    induction L with
    | nil => simp [sufDisp, zToR_zero, l2NormR_zero, dotR_zero_right]
    | cons γ rest ih =>
      dsimp [sufDisp]
      rw [zToR_add, dotR_add_right]
      have hγ_ne : γ.y ≠ 0 := fun h0 => hY.zero_not_mem (by rw [← zToR_zero, ← h0]; exact γ.y_cone)
      have hγ_ge1 : (1 : ℝ) ≤ l2NormR (zToR γ.y) := one_le_l2NormR_zToR hγ_ne
      have hγ_dot : c_cone * l2NormR (zToR γ.y) ≤ dotR ξ₀ (zToR γ.y) := hY_dot _ γ.y_cone
      have htri : l2NormR (zToR γ.y + zToR (sufDisp rest)) ≤
          l2NormR (zToR γ.y) + l2NormR (zToR (sufDisp rest)) := l2NormR_add_le _ _
      push_cast
      nlinarith
  have hy_dot : (c_cone / 2) * l2NormR (zToR y) ≤ dotR ξ₀ (zToR y) := by
    have := hY_dot (zToR y) hyY
    nlinarith [l2NormR_nonneg (zToR y)]
  have hz_norm : l2NormR (zToR (w + (-sufDisp suf))) ≤
      l2NormR (zToR w) + l2NormR (zToR (sufDisp suf)) := by
    rw [zToR_add, zToR_neg]
    exact (l2NormR_add_le _ _).trans_eq (by rw [l2NormR_neg])
  have htot_dot : (c_cone / 2) *
      ((suf.length : ℝ) + l2NormR (zToR (w + (-sufDisp suf))) + l2NormR (zToR y)) ≤
      dotR ξ₀ (zToR (y - (w + (-sufDisp suf)))) := by
    have hsplit : zToR (y - (w + (-sufDisp suf))) =
        zToR y + (-zToR w) + zToR (sufDisp suf) := by
      rw [zToR_sub, zToR_add, zToR_neg]; abel
    rw [hsplit, dotR_add_right, dotR_add_right]
    have hs := hsuf_dot suf
    nlinarith
  have hcs : dotR ξ₀ (zToR (y - (w + (-sufDisp suf)))) ≤
      l2NormR ξ₀ * (l1NormZ ((w + (-sufDisp suf)) - y) : ℝ) := by
    have h1 : dotR ξ₀ (zToR (y - (w + (-sufDisp suf)))) ≤
        l2NormR ξ₀ * l2NormR (zToR (y - (w + (-sufDisp suf)))) :=
      (le_abs_self _).trans (abs_dotR_le _ _)
    have h2 : l2NormR (zToR (y - (w + (-sufDisp suf)))) ≤
        (l1NormZ ((w + (-sufDisp suf)) - y) : ℝ) := by
      have hneg : zToR (y - (w + (-sufDisp suf))) = -zToR ((w + (-sufDisp suf)) - y) := by
        rw [zToR_sub, zToR_sub]; abel
      rw [hneg, l2NormR_neg, l1NormZ_eq_l1NormR]
      exact l2NormR_le_l1NormR _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hξ_pos.le)
  have hl1_z : (l1NormZ (w + (-sufDisp suf)) : ℝ) / Real.sqrt (d : ℝ) ≤
      l2NormR (zToR (w + (-sufDisp suf))) := by
    rw [div_le_iff₀ hsqrt_pos, l1NormZ_eq_l1NormR, mul_comm]
    exact l1NormR_le_sqrt_mul_l2NormR _
  have hl1_y : (l1NormZ y : ℝ) / Real.sqrt (d : ℝ) ≤ l2NormR (zToR y) := by
    rw [div_le_iff₀ hsqrt_pos, l1NormZ_eq_l1NormR, mul_comm]
    exact l1NormR_le_sqrt_mul_l2NormR _
  have hm_div : ((suf.length : ℝ) / Real.sqrt (d : ℝ)) ≤ (suf.length : ℝ) :=
    div_le_self (Nat.cast_nonneg _) hsqrt_ge1
  have hlow_div : (c_cone / (2 * Real.sqrt (d : ℝ))) *
      ((suf.length : ℝ) + (l1NormZ (w + (-sufDisp suf)) : ℝ) + (l1NormZ y : ℝ)) ≤
      l2NormR ξ₀ * (l1NormZ ((w + (-sufDisp suf)) - y) : ℝ) := by
    have hsum_div : ((suf.length : ℝ) + (l1NormZ (w + (-sufDisp suf)) : ℝ) + (l1NormZ y : ℝ)) /
        Real.sqrt (d : ℝ) ≤
        (suf.length : ℝ) + l2NormR (zToR (w + (-sufDisp suf))) + l2NormR (zToR y) := by
      rw [add_div, add_div]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_div (half_pos hc_cone).le
    have hrew : (c_cone / 2) *
        (((suf.length : ℝ) + (l1NormZ (w + (-sufDisp suf)) : ℝ) + (l1NormZ y : ℝ)) /
          Real.sqrt (d : ℝ)) =
        (c_cone / (2 * Real.sqrt (d : ℝ))) *
        ((suf.length : ℝ) + (l1NormZ (w + (-sufDisp suf)) : ℝ) + (l1NormZ y : ℝ)) := by ring
    rw [hrew] at hmul
    exact hmul.trans (htot_dot.trans hcs)
  have hden_pos : 0 < 2 * l2NormR ξ₀ * Real.sqrt (d : ℝ) := by positivity
  dsimp [c₄]
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hmul_den := mul_le_mul_of_nonneg_right hlow_div (mul_pos (by norm_num : (0 : ℝ) < 2) hsqrt_pos).le
  have hcancel : (c_cone / (2 * Real.sqrt (d : ℝ))) *
      ((suf.length : ℝ) + (l1NormZ (w + (-sufDisp suf)) : ℝ) + (l1NormZ y : ℝ)) *
      (2 * Real.sqrt (d : ℝ)) =
      c_cone * ((suf.length : ℝ) + (l1NormZ (w + (-sufDisp suf)) : ℝ) + (l1NormZ y : ℝ)) := by
    field_simp [hsqrt_pos.ne']
  rw [hcancel] at hmul_den
  linarith

lemma section2_4_forgetting_and_bounded_ratio {d : ℕ} (hd : 2 ≤ d)
    (ext : ExternalIsingInputs d)
    {β_min β_max h_min h_max : ℝ}
    (hβ0 : 0 < β_min) (hβ : β_min ≤ β_max) (hh0 : 0 < h_min) (hh : h_min ≤ h_max)
    {ξ₀ : RVec d} (hξ₀_ne : ξ₀ ≠ 0)
    {Y : Set (RVec d)} (hY : IsGoodCone ξ₀ Y)
    {c_cone : ℝ} (hc_cone : 0 < c_cone)
    (hY_dot : ∀ y ∈ Y, c_cone * l2NormR y ≤ dotR ξ₀ y) :
    let Q : Set (ℝ × ℝ) := {u | β_min ≤ u.1 ∧ u.1 ≤ β_max ∧ h_min ≤ u.2 ∧ u.2 ≤ h_max}
    ∃ (L₀ : ℕ) (c_H2 b₀ : ℝ),
      1 ≤ L₀ ∧ 0 < c_H2 ∧ 0 < b₀ ∧ b₀ < 1 ∧
      -- (H2) Uniform exponential forgetting (eq. (3.18))
      (∀ u ∈ Q, ∀ (S_piece : Finset (ZLat d)),
        (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
        ∀ (p₁ p₂ : Hist Y) (suf : List (AIrr Y)), L₀ ≤ suf.length →
          |1 - phiTrans d u S_piece (p₂.appendList suf) /
               phiTrans d u S_piece (p₁.appendList suf)| ≤
            Real.exp (-c_H2 * (suf.length : ℝ))) ∧
      -- Uniform bounded history ratio (eq. (3.19))
      (∀ u ∈ Q, ∀ (S_piece : Finset (ZLat d)),
        (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
        ∀ h : Hist Y,
          b₀ * phiTrans d u S_piece (Hist.base (emptyBL Y)) ≤ phiTrans d u S_piece h ∧
          phiTrans d u S_piece h ≤ b₀⁻¹ * phiTrans d u S_piece (Hist.base (emptyBL Y)) ∧
          ∀ h' : Hist Y, b₀ ^ 2 * phiTrans d u S_piece h ≤ phiTrans d u S_piece h') := by
  intro Q
  obtain ⟨_, _, hq_props, _, _⟩ := lemma_3_2_cluster_comparison hd ext hβ0 hβ hh0 hh
  obtain ⟨c₄, hc₄_pos, hsep⟩ := cone_past_future_l1_sep hd hξ₀_ne hY hc_cone hY_dot
  let a : ℝ := Real.log (Real.cosh h_min)
  have ha_pos : 0 < a := by
    have hgt1 : 1 < Real.cosh h_min := by
      rw [Real.cosh_eq, Real.exp_neg]
      have hp : 0 < Real.exp h_min := Real.exp_pos h_min
      have hexp1 : 1 < Real.exp h_min := Real.one_lt_exp_iff.mpr hh0
      have hid : (Real.exp h_min + (Real.exp h_min)⁻¹) / 2 - 1 =
          (Real.exp h_min - 1) ^ 2 / (2 * Real.exp h_min) := by
        field_simp [hp.ne']; ring
      have : 0 < (Real.exp h_min - 1) ^ 2 / (2 * Real.exp h_min) :=
        div_pos (sq_pos_of_pos (by linarith)) (by positivity)
      linarith
    exact Real.log_pos hgt1
  let C_int : ℝ := 8 * (d : ℝ) ^ 2 * β_max ^ 2 * (1 + Real.exp a) ^ 2
  have hC_int_nn : 0 ≤ C_int := by positivity
  have hac₄_pos : 0 < a * c₄ := mul_pos ha_pos hc₄_pos
  have hsum_l1 : Summable (fun z : ZLat d => Real.exp (-(a * c₄) * (l1NormZ z : ℝ))) :=
    summable_exp_neg_l1NormZ hac₄_pos
  let K_sum : ℝ := ∑' z : ZLat d, Real.exp (-(a * c₄) * (l1NormZ z : ℝ))
  have hK_sum_nn : 0 ≤ K_sum := tsum_nonneg fun _ => (Real.exp_pos _).le
  -- Core limit comparison lemma: if S_base ⊂ {0} ∪ (-Y), 0 ∈ S_base, P ⊂ -Y, P ∩ S_base = ∅,
  -- S_piece ⊂ {0} ∪ Y, 0 ∈ S_piece, and ∀ z ∈ P, ∀ y ∈ S_piece \ {0}, 1 < l1NormZ (z - y),
  -- then |log ((q_inf (S_base ∪ P ∪ S_piece) / q_inf (S_base ∪ P)) / (q_inf (S_base ∪ S_piece) / q_inf S_base))|
  -- ≤ C_int * ∑ z ∈ P, ∑ y ∈ S_piece \ {0}, exp(-a * l1NormZ (z - y)).
  have hinterp_inf : ∀ {u : ℝ × ℝ}, u ∈ Q →
      ∀ (S_base P S_piece : Finset (ZLat d)),
        (0 : ZLat d) ∈ S_base →
        (∀ z ∈ S_base, z = 0 ∨ -zToR z ∈ Y) →
        Disjoint P S_base →
        (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
        (∀ z ∈ P, ∀ y ∈ S_piece \ {0}, 1 < l1NormZ (z - y)) →
        |Real.log
          ((q_inf d u ((S_base ∪ P) ∪ S_piece) / q_inf d u (S_base ∪ P)) /
           (q_inf d u (S_base ∪ S_piece) / q_inf d u S_base))| ≤
          C_int * ∑ z ∈ P, ∑ y ∈ S_piece \ {0}, Real.exp (-a * (l1NormZ (z - y) : ℝ)) := by
    intro u huQ S_base P S_piece h0B hB_cone hdisjPB hSp_cone hdist
    let T := S_piece \ {(0 : ZLat d)}
    have hdisjTB : Disjoint T S_base := by
      refine Finset.disjoint_left.mpr fun y hyT hyB => ?_
      rcases Finset.mem_sdiff.mp hyT with ⟨hyS, hy0⟩
      have hy_ne0 : y ≠ 0 := Finset.mem_singleton.not.mp hy0
      have hyY : zToR y ∈ Y := (hSp_cone y hyS).resolve_left hy_ne0
      rcases hB_cone y hyB with rfl | hyL
      · exact hy_ne0 rfl
      · exact hY.neg_not_mem hyY hyL
    have hev_box := eventually_subset_box (S_base ∪ P ∪ S_piece)
    have ht1 := (hq_props ((S_base ∪ P) ∪ S_piece) u huQ).1
    have ht2 := (hq_props (S_base ∪ P) u huQ).1
    have ht3 := (hq_props (S_base ∪ S_piece) u huQ).1
    have ht4 := (hq_props S_base u huQ).1
    have hp1 := (hq_props ((S_base ∪ P) ∪ S_piece) u huQ).2.1
    have hp2 := (hq_props (S_base ∪ P) u huQ).2.1
    have hp3 := (hq_props (S_base ∪ S_piece) u huQ).2.1
    have hp4 := (hq_props S_base u huQ).2.1
    have hlim_ratio : Tendsto (fun n : ℕ =>
        |Real.log
          ((q_graph (box d n) u ((S_base ∪ P) ∪ S_piece) / q_graph (box d n) u (S_base ∪ P)) /
           (q_graph (box d n) u (S_base ∪ S_piece) / q_graph (box d n) u S_base))|)
        atTop
        (nhds |Real.log
          ((q_inf d u ((S_base ∪ P) ∪ S_piece) / q_inf d u (S_base ∪ P)) /
           (q_inf d u (S_base ∪ S_piece) / q_inf d u S_base))|) :=
      (((ht1.div ht2 hp2.ne').div (ht3.div ht4 hp4.ne')
        (div_pos hp3 hp4).ne').log (div_pos (div_pos hp1 hp2) (div_pos hp3 hp4)).ne').abs
    refine le_of_tendsto hlim_ratio (hev_box.mono fun n hn => ?_)
    rw [← q_graph_sdiff_ratio (box d n) S_base P S_piece u h0B]
    have hP_sub : P ⊆ box d n \ S_base := fun z hz =>
      Finset.mem_sdiff.mpr ⟨hn (Finset.mem_union_left _ (Finset.mem_union_right _ hz)),
        Finset.disjoint_left.mp hdisjPB hz⟩
    have hT_sub : T ⊆ box d n \ S_base := fun y hy =>
      Finset.mem_sdiff.mpr ⟨hn (Finset.mem_union_right _ (Finset.mem_sdiff.mp hy).1),
        Finset.disjoint_left.mp hdisjTB hy⟩
    exact (lemma_3_1_spin_interpolation ext hβ0 hβ hh0 hh (box d n \ S_base)
      ⟨huQ.1, huQ.2.1⟩ ⟨huQ.2.2.1, huQ.2.2.2⟩).2.2.2 P T hP_sub hT_sub hdist
  -- Bound finite double sum ∑_{z ∈ P, y ∈ T} e^{-a c₄ (m + |z|₁ + |y|₁)} ≤ K_sum^2 * e^{-a c₄ m}
  have hfin_sum_le : ∀ (P T : Finset (ZLat d)),
      (∑ z ∈ P, Real.exp (-(a * c₄) * (l1NormZ z : ℝ))) ≤ K_sum ∧
      (∑ y ∈ T, Real.exp (-(a * c₄) * (l1NormZ y : ℝ))) ≤ K_sum :=
    fun P T =>
      ⟨hsum_l1.sum_le_tsum P (fun _ _ => (Real.exp_pos _).le),
       hsum_l1.sum_le_tsum T (fun _ _ => (Real.exp_pos _).le)⟩
  -- Choose L₀ and c_H2 := a * c₄ / 2
  let c_H2 : ℝ := a * c₄ / 2
  have hc_H2_pos : 0 < c_H2 := half_pos hac₄_pos
  let M_H2 : ℝ := 4 * C_int * K_sum ^ 2 + 1
  have hM_H2_pos : 0 < M_H2 := by positivity
  let L₀ : ℕ := max 1 (max (⌊1 / c₄⌋₊ + 1) ⌈Real.log (2 * M_H2) / c_H2⌉₊)
  have hL₀_ge1 : 1 ≤ L₀ := le_max_left _ _
  have hL₀_c4 : 1 < c₄ * (L₀ : ℝ) := by
    have hgt : 1 / c₄ < (L₀ : ℝ) := by
      have h1 : ⌊1 / c₄⌋₊ + 1 ≤ L₀ := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : 1 / c₄ < ((⌊1 / c₄⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one _
      exact lt_of_lt_of_le h2 (by exact_mod_cast h1)
    rwa [div_lt_iff₀ hc₄_pos, mul_comm] at hgt
  have hL₀_exp : M_H2 * Real.exp (-c_H2 * (L₀ : ℝ)) ≤ 1 / 2 := by
    have hge : Real.log (2 * M_H2) / c_H2 ≤ (L₀ : ℝ) := by
      have h1 : ⌈Real.log (2 * M_H2) / c_H2⌉₊ ≤ L₀ := (le_max_right _ _).trans (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hlog_le : Real.log (2 * M_H2) ≤ c_H2 * (L₀ : ℝ) := by
      rwa [div_le_iff₀' hc_H2_pos] at hge
    have hexp_le : Real.exp (-c_H2 * (L₀ : ℝ)) ≤ (2 * M_H2)⁻¹ := by
      rw [← Real.exp_log (mul_pos (by norm_num) hM_H2_pos), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc M_H2 * Real.exp (-c_H2 * (L₀ : ℝ))
        ≤ M_H2 * (2 * M_H2)⁻¹ := mul_le_mul_of_nonneg_left hexp_le hM_H2_pos.le
      _ = 1 / 2 := by field_simp [hM_H2_pos.ne']
  -- Proof of (H2)
  have hH2 : ∀ u ∈ Q, ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (p₁ p₂ : Hist Y) (suf : List (AIrr Y)), L₀ ≤ suf.length →
        |1 - phiTrans d u S_piece (p₂.appendList suf) /
             phiTrans d u S_piece (p₁.appendList suf)| ≤
          Real.exp (-c_H2 * (suf.length : ℝ)) := by
    intro u huQ S_piece h0S hS_cone p₁ p₂ suf hm_ge
    let h_suf := (Hist.base (emptyBL Y)).appendList suf
    have hsingle : ∀ p : Hist Y,
        |Real.log (phiTrans d u S_piece (p.appendList suf) / phiTrans d u S_piece h_suf)| ≤
          C_int * K_sum ^ 2 * Real.exp (-(a * c₄) * (suf.length : ℝ)) := by
      intro p
      let P := (p.verts.image (· + (-sufDisp suf))) \ h_suf.verts
      have hdecomp : (p.appendList suf).verts = h_suf.verts ∪ P := by
        rw [Hist.appendList_verts_decomp p suf]
        ext z; simp only [P, h_suf, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hphi_eq : phiTrans d u S_piece (p.appendList suf) / phiTrans d u S_piece h_suf =
          (q_inf d u ((h_suf.verts ∪ P) ∪ S_piece) / q_inf d u (h_suf.verts ∪ P)) /
          (q_inf d u (h_suf.verts ∪ S_piece) / q_inf d u h_suf.verts) := by
        unfold phiTrans; rw [hdecomp]
      rw [hphi_eq]
      have hdist : ∀ z ∈ P, ∀ y ∈ S_piece \ {0}, 1 < l1NormZ (z - y) := by
        intro z hz y hy
        have hz_im : z ∈ p.verts.image (· + (-sufDisp suf)) := (Finset.mem_sdiff.mp hz).1
        rcases Finset.mem_sdiff.mp hy with ⟨hyS, hy0⟩
        have hyY : zToR y ∈ Y := (hS_cone y hyS).resolve_left (Finset.mem_singleton.not.mp hy0)
        have h1 := hsep p suf z y hz_im hyY
        have hm_real : (L₀ : ℝ) ≤ (suf.length : ℝ) := by exact_mod_cast hm_ge
        have hgt : 1 < (l1NormZ (z - y) : ℝ) := by
          have hnnz : (0 : ℝ) ≤ (l1NormZ z : ℝ) := Nat.cast_nonneg _
          have hnny : (0 : ℝ) ≤ (l1NormZ y : ℝ) := Nat.cast_nonneg _
          have : c₄ * (L₀ : ℝ) ≤ c₄ * ((suf.length : ℝ) + (l1NormZ z : ℝ) + (l1NormZ y : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc₄_pos.le
          linarith
        exact_mod_cast hgt
      have hlog_le := hinterp_inf huQ h_suf.verts P S_piece h_suf.zero_mem_verts
        (h_suf.verts_left_cone hY) Finset.sdiff_disjoint hS_cone hdist
      refine hlog_le.trans ?_
      have hsum_sep : ∑ z ∈ P, ∑ y ∈ S_piece \ {0}, Real.exp (-a * (l1NormZ (z - y) : ℝ)) ≤
          Real.exp (-(a * c₄) * (suf.length : ℝ)) *
            (∑ z ∈ P, Real.exp (-(a * c₄) * (l1NormZ z : ℝ))) *
            (∑ y ∈ S_piece \ {0}, Real.exp (-(a * c₄) * (l1NormZ y : ℝ))) := by
        calc ∑ z ∈ P, ∑ y ∈ S_piece \ {0}, Real.exp (-a * (l1NormZ (z - y) : ℝ))
            ≤ ∑ z ∈ P, ∑ y ∈ S_piece \ {0},
                Real.exp (-(a * c₄) * (suf.length : ℝ)) *
                  Real.exp (-(a * c₄) * (l1NormZ z : ℝ)) *
                  Real.exp (-(a * c₄) * (l1NormZ y : ℝ)) := by
              refine Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun y hy => ?_
              have hz_im : z ∈ p.verts.image (· + (-sufDisp suf)) := (Finset.mem_sdiff.mp hz).1
              rcases Finset.mem_sdiff.mp hy with ⟨hyS, hy0⟩
              have hyY : zToR y ∈ Y := (hS_cone y hyS).resolve_left (Finset.mem_singleton.not.mp hy0)
              have h1 := hsep p suf z y hz_im hyY
              rw [← Real.exp_add, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              nlinarith
          _ = Real.exp (-(a * c₄) * (suf.length : ℝ)) *
              (∑ z ∈ P, Real.exp (-(a * c₄) * (l1NormZ z : ℝ))) *
              (∑ y ∈ S_piece \ {0}, Real.exp (-(a * c₄) * (l1NormZ y : ℝ))) := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rcases hfin_sum_le P (S_piece \ {0}) with ⟨hPz, hTy⟩
      have hprod_K : (∑ z ∈ P, Real.exp (-(a * c₄) * (l1NormZ z : ℝ))) *
          (∑ y ∈ S_piece \ {0}, Real.exp (-(a * c₄) * (l1NormZ y : ℝ))) ≤ K_sum ^ 2 := by
        rw [sq]
        exact mul_le_mul hPz hTy
          (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hK_sum_nn
      calc C_int * ∑ z ∈ P, ∑ y ∈ S_piece \ {0}, Real.exp (-a * (l1NormZ (z - y) : ℝ))
          ≤ C_int * (Real.exp (-(a * c₄) * (suf.length : ℝ)) * K_sum ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hC_int_nn
            rw [mul_assoc] at hsum_sep
            exact hsum_sep.trans (mul_le_mul_of_nonneg_left hprod_K (Real.exp_pos _).le)
        _ = C_int * K_sum ^ 2 * Real.exp (-(a * c₄) * (suf.length : ℝ)) := by ring
    have hphi_pos : ∀ h : Hist Y, 0 < phiTrans d u S_piece h := fun h =>
      div_pos (hq_props _ u huQ).2.1 (hq_props _ u huQ).2.1
    let r := Real.log (phiTrans d u S_piece (p₂.appendList suf) /
                       phiTrans d u S_piece (p₁.appendList suf))
    have hr_split : r =
        Real.log (phiTrans d u S_piece (p₂.appendList suf) / phiTrans d u S_piece h_suf) -
        Real.log (phiTrans d u S_piece (p₁.appendList suf) / phiTrans d u S_piece h_suf) := by
      dsimp [r]
      have hp1 := (hphi_pos (p₁.appendList suf)).ne'
      have hp2 := (hphi_pos (p₂.appendList suf)).ne'
      have hps := (hphi_pos h_suf).ne'
      rw [← Real.log_div (div_ne_zero hp2 hps) (div_ne_zero hp1 hps)]
      congr 1; field_simp [hp1, hp2, hps]
    have hr_le : |r| ≤ 2 * C_int * K_sum ^ 2 * Real.exp (-(a * c₄) * (suf.length : ℝ)) := by
      rw [hr_split]
      calc |Real.log (phiTrans d u S_piece (p₂.appendList suf) / phiTrans d u S_piece h_suf) -
            Real.log (phiTrans d u S_piece (p₁.appendList suf) / phiTrans d u S_piece h_suf)|
          ≤ |Real.log (phiTrans d u S_piece (p₂.appendList suf) / phiTrans d u S_piece h_suf)| +
            |Real.log (phiTrans d u S_piece (p₁.appendList suf) / phiTrans d u S_piece h_suf)| :=
            abs_sub _ _
        _ ≤ 2 * C_int * K_sum ^ 2 * Real.exp (-(a * c₄) * (suf.length : ℝ)) := by
            linarith [hsingle p₂, hsingle p₁]
    have hexp_split : Real.exp (-(a * c₄) * (suf.length : ℝ)) =
        Real.exp (-c_H2 * (suf.length : ℝ)) * Real.exp (-c_H2 * (suf.length : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp [c_H2]; ring
    have hm_exp_le : Real.exp (-c_H2 * (suf.length : ℝ)) ≤ Real.exp (-c_H2 * (L₀ : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have : (L₀ : ℝ) ≤ (suf.length : ℝ) := by exact_mod_cast hm_ge
      nlinarith
    have h4C_small : 4 * C_int * K_sum ^ 2 * Real.exp (-c_H2 * (suf.length : ℝ)) ≤ 1 / 2 := by
      have h1 : 4 * C_int * K_sum ^ 2 ≤ M_H2 := by dsimp [M_H2]; linarith
      calc 4 * C_int * K_sum ^ 2 * Real.exp (-c_H2 * (suf.length : ℝ))
          ≤ M_H2 * Real.exp (-c_H2 * (L₀ : ℝ)) :=
            mul_le_mul h1 hm_exp_le (Real.exp_pos _).le hM_H2_pos.le
        _ ≤ 1 / 2 := hL₀_exp
    have hr_half : |r| ≤ 1 / 2 := by
      have hlen_nn : (0 : ℝ) ≤ (suf.length : ℝ) := Nat.cast_nonneg _
      have h1 : Real.exp (-c_H2 * (suf.length : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hCK_exp_nn : 0 ≤ C_int * K_sum ^ 2 * Real.exp (-c_H2 * (suf.length : ℝ)) := by positivity
      calc |r|
          ≤ 2 * C_int * K_sum ^ 2 * (Real.exp (-c_H2 * (suf.length : ℝ)) * 1) := by
            rw [hexp_split] at hr_le
            exact hr_le.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (by positivity))
        _ ≤ 4 * C_int * K_sum ^ 2 * Real.exp (-c_H2 * (suf.length : ℝ)) := by linarith
        _ ≤ 1 / 2 := h4C_small
    have hexp_r : Real.exp r =
        phiTrans d u S_piece (p₂.appendList suf) / phiTrans d u S_piece (p₁.appendList suf) :=
      Real.exp_log (div_pos (hphi_pos _) (hphi_pos _))
    rw [← hexp_r]
    calc |1 - Real.exp r|
        ≤ 2 * |r| := abs_one_sub_exp_le_two_abs hr_half
      _ ≤ (4 * C_int * K_sum ^ 2 * Real.exp (-c_H2 * (suf.length : ℝ))) *
          Real.exp (-c_H2 * (suf.length : ℝ)) := by
          have : 2 * |r| ≤ 4 * C_int * K_sum ^ 2 * Real.exp (-(a * c₄) * (suf.length : ℝ)) := by
            linarith
          rw [hexp_split] at this
          linarith
      _ ≤ 1 * Real.exp (-c_H2 * (suf.length : ℝ)) :=
          mul_le_mul_of_nonneg_right (h4C_small.trans (by norm_num)) (Real.exp_pos _).le
      _ = Real.exp (-c_H2 * (suf.length : ℝ)) := one_mul _
  -- Uniform bounded history ratio (eq. (3.19))
  let R₀ : ℕ := ⌊1 / c₄⌋₊ + 1
  have hR₀_c4 : 1 < c₄ * (R₀ : ℝ) := by
    have hgt : 1 / c₄ < (R₀ : ℝ) := by dsimp [R₀]; push_cast; exact Nat.lt_floor_add_one _
    rwa [div_lt_iff₀ hc₄_pos, mul_comm] at hgt
  let nearBall : Finset (ZLat d) := box d R₀
  let N₀ : ℕ := nearBall.card
  let c_del : ℝ := 2 * (2 * (d : ℝ) * β_max + h_max)
  have hc_del_pos : 0 < c_del := by
    have : 0 < β_max := lt_of_lt_of_le hβ0 hβ
    have : 0 < h_max := lt_of_lt_of_le hh0 hh
    dsimp [c_del]; positivity
  let M_b0 : ℝ := C_int * K_sum ^ 2 + c_del * (N₀ : ℝ) + 1
  have hM_b0_pos : 0 < M_b0 := by positivity
  let b₀ : ℝ := Real.exp (-M_b0)
  have hb₀_pos : 0 < b₀ := Real.exp_pos _
  have hb₀_lt1 : b₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hratio_empty : ∀ u ∈ Q, ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ h : Hist Y,
        b₀ * phiTrans d u S_piece (Hist.base (emptyBL Y)) ≤ phiTrans d u S_piece h ∧
        phiTrans d u S_piece h ≤ b₀⁻¹ * phiTrans d u S_piece (Hist.base (emptyBL Y)) := by
    intro u huQ S_piece h0S hS_cone h
    classical
    let P_near : Finset (ZLat d) := (h.verts \ {0}).filter (fun z => l1NormZ z ≤ R₀)
    let P_far : Finset (ZLat d) := (h.verts \ {0}).filter (fun z => ¬ l1NormZ z ≤ R₀)
    let S_near : Finset (ZLat d) := {(0 : ZLat d)} ∪ P_near
    have hverts_split : h.verts = S_near ∪ P_far := by
      ext z
      constructor
      · intro hz
        by_cases hz0 : z = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr hz0))
        · by_cases hle : l1NormZ z ≤ R₀
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, Finset.mem_singleton.not.mpr hz0⟩, hle⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, Finset.mem_singleton.not.mpr hz0⟩, hle⟩)
      · intro hz
        rcases Finset.mem_union.mp hz with hzS | hzF
        · rcases Finset.mem_union.mp hzS with hz0 | hzN
          · rw [Finset.mem_singleton.mp hz0]; exact h.zero_mem_verts
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzN).1).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzF).1).1
    have hdisj_far : Disjoint P_far S_near := by
      refine Finset.disjoint_left.mpr fun z hzF hzN => ?_
      rcases Finset.mem_filter.mp hzF with ⟨hzsdiff, hnot_le⟩
      rcases Finset.mem_sdiff.mp hzsdiff with ⟨_, hz0⟩
      rcases Finset.mem_union.mp hzN with hz_eq0 | hz_near
      · exact hz0 hz_eq0
      · exact hnot_le (Finset.mem_filter.mp hz_near).2
    have hS_near_cone : ∀ z ∈ S_near, z = 0 ∨ -zToR z ∈ Y := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz0 | hzN
      · exact Or.inl (Finset.mem_singleton.mp hz0)
      · exact h.verts_left_cone hY z (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzN).1).1
    have hfar_dist : ∀ z ∈ P_far, ∀ y ∈ S_piece \ {0}, 1 < l1NormZ (z - y) := by
      intro z hz y hy
      have hgtR : R₀ < l1NormZ z := not_le.mp (Finset.mem_filter.mp hz).2
      have hz_im : z ∈ h.verts.image (· + (-sufDisp ([] : List (AIrr Y)))) := by
        simpa [sufDisp] using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
      rcases Finset.mem_sdiff.mp hy with ⟨hyS, hy0⟩
      have hyY : zToR y ∈ Y := (hS_cone y hyS).resolve_left (Finset.mem_singleton.not.mp hy0)
      have h1 := hsep h [] z y hz_im hyY
      simp only [List.length_nil, Nat.cast_zero] at h1
      have hR_le : (R₀ : ℝ) ≤ (l1NormZ z : ℝ) := by exact_mod_cast hgtR.le
      have hnny : (0 : ℝ) ≤ (l1NormZ y : ℝ) := Nat.cast_nonneg _
      have hgt : 1 < (l1NormZ (z - y) : ℝ) := by
        have : c₄ * (R₀ : ℝ) ≤ c₄ * ((0 : ℝ) + (l1NormZ z : ℝ) + (l1NormZ y : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hc₄_pos.le
        linarith
      exact_mod_cast hgt
    have hlog_far := hinterp_inf huQ S_near P_far S_piece
      (Finset.mem_union_left _ (Finset.mem_singleton_self 0)) hS_near_cone hdisj_far hS_cone hfar_dist
    have hfar_sum_le : C_int * ∑ z ∈ P_far, ∑ y ∈ S_piece \ {0},
        Real.exp (-a * (l1NormZ (z - y) : ℝ)) ≤ C_int * K_sum ^ 2 := by
      have hsum_sep : ∑ z ∈ P_far, ∑ y ∈ S_piece \ {0}, Real.exp (-a * (l1NormZ (z - y) : ℝ)) ≤
          (∑ z ∈ P_far, Real.exp (-(a * c₄) * (l1NormZ z : ℝ))) *
          (∑ y ∈ S_piece \ {0}, Real.exp (-(a * c₄) * (l1NormZ y : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun z hz => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy => ?_
        have hz_im : z ∈ h.verts.image (· + (-sufDisp ([] : List (AIrr Y)))) := by
          simpa [sufDisp] using (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
        rcases Finset.mem_sdiff.mp hy with ⟨hyS, hy0⟩
        have hyY : zToR y ∈ Y := (hS_cone y hyS).resolve_left (Finset.mem_singleton.not.mp hy0)
        have h1 := hsep h [] z y hz_im hyY
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp at h1; nlinarith
      rcases hfin_sum_le P_far (S_piece \ {0}) with ⟨hPz, hTy⟩
      refine mul_le_mul_of_nonneg_left (hsum_sep.trans ?_) hC_int_nn
      rw [sq]
      exact mul_le_mul hPz hTy (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hK_sum_nn
    have hfar_log_abs : |Real.log
        ((q_inf d u (h.verts ∪ S_piece) / q_inf d u h.verts) /
         (q_inf d u (S_near ∪ S_piece) / q_inf d u S_near))| ≤ C_int * K_sum ^ 2 := by
      rw [hverts_split]; exact hlog_far.trans hfar_sum_le
    -- Near core bound via deletion bound (3.17)
    have hP_near_sub : P_near ⊆ nearBall := by
      intro z hz
      have hzl1 : l1NormZ z ≤ R₀ := (Finset.mem_filter.mp hz).2
      unfold nearBall box
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hi : (z i).natAbs ≤ R₀ :=
        (Finset.single_le_sum (f := fun j : Fin d => (z j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hzl1
      have habs : |z i| ≤ (R₀ : ℤ) := by
        have : ((z i).natAbs : ℤ) ≤ (R₀ : ℤ) := Int.ofNat_le.mpr hi
        rwa [Int.natCast_natAbs] at this
      exact abs_le.mp habs
    have hP_near_card : (P_near.card : ℝ) ≤ (N₀ : ℝ) := by
      exact_mod_cast Finset.card_le_card hP_near_sub
    have hβ_u : 0 ≤ u.1 ∧ u.1 ≤ β_max := ⟨(lt_of_lt_of_le hβ0 huQ.1).le, huQ.2.1⟩
    have hh_u : 0 ≤ u.2 ∧ u.2 ≤ h_max := ⟨(lt_of_lt_of_le hh0 huQ.2.2.1).le, huQ.2.2.2⟩
    have hdel_num := q_inf_deletion_bounds S_piece P_near hβ_u hh_u
      (hq_props (S_piece ∪ P_near) u huQ).1 (hq_props S_piece u huQ).1
      (hq_props S_piece u huQ).2.1
    have hdel_den := q_inf_deletion_bounds {(0 : ZLat d)} P_near hβ_u hh_u
      (hq_props ({(0 : ZLat d)} ∪ P_near) u huQ).1 (hq_props {(0 : ZLat d)} u huQ).1
      (hq_props {(0 : ZLat d)} u huQ).2.1
    have hunion_near_S : S_near ∪ S_piece = S_piece ∪ P_near := by
      ext z
      simp only [S_near, Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun h' => h'.elim (fun h1 => h1.elim (fun hz0 => Or.inl (hz0 ▸ h0S)) Or.inr) Or.inl,
        fun h' => h'.elim Or.inr (fun hP => Or.inl (Or.inr hP))⟩
    have hunion_0_S : (Hist.base (emptyBL Y)).verts ∪ S_piece = S_piece := by
      rw [emptyBL_hist_verts]
      ext z
      simp only [Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun h' => h'.elim (fun hz0 => hz0 ▸ h0S) id, Or.inr⟩
    have hphi_empty : phiTrans d u S_piece (Hist.base (emptyBL Y)) =
        q_inf d u S_piece / q_inf d u {(0 : ZLat d)} := by
      unfold phiTrans; rw [hunion_0_S, emptyBL_hist_verts]
    have hnear_ratio_eq : (q_inf d u (S_near ∪ S_piece) / q_inf d u S_near) /
        phiTrans d u S_piece (Hist.base (emptyBL Y)) =
        (q_inf d u (S_piece ∪ P_near) / q_inf d u S_piece) /
        (q_inf d u ({(0 : ZLat d)} ∪ P_near) / q_inf d u {(0 : ZLat d)}) := by
      rw [hunion_near_S, hphi_empty]
      dsimp only [S_near]
      have h1 := (hq_props ({(0 : ZLat d)} ∪ P_near) u huQ).2.1.ne'
      have h2 := (hq_props S_piece u huQ).2.1.ne'
      have h3 := (hq_props {(0 : ZLat d)} u huQ).2.1.ne'
      field_simp [h1, h2, h3]
    have hexp_near_low : Real.exp (-c_del * (N₀ : ℝ)) ≤
        Real.exp (-2 * (2 * (d : ℝ) * β_max + h_max) * (P_near.card : ℝ)) := by
      apply Real.exp_le_exp.mpr
      dsimp [c_del]; nlinarith
    have hden_pos : 0 < q_inf d u ({(0 : ZLat d)} ∪ P_near) / q_inf d u {(0 : ZLat d)} :=
      div_pos (hq_props _ u huQ).2.1 (hq_props _ u huQ).2.1
    have hnear_low : Real.exp (-c_del * (N₀ : ℝ)) ≤
        (q_inf d u (S_near ∪ S_piece) / q_inf d u S_near) /
        phiTrans d u S_piece (Hist.base (emptyBL Y)) := by
      rw [hnear_ratio_eq]
      calc Real.exp (-c_del * (N₀ : ℝ))
          ≤ (q_inf d u (S_piece ∪ P_near) / q_inf d u S_piece) / 1 := by
            rw [div_one]; exact hexp_near_low.trans hdel_num.1
        _ ≤ (q_inf d u (S_piece ∪ P_near) / q_inf d u S_piece) /
            (q_inf d u ({(0 : ZLat d)} ∪ P_near) / q_inf d u {(0 : ZLat d)}) :=
            div_le_div_of_nonneg_left
              (div_pos (hq_props _ u huQ).2.1 (hq_props _ u huQ).2.1).le hden_pos hdel_den.2
    have hnear_high : (q_inf d u (S_near ∪ S_piece) / q_inf d u S_near) /
        phiTrans d u S_piece (Hist.base (emptyBL Y)) ≤ Real.exp (c_del * (N₀ : ℝ)) := by
      rw [hnear_ratio_eq]
      calc (q_inf d u (S_piece ∪ P_near) / q_inf d u S_piece) /
            (q_inf d u ({(0 : ZLat d)} ∪ P_near) / q_inf d u {(0 : ZLat d)})
          ≤ 1 / Real.exp (-c_del * (N₀ : ℝ)) :=
            div_le_div₀ zero_le_one hdel_num.2 (Real.exp_pos _) (hexp_near_low.trans hdel_den.1)
        _ = Real.exp (c_del * (N₀ : ℝ)) := by
          rw [one_div, ← Real.exp_neg]
          congr 1; ring
    have hfar_pos : 0 < (q_inf d u (h.verts ∪ S_piece) / q_inf d u h.verts) /
        (q_inf d u (S_near ∪ S_piece) / q_inf d u S_near) :=
      div_pos (div_pos (hq_props _ u huQ).2.1 (hq_props _ u huQ).2.1)
              (div_pos (hq_props _ u huQ).2.1 (hq_props _ u huQ).2.1)
    have hfar_bounds := abs_le.mp hfar_log_abs
    have hfar_low : Real.exp (-(C_int * K_sum ^ 2)) ≤
        (q_inf d u (h.verts ∪ S_piece) / q_inf d u h.verts) /
        (q_inf d u (S_near ∪ S_piece) / q_inf d u S_near) := by
      rw [← Real.exp_log hfar_pos]
      exact Real.exp_le_exp.mpr hfar_bounds.1
    have hfar_high : (q_inf d u (h.verts ∪ S_piece) / q_inf d u h.verts) /
        (q_inf d u (S_near ∪ S_piece) / q_inf d u S_near) ≤ Real.exp (C_int * K_sum ^ 2) := by
      rw [← Real.exp_log hfar_pos]
      exact Real.exp_le_exp.mpr hfar_bounds.2
    have hphi_empty_pos : 0 < phiTrans d u S_piece (Hist.base (emptyBL Y)) :=
      div_pos (hq_props _ u huQ).2.1 (hq_props _ u huQ).2.1
    have hnear_phi_pos : 0 < q_inf d u (S_near ∪ S_piece) / q_inf d u S_near :=
      div_pos (hq_props _ u huQ).2.1 (hq_props _ u huQ).2.1
    have htot_prod : phiTrans d u S_piece h / phiTrans d u S_piece (Hist.base (emptyBL Y)) =
        ((q_inf d u (h.verts ∪ S_piece) / q_inf d u h.verts) /
         (q_inf d u (S_near ∪ S_piece) / q_inf d u S_near)) *
        ((q_inf d u (S_near ∪ S_piece) / q_inf d u S_near) /
         phiTrans d u S_piece (Hist.base (emptyBL Y))) := by
      change (q_inf d u (h.verts ∪ S_piece) / q_inf d u h.verts) /
          phiTrans d u S_piece (Hist.base (emptyBL Y)) = _
      exact (div_mul_div_cancel₀ hnear_phi_pos.ne').symm
    have hlow_final : b₀ * phiTrans d u S_piece (Hist.base (emptyBL Y)) ≤ phiTrans d u S_piece h := by
      rw [← le_div_iff₀ hphi_empty_pos, htot_prod]
      calc b₀ ≤ Real.exp (-(C_int * K_sum ^ 2 + c_del * (N₀ : ℝ))) :=
            Real.exp_le_exp.mpr (by dsimp [M_b0]; linarith)
        _ = Real.exp (-(C_int * K_sum ^ 2)) * Real.exp (-c_del * (N₀ : ℝ)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ _ := mul_le_mul hfar_low hnear_low (Real.exp_pos _).le hfar_pos.le
    have hhigh_final : phiTrans d u S_piece h ≤ b₀⁻¹ * phiTrans d u S_piece (Hist.base (emptyBL Y)) := by
      rw [← div_le_iff₀ hphi_empty_pos, htot_prod]
      calc _ ≤ Real.exp (C_int * K_sum ^ 2) * Real.exp (c_del * (N₀ : ℝ)) :=
            mul_le_mul hfar_high hnear_high (div_pos hnear_phi_pos hphi_empty_pos).le (Real.exp_pos _).le
        _ = Real.exp (C_int * K_sum ^ 2 + c_del * (N₀ : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ b₀⁻¹ := by
            dsimp [b₀]; rw [← Real.exp_neg, neg_neg]
            exact Real.exp_le_exp.mpr (by dsimp [M_b0]; linarith)
    exact ⟨hlow_final, hhigh_final⟩
  refine ⟨L₀, c_H2, b₀, hL₀_ge1, hc_H2_pos, hb₀_pos, hb₀_lt1, hH2, ?_⟩
  intro u huQ S_piece h0S hS_cone h
  rcases hratio_empty u huQ S_piece h0S hS_cone h with ⟨h1, h2⟩
  refine ⟨h1, h2, fun h' => ?_⟩
  have h1' := (hratio_empty u huQ S_piece h0S hS_cone h').1
  calc b₀ ^ 2 * phiTrans d u S_piece h
      ≤ b₀ ^ 2 * (b₀⁻¹ * phiTrans d u S_piece (Hist.base (emptyBL Y))) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg b₀)
    _ = b₀ * phiTrans d u S_piece (Hist.base (emptyBL Y)) := by
        have hne := hb₀_pos.ne'
        field_simp [hne]
    _ ≤ phiTrans d u S_piece h' := h1'

/-! ### Step 3 (Part 1): Pushforward Convolution Identities, Memory Percolation Weights
    `a_{k,u}, Δ_{k,u}`, and Leftward Exploration Bound (eq. (3.20)) -/

@[expose] noncomputable def pushZ {d : ℕ} {α : Type} (w : α → ℝ) (D : α → ZLat d)
    (x : ZLat d) : ℝ :=
  ∑' a : α, if D a = x then w a else 0

private lemma pushZ_props {d : ℕ} {α : Type} {w : α → ℝ} (hw_nn : ∀ a, 0 ≤ w a)
    (hw : Summable w) (D : α → ZLat d) :
    (∀ x : ZLat d, 0 ≤ pushZ w D x) ∧
    (∀ x : ZLat d, Summable (fun a : α => if D a = x then w a else 0)) ∧
    Summable (pushZ w D) ∧
    (∑' x : ZLat d, pushZ w D x) = ∑' a : α, w a := by
  let f : ZLat d × α → ℝ := fun p => if D p.2 = p.1 then w p.2 else 0
  let f' : α × ZLat d → ℝ := fun q => f (q.2, q.1)
  have hf_nn : 0 ≤ f := fun _ => by dsimp [f]; split_ifs <;> [exact hw_nn _; exact le_rfl]
  have hf'_nn : 0 ≤ f' := fun q => hf_nn (q.2, q.1)
  have hrow_a : ∀ a : α, HasSum (fun x : ZLat d => f' (a, x)) (w a) := by
    intro a
    have h0 : f' (a, D a) = w a := by simp [f', f]
    rw [← h0]
    exact hasSum_single (D a) fun x hx => by dsimp [f', f]; rw [ite_false (Ne.symm hx)]
  have hf'_sum : Summable f' :=
    (summable_prod_of_nonneg hf'_nn).mpr
      ⟨fun a => (hrow_a a).summable, hw.congr fun a => (hrow_a a).tsum_eq.symm⟩
  have hf_sum : Summable f := (Equiv.prodComm (ZLat d) α).summable_iff.mpr hf'_sum
  rcases (summable_prod_of_nonneg hf_nn).mp hf_sum with ⟨hrow_x, hsum_push⟩
  refine ⟨fun x => tsum_nonneg fun a => by split_ifs <;> [exact hw_nn a; exact le_rfl],
    hrow_x, hsum_push, ?_⟩
  calc (∑' x : ZLat d, pushZ w D x)
      = ∑' p : ZLat d × α, f p := (hf_sum.tsum_prod' hrow_x).symm
    _ = ∑' q : α × ZLat d, f' q := ((Equiv.prodComm α (ZLat d)).tsum_eq f).symm
    _ = ∑' a : α, ∑' x : ZLat d, f' (a, x) := hf'_sum.tsum_prod' (fun a => (hrow_a a).summable)
    _ = ∑' a : α, w a := tsum_congr fun a => (hrow_a a).tsum_eq

set_option maxHeartbeats 400000 in
lemma convZ_pushZ_eq {d : ℕ} {α β : Type}
    {w₁ : α → ℝ} {w₂ : β → ℝ} (hw₁_nn : ∀ a, 0 ≤ w₁ a) (hw₂_nn : ∀ b, 0 ≤ w₂ b)
    (hw₁ : Summable w₁) (hw₂ : Summable w₂) (D₁ : α → ZLat d) (D₂ : β → ZLat d)
    (x : ZLat d) :
    convZ (pushZ w₁ D₁) (pushZ w₂ D₂) x =
      pushZ (fun p : α × β => w₁ p.1 * w₂ p.2) (fun p : α × β => D₁ p.1 + D₂ p.2) x := by
  have hprod_sum : Summable (fun p : α × β => w₁ p.1 * w₂ p.2) :=
    Summable.mul_of_nonneg hw₁ hw₂ hw₁_nn hw₂_nn
  let g : ZLat d × (α × β) → ℝ := fun q =>
    (if D₁ q.2.1 = q.1 then w₁ q.2.1 else 0) *
    (if D₂ q.2.2 = x - q.1 then w₂ q.2.2 else 0)
  let g' : (α × β) × ZLat d → ℝ := fun r => g (r.2, r.1)
  have hg_nn : 0 ≤ g := fun q => by
    dsimp [g]
    exact mul_nonneg (by split_ifs <;> [exact hw₁_nn _; exact le_rfl])
      (by split_ifs <;> [exact hw₂_nn _; exact le_rfl])
  have hg'_nn : 0 ≤ g' := fun r => hg_nn (r.2, r.1)
  have hrow_p : ∀ p : α × β,
      HasSum (fun y : ZLat d => g' (p, y))
        (if D₁ p.1 + D₂ p.2 = x then w₁ p.1 * w₂ p.2 else 0) := by
    intro p
    have hiff : D₂ p.2 = x - D₁ p.1 ↔ D₁ p.1 + D₂ p.2 = x :=
      ⟨fun h => by rw [h]; abel, fun h => by rw [← h]; abel⟩
    have hval : g' (p, D₁ p.1) = if D₁ p.1 + D₂ p.2 = x then w₁ p.1 * w₂ p.2 else 0 := by
      dsimp [g', g]
      have hself : (if D₁ p.1 = D₁ p.1 then w₁ p.1 else 0) = w₁ p.1 :=
        ite_eq_left_iff.mpr fun h => (h rfl).elim
      rw [hself]
      by_cases hc : D₁ p.1 + D₂ p.2 = x
      · rw [ite_eq_left_iff.mpr (fun h => (h (hiff.mpr hc)).elim),
          ite_eq_left_iff.mpr (fun h => (h hc).elim)]
      · rw [ite_eq_right_iff.mpr (fun h => (hc (hiff.mp h)).elim),
          ite_eq_right_iff.mpr (fun h => (hc h).elim), mul_zero]
    rw [← hval]
    refine hasSum_single (D₁ p.1) fun y hy => ?_
    dsimp [g', g]
    have hfirst : (if D₁ p.1 = y then w₁ p.1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun h => (hy h.symm).elim
    rw [hfirst, zero_mul]
  have hp_ite_sum : Summable (fun p : α × β =>
      if D₁ p.1 + D₂ p.2 = x then w₁ p.1 * w₂ p.2 else 0) :=
    Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> [exact mul_nonneg (hw₁_nn p.1) (hw₂_nn p.2); exact le_rfl])
      (fun p => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hw₁_nn p.1) (hw₂_nn p.2)])
      hprod_sum
  have hg'_sum : Summable g' :=
    (summable_prod_of_nonneg hg'_nn).mpr
      ⟨fun p => (hrow_p p).summable, hp_ite_sum.congr fun p => (hrow_p p).tsum_eq.symm⟩
  have hg_sum : Summable g := (Equiv.prodComm (ZLat d) (α × β)).summable_iff.mpr hg'_sum
  rcases (summable_prod_of_nonneg hg_nn).mp hg_sum with ⟨hrow_y, _⟩
  have hrow_y_eq : ∀ y : ZLat d, (∑' p : α × β, g (y, p)) =
      pushZ w₁ D₁ y * pushZ w₂ D₂ (x - y) := by
    intro y
    have hs1 := (pushZ_props hw₁_nn hw₁ D₁).2.1 y
    have hs2 := (pushZ_props hw₂_nn hw₂ D₂).2.1 (x - y)
    have hn1 : Summable (fun a : α => ‖if D₁ a = y then w₁ a else 0‖) :=
      hs1.congr fun a => (Real.norm_of_nonneg (by split_ifs <;> [exact hw₁_nn a; exact le_rfl])).symm
    have hn2 : Summable (fun b : β => ‖if D₂ b = x - y then w₂ b else 0‖) :=
      hs2.congr fun b => (Real.norm_of_nonneg (by split_ifs <;> [exact hw₂_nn b; exact le_rfl])).symm
    unfold pushZ
    dsimp only [g]
    exact (tsum_mul_tsum_of_summable_norm hn1 hn2).symm
  unfold convZ
  calc (∑' y : ZLat d, pushZ w₁ D₁ y * pushZ w₂ D₂ (x - y))
      = ∑' y : ZLat d, ∑' p : α × β, g (y, p) := tsum_congr fun y => (hrow_y_eq y).symm
    _ = ∑' q : ZLat d × (α × β), g q := (hg_sum.tsum_prod' hrow_y).symm
    _ = ∑' r : (α × β) × ZLat d, g' r := ((Equiv.prodComm (α × β) (ZLat d)).tsum_eq g).symm
    _ = ∑' p : α × β, ∑' y : ZLat d, g' (p, y) := hg'_sum.tsum_prod' (fun p => (hrow_p p).summable)
    _ = pushZ (fun p : α × β => w₁ p.1 * w₂ p.2) (fun p : α × β => D₁ p.1 + D₂ p.2) x :=
        tsum_congr fun p => (hrow_p p).tsum_eq

private def snocTupleEquiv (α : Type) (M : ℕ) :
    (Fin M → α) × α ≃ (Fin (M + 1) → α) where
  toFun p := Fin.snoc (α := fun _ => α) p.1 p.2
  invFun f := (Fin.init f, f (Fin.last M))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun _ => α) p.2 p.1)
    (Fin.snoc_last (α := fun _ => α) p.2 p.1)
  right_inv _f := Fin.snoc_init_self _

lemma iterConvZ_pushZ_eq {d : ℕ} {α : Type}
    {w : α → ℝ} (hw_nn : ∀ a, 0 ≤ w a) (hw : Summable w) (D : α → ZLat d) :
    ∀ (M : ℕ),
      Summable (fun t : Fin M → α => ∏ j : Fin M, w (t j)) ∧
      ∀ x : ZLat d,
        iterConvZ (pushZ w D) M x =
          pushZ (fun t : Fin M → α => ∏ j : Fin M, w (t j))
                (fun t : Fin M → α => ∑ j : Fin M, D (t j)) x
  | 0 => by
    refine ⟨(hasSum_fintype _).summable, fun x => ?_⟩
    unfold iterConvZ pushZ
    rw [tsum_fintype]
    have huniv : (Finset.univ : Finset (Fin 0 → α)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [huniv, Finset.sum_singleton]
    simp [eq_comm]
  | M + 1 => by
    rcases iterConvZ_pushZ_eq hw_nn hw D M with ⟨hsumM, heqM⟩
    have hnnM : ∀ t : Fin M → α, 0 ≤ ∏ j : Fin M, w (t j) :=
      fun t => Finset.prod_nonneg fun j _ => hw_nn (t j)
    have hprod_sum : Summable (fun p : (Fin M → α) × α => (∏ j : Fin M, w (p.1 j)) * w p.2) :=
      Summable.mul_of_nonneg hsumM hw hnnM hw_nn
    have hsum_succ : Summable (fun t : Fin (M + 1) → α => ∏ j : Fin (M + 1), w (t j)) := by
      refine ((snocTupleEquiv α M).symm.summable_iff.mpr hprod_sum).congr fun t => ?_
      dsimp [snocTupleEquiv]
      exact (Fin.prod_univ_castSucc (fun j => w (t j))).symm
    refine ⟨hsum_succ, fun x => ?_⟩
    change convZ (iterConvZ (pushZ w D) M) (pushZ w D) x = _
    have hcongr : convZ (iterConvZ (pushZ w D) M) (pushZ w D) x =
        convZ (pushZ (fun t : Fin M → α => ∏ j : Fin M, w (t j))
                     (fun t : Fin M → α => ∑ j : Fin M, D (t j))) (pushZ w D) x := by
      unfold convZ
      exact tsum_congr fun y => by rw [heqM y]
    rw [hcongr, convZ_pushZ_eq hnnM hw_nn hsumM hw]
    unfold pushZ
    rw [← (snocTupleEquiv α M).tsum_eq]
    refine tsum_congr fun p => ?_
    dsimp [snocTupleEquiv]
    have hD : (∑ j : Fin (M + 1), D (Fin.snoc (α := fun _ => α) p.1 p.2 j)) =
        (∑ j : Fin M, D (p.1 j)) + D p.2 := by
      rw [Fin.sum_univ_castSucc]
      simp
    have hW : (∏ j : Fin (M + 1), w (Fin.snoc (α := fun _ => α) p.1 p.2 j)) =
        (∏ j : Fin M, w (p.1 j)) * w p.2 := by
      rw [Fin.prod_univ_castSucc]
      simp
    simp only [hD, hW]

/-! ### Suffix Infima `a_{k,u}` and Nonnegative Differences `Δ_{k,u}` -/

private noncomputable def phiSuffixInf (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (S_piece : Finset (ZLat d)) (suf : List (AIrr Y)) : ℝ :=
  sInf {r : ℝ | ∃ p : Hist Y, r = phiTrans d u S_piece (p.appendList suf)}

private lemma phiSuffixInf_props {d : ℕ} {u : ℝ × ℝ} {Y : Set (RVec d)}
    (hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S)
    (S_piece : Finset (ZLat d)) :
    (∀ suf : List (AIrr Y),
      0 ≤ phiSuffixInf d u S_piece suf ∧
      ∀ p : Hist Y, phiSuffixInf d u S_piece suf ≤ phiTrans d u S_piece (p.appendList suf)) ∧
    (∀ L₁ suf : List (AIrr Y),
      phiSuffixInf d u S_piece suf ≤ phiSuffixInf d u S_piece (L₁ ++ suf)) := by
  have hphi_nn : ∀ h : Hist Y, 0 ≤ phiTrans d u S_piece h := fun h =>
    (div_pos (hq_pos _) (hq_pos _)).le
  have hbdd : ∀ suf : List (AIrr Y),
      BddBelow {r : ℝ | ∃ p : Hist Y, r = phiTrans d u S_piece (p.appendList suf)} :=
    fun suf => ⟨0, by rintro r ⟨p, rfl⟩; exact hphi_nn _⟩
  have hne : ∀ suf : List (AIrr Y),
      ({r : ℝ | ∃ p : Hist Y, r = phiTrans d u S_piece (p.appendList suf)}).Nonempty :=
    fun suf => ⟨_, Hist.base (emptyBL Y), rfl⟩
  refine ⟨fun suf => ⟨le_csInf (hne suf) (by rintro r ⟨p, rfl⟩; exact hphi_nn _),
    fun p => csInf_le (hbdd suf) ⟨p, rfl⟩⟩, ?_⟩
  intro L₁ suf
  refine csInf_le_csInf (hbdd suf) (hne (L₁ ++ suf)) ?_
  rintro r ⟨p, rfl⟩
  exact ⟨p.appendList L₁, by rw [Hist.appendList_append]⟩

private noncomputable def aLevel (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (S_piece : Finset (ZLat d)) (bL : BLIrr Y) (L : List (AIrr Y)) (m : ℕ) : ℝ :=
  if m ≤ L.length then
    phiSuffixInf d u S_piece (L.drop (L.length - m))
  else
    phiTrans d u S_piece ((Hist.base bL).appendList L)

noncomputable def deltaStep (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (S_piece : Finset (ZLat d)) (bL : BLIrr Y) (L : List (AIrr Y)) : ℕ → ℝ
  | 0 => aLevel d u S_piece bL L 0
  | m + 1 =>
    if m + 1 ≤ L.length + 1 then
      aLevel d u S_piece bL L (m + 1) - aLevel d u S_piece bL L m
    else 0

private lemma list_drop_sub_append_eq {α : Type*} (L₁ L₂ : List α) {m : ℕ}
    (hm : m ≤ L₂.length) :
    (L₁ ++ L₂).drop ((L₁ ++ L₂).length - m) = L₂.drop (L₂.length - m) := by
  have hlen : (L₁ ++ L₂).length - m = L₁.length + (L₂.length - m) := by
    rw [List.length_append]; omega
  rw [hlen, List.drop_append]
  simp

lemma deltaStep_props {d : ℕ} {u : ℝ × ℝ} {Y : Set (RVec d)}
    (hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S)
    {L₀ : ℕ} {c_H2 b₀ : ℝ}
    (hH2 : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (p₁ p₂ : Hist Y) (suf : List (AIrr Y)), L₀ ≤ suf.length →
        |1 - phiTrans d u S_piece (p₂.appendList suf) /
             phiTrans d u S_piece (p₁.appendList suf)| ≤
          Real.exp (-c_H2 * (suf.length : ℝ)))
    (hratio : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ h h' : Hist Y, b₀ ^ 2 * phiTrans d u S_piece h ≤ phiTrans d u S_piece h')
    (S_piece : Finset (ZLat d)) (h0S : (0 : ZLat d) ∈ S_piece)
    (hS_cone : ∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) :
    -- (1) Nonnegativity and exact telescoping to Φ_u(S_piece | (base bL).appendList L)
    (∀ (bL : BLIrr Y) (L : List (AIrr Y)),
      (∀ m : ℕ, 0 ≤ deltaStep d u S_piece bL L m) ∧
      (∑ m ∈ Finset.range (L.length + 2), deltaStep d u S_piece bL L m) =
        phiTrans d u S_piece ((Hist.base bL).appendList L)) ∧
    -- (2) Suffix locality when m ≤ L_loc.length
    (∀ (bL₁ bL₂ : BLIrr Y) (L_pre L_loc : List (AIrr Y)) (m : ℕ),
      m ≤ L_loc.length →
        deltaStep d u S_piece bL₁ (L_pre ++ L_loc) m =
        deltaStep d u S_piece bL₂ L_loc m) ∧
    -- (3) Probability bounds for normalized transition distribution
    (∀ (bL : BLIrr Y) (L : List (AIrr Y)),
      let Φ := phiTrans d u S_piece ((Hist.base bL).appendList L)
      b₀ ^ 2 * Φ ≤ deltaStep d u S_piece bL L 0 ∧
      ∀ l : ℕ, L₀ ≤ l →
        (∑ m ∈ (Finset.range (L.length + 2)).filter (fun m => l < m),
          deltaStep d u S_piece bL L m) ≤ Real.exp (-c_H2 * (l : ℝ)) * Φ) ∧
    -- (4) Exact degeneracy on emptyBR
    (∀ (bL : BLIrr Y) (L : List (AIrr Y)),
      deltaStep d u (emptyBR Y).C.verts bL L 0 = 1 ∧
      ∀ m : ℕ, deltaStep d u (emptyBR Y).C.verts bL L (m + 1) = 0) := by
  rcases phiSuffixInf_props (Y := Y) hq_pos S_piece with ⟨hinf_basic, hinf_mono⟩
  have ha_mono : ∀ (bL : BLIrr Y) (L : List (AIrr Y)) {m : ℕ},
      m ≤ L.length → aLevel d u S_piece bL L m ≤ aLevel d u S_piece bL L (m + 1) := by
    intro bL L m hm
    unfold aLevel
    rw [ite_true hm]
    by_cases hm1 : m + 1 ≤ L.length
    · rw [ite_true hm1]
      let a := L.length - (m + 1)
      have hsplit : L.drop a = (L.drop a).take 1 ++ (L.drop a).drop 1 :=
        (List.take_append_drop 1 (L.drop a)).symm
      have hdrop1 : (L.drop a).drop 1 = L.drop (L.length - m) := by
        rw [List.drop_drop]
        congr 1; dsimp [a]; omega
      rw [hdrop1] at hsplit
      change phiSuffixInf d u S_piece (L.drop (L.length - m)) ≤
        phiSuffixInf d u S_piece (L.drop a)
      rw [hsplit]
      exact hinf_mono _ _
    · rw [ite_false hm1]
      have hmeq : m = L.length := by omega
      rw [hmeq, Nat.sub_self, List.drop_zero]
      exact (hinf_basic L).2 (Hist.base bL)
  have htele : ∀ (bL : BLIrr Y) (L : List (AIrr Y)) (K : ℕ),
      K ≤ L.length + 1 →
      ∑ m ∈ Finset.range (K + 1), deltaStep d u S_piece bL L m =
        aLevel d u S_piece bL L K := by
    intro bL L K
    induction K with
    | zero => intro _; simp [deltaStep]
    | succ K ih =>
      intro hK
      rw [Finset.sum_range_succ, ih (by omega)]
      dsimp [deltaStep]
      rw [ite_true hK]
      ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro bL L
    refine ⟨fun m => ?_, ?_⟩
    · cases m with
      | zero =>
        unfold deltaStep aLevel
        rw [ite_true (Nat.zero_le _)]
        exact (hinf_basic _).1
      | succ m =>
        dsimp [deltaStep]
        by_cases hle : m + 1 ≤ L.length + 1
        · rw [ite_true hle]
          exact sub_nonneg.mpr (ha_mono bL L (Nat.le_of_succ_le_succ hle))
        · rw [ite_false hle]
    · have h1 := htele bL L (L.length + 1) le_rfl
      have htop : aLevel d u S_piece bL L (L.length + 1) =
          phiTrans d u S_piece ((Hist.base bL).appendList L) := by
        unfold aLevel
        rw [ite_false (by omega)]
      exact h1.trans htop
  · intro bL₁ bL₂ L_pre L_loc m hm
    have ha_loc : ∀ k ≤ L_loc.length,
        aLevel d u S_piece bL₁ (L_pre ++ L_loc) k = aLevel d u S_piece bL₂ L_loc k := by
      intro k hk
      unfold aLevel
      have hk' : k ≤ (L_pre ++ L_loc).length := by rw [List.length_append]; omega
      rw [ite_true hk', ite_true hk, list_drop_sub_append_eq L_pre L_loc hk]
    cases m with
    | zero =>
      dsimp [deltaStep]
      exact ha_loc 0 (Nat.zero_le _)
    | succ m =>
      dsimp [deltaStep]
      have h1 : m + 1 ≤ (L_pre ++ L_loc).length + 1 := by rw [List.length_append]; omega
      have h2 : m + 1 ≤ L_loc.length + 1 := by omega
      rw [ite_true h1, ite_true h2, ha_loc (m + 1) hm, ha_loc m (by omega)]
  · intro bL L Φ
    constructor
    · unfold deltaStep aLevel
      rw [ite_true (Nat.zero_le _), Nat.sub_zero, List.drop_length]
      refine le_csInf ⟨_, Hist.base (emptyBL Y), rfl⟩ ?_
      rintro r ⟨p, rfl⟩
      exact hratio S_piece h0S hS_cone ((Hist.base bL).appendList L) p
    · intro l hl
      by_cases hle : l ≤ L.length
      · have hsplit_sum :
            (∑ m ∈ Finset.range (l + 1), deltaStep d u S_piece bL L m) +
            (∑ m ∈ (Finset.range (L.length + 2)).filter (fun m => l < m),
              deltaStep d u S_piece bL L m) =
            ∑ m ∈ Finset.range (L.length + 2), deltaStep d u S_piece bL L m := by
          have hunion : Finset.range (l + 1) ∪
              (Finset.range (L.length + 2)).filter (fun m => l < m) =
              Finset.range (L.length + 2) := by
            ext m
            simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
            omega
          have hdisj : Disjoint (Finset.range (l + 1))
              ((Finset.range (L.length + 2)).filter (fun m => l < m)) := by
            refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
            simp only [Finset.mem_range, Finset.mem_filter] at hm1 hm2
            omega
          rw [← Finset.sum_union hdisj, hunion]
        have hpart1 := htele bL L l (by omega)
        have htot := htele bL L (L.length + 1) le_rfl
        have htop : aLevel d u S_piece bL L (L.length + 1) = Φ := by
          unfold aLevel; rw [ite_false (by omega)]
        rw [htop] at htot
        have htail_eq : (∑ m ∈ (Finset.range (L.length + 2)).filter (fun m => l < m),
            deltaStep d u S_piece bL L m) = Φ - aLevel d u S_piece bL L l := by
          linarith
        rw [htail_eq]
        unfold aLevel
        rw [ite_true hle]
        let suf := L.drop (L.length - l)
        have hsuf_len : suf.length = l := by
          dsimp [suf]; rw [List.length_drop]; omega
        have hL_split : L = L.take (L.length - l) ++ suf := (List.take_append_drop _ L).symm
        let p₁ := (Hist.base bL).appendList (L.take (L.length - l))
        have hΦ_eq : Φ = phiTrans d u S_piece (p₁.appendList suf) := by
          dsimp [Φ, p₁]
          rw [← Hist.appendList_append, ← hL_split]
        have hΦ_pos : 0 < Φ := div_pos (hq_pos _) (hq_pos _)
        have hcs : (1 - Real.exp (-c_H2 * (l : ℝ))) * Φ ≤ phiSuffixInf d u S_piece suf := by
          refine le_csInf ⟨_, Hist.base (emptyBL Y), rfl⟩ ?_
          rintro r ⟨p₂, rfl⟩
          have habs := hH2 S_piece h0S hS_cone p₁ p₂ suf (by rw [hsuf_len]; exact hl)
          rw [hsuf_len, ← hΦ_eq] at habs
          have h1 : 1 - phiTrans d u S_piece (p₂.appendList suf) / Φ ≤
              Real.exp (-c_H2 * (l : ℝ)) := (le_abs_self _).trans habs
          have h2 : 1 - Real.exp (-c_H2 * (l : ℝ)) ≤
              phiTrans d u S_piece (p₂.appendList suf) / Φ := by linarith
          rwa [le_div_iff₀ hΦ_pos] at h2
        linarith
      · have hempty : (Finset.range (L.length + 2)).filter (fun m => l < m) = ∅ := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          omega
        rw [hempty, Finset.sum_empty]
        exact mul_nonneg (Real.exp_pos _).le (div_pos (hq_pos _) (hq_pos _)).le
  · intro bL L
    have hall_one : ∀ h : Hist Y, phiTrans d u (emptyBR Y).C.verts h = 1 :=
      fun h => phiTrans_emptyBR d u h (hq_pos h.verts)
    have hinf_one : ∀ suf : List (AIrr Y), phiSuffixInf d u (emptyBR Y).C.verts suf = 1 := by
      intro suf
      unfold phiSuffixInf
      have hset : {r : ℝ | ∃ p : Hist Y, r = phiTrans d u (emptyBR Y).C.verts (p.appendList suf)} = {1} := by
        ext r
        simp only [Set.mem_singleton_iff]
        change (∃ p : Hist Y, r = phiTrans d u (emptyBR Y).C.verts (p.appendList suf)) ↔ r = 1
        exact ⟨fun ⟨p, hp⟩ => hp.trans (hall_one _), fun hr => ⟨Hist.base (emptyBL Y), hr.trans (hall_one _).symm⟩⟩
      rw [hset, csInf_singleton]
    have ha_one : ∀ m : ℕ, aLevel d u (emptyBR Y).C.verts bL L m = 1 := by
      intro m
      unfold aLevel
      split_ifs
      · exact hinf_one _
      · exact hall_one _
    refine ⟨by dsimp [deltaStep]; exact ha_one 0, fun m => ?_⟩
    dsimp [deltaStep]
    rw [ha_one (m + 1), ha_one m, sub_self, ite_self]

/-! ### Leftward Exploration Bound (eq. (3.20)) via Finite-Sum Foster–Lyapunov Contraction -/

@[expose] def stepOp (μ : ℕ → ℕ → ℝ) (r : ℕ) (g : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (r + 1), μ r i * (if max m i = 0 then 0 else g (max m i - 1))

@[expose] def iterStep (μ : ℕ → ℕ → ℝ) (p : ℕ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, g => g
  | len + 1, g => stepOp μ (p + len + 1) (iterStep μ p len g)

@[expose] def survProb (μ : ℕ → ℕ → ℝ) (p len : ℕ) : ℕ → ℝ :=
  iterStep μ p len (fun _ => 1)

private lemma iterStep_mono {μ : ℕ → ℕ → ℝ} (hμ_nn : ∀ r i, 0 ≤ μ r i) (p : ℕ) :
    ∀ (len : ℕ) {g₁ g₂ : ℕ → ℝ}, (∀ m, g₁ m ≤ g₂ m) →
      ∀ m, iterStep μ p len g₁ m ≤ iterStep μ p len g₂ m
  | 0, _, _, hle, m => hle m
  | len + 1, g₁, g₂, hle, m => by
    have ih := iterStep_mono hμ_nn p len hle
    dsimp [iterStep, stepOp]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hμ_nn _ _)
    split_ifs
    · exact le_rfl
    · exact ih _

private lemma iterStep_add (μ : ℕ → ℕ → ℝ) (p : ℕ) :
    ∀ (len : ℕ) (g₁ g₂ : ℕ → ℝ) (m : ℕ),
      iterStep μ p len (fun x => g₁ x + g₂ x) m =
        iterStep μ p len g₁ m + iterStep μ p len g₂ m
  | 0, _, _, _ => rfl
  | len + 1, g₁, g₂, m => by
    dsimp [iterStep, stepOp]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · ring
    · rw [iterStep_add μ p len g₁ g₂]; ring

private lemma iterStep_smul (μ : ℕ → ℕ → ℝ) (p : ℕ) :
    ∀ (len : ℕ) (c : ℝ) (g : ℕ → ℝ) (m : ℕ),
      iterStep μ p len (fun x => c * g x) m = c * iterStep μ p len g m
  | 0, _, _, _ => rfl
  | len + 1, c, g, m => by
    dsimp [iterStep, stepOp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · ring
    · rw [iterStep_smul μ p len c g]; ring

private lemma iterStep_append (μ : ℕ → ℕ → ℝ) (p len₁ : ℕ) :
    ∀ (len₂ : ℕ) (g : ℕ → ℝ),
      iterStep μ p (len₁ + len₂) g = iterStep μ (p + len₁) len₂ (iterStep μ p len₁ g)
  | 0, _g => rfl
  | len₂ + 1, g => by
    have ih := iterStep_append μ p len₁ len₂ g
    funext m
    change stepOp μ (p + (len₁ + len₂) + 1) (iterStep μ p (len₁ + len₂) g) m =
      stepOp μ ((p + len₁) + len₂ + 1) (iterStep μ (p + len₁) len₂ (iterStep μ p len₁ g)) m
    rw [ih, show p + (len₁ + len₂) + 1 = (p + len₁) + len₂ + 1 by omega]

lemma leftward_exploration_bound {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    {c_H2 ε₀ : ℝ} (hc_H2 : 0 < c_H2) (hε₀_pos : 0 < ε₀) (hε₀_lt1 : ε₀ < 1) :
    ∃ C₈ c₈ : ℝ, 0 < C₈ ∧ 0 < c₈ ∧
      ∀ (N : ℕ) (μ : ℕ → ℕ → ℝ),
        (∀ r, 1 ≤ r → r ≤ N →
          (∀ i, 0 ≤ μ r i) ∧
          (∑ i ∈ Finset.range (r + 1), μ r i) = 1 ∧
          ε₀ ≤ μ r 0 ∧
          (∀ l : ℕ, L₀ ≤ l →
            (∑ i ∈ (Finset.range (r + 1)).filter (fun i => l < i), μ r i) ≤
              Real.exp (-c_H2 * (l : ℝ)))) →
        ∀ p : ℕ, p ≤ N →
          survProb μ p (N - p) 0 ≤ C₈ * Real.exp (-c₈ * ((N - p : ℕ) : ℝ)) := by
  let α : ℝ := c_H2 / 2
  have hα_pos : 0 < α := half_pos hc_H2
  have hexp_neg_α_lt1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1_sub_exp_pos : 0 < 1 - Real.exp (-α) := sub_pos.mpr hexp_neg_α_lt1
  let K_mgf : ℝ := Real.exp (α * (L₀ : ℝ)) + Real.exp (2 * α) / (1 - Real.exp (-α))
  have hK_mgf_pos : 0 < K_mgf := by positivity
  let B_const : ℝ := K_mgf / (1 - Real.exp (-α))
  have hB_const_pos : 0 < B_const := div_pos hK_mgf_pos h1_sub_exp_pos
  let k₀ : ℕ := ⌈Real.log (4 + 4 * B_const) / α⌉₊ + 1
  have hk₀_ge1 : 1 ≤ k₀ := Nat.le_add_left 1 _
  have hk₀_pos_R : 0 < (k₀ : ℝ) := by exact_mod_cast hk₀_ge1
  have hexp_k₀_ge : 4 + 4 * B_const ≤ Real.exp (α * (k₀ : ℝ)) := by
    have h1 : Real.log (4 + 4 * B_const) / α ≤ (k₀ : ℝ) := by
      have : (⌈Real.log (4 + 4 * B_const) / α⌉₊ : ℝ) ≤ (k₀ : ℝ) := by
        dsimp [k₀]; push_cast; linarith
      exact (Nat.le_ceil _).trans this
    have h2 : Real.log (4 + 4 * B_const) ≤ α * (k₀ : ℝ) := by
      rw [div_le_iff₀' hα_pos] at h1; exact h1
    rw [← Real.exp_log (by positivity : 0 < 4 + 4 * B_const)]
    exact Real.exp_le_exp.mpr h2
  have hexp_neg_k₀_le : Real.exp (-α * (k₀ : ℝ)) ≤ 1 / 4 := by
    have hpos : 0 < Real.exp (α * (k₀ : ℝ)) := Real.exp_pos _
    have : -α * (k₀ : ℝ) = -(α * (k₀ : ℝ)) := by ring
    rw [this, Real.exp_neg, inv_le_comm₀ hpos (by norm_num)]
    norm_num; linarith
  let C₀ : ℝ := 2 * B_const / (ε₀ ^ k₀)
  have hC₀_pos : 0 < C₀ := div_pos (mul_pos (by norm_num) hB_const_pos) (pow_pos hε₀_pos k₀)
  have hC₀_eps : C₀ * ε₀ ^ k₀ = 2 * B_const := div_mul_cancel₀ _ (pow_pos hε₀_pos k₀).ne'
  let η : ℝ := min (B_const / C₀) (1 / (4 * (C₀ + 1)))
  have hη_pos : 0 < η := lt_min (div_pos hB_const_pos hC₀_pos) (by positivity)
  have hη_le_quarter : η ≤ 1 / 4 := (min_le_right _ _).trans (by
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  let ρ : ℝ := 1 - η
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
  let c₈ : ℝ := -Real.log ρ / (k₀ : ℝ)
  have hc₈_pos : 0 < c₈ := div_pos (neg_pos.mpr (Real.log_neg hρ_pos hρ_lt1)) hk₀_pos_R
  let C₈ : ℝ := (C₀ + 1) / ρ
  have hC₈_pos : 0 < C₈ := div_pos (by linarith) hρ_pos
  refine ⟨C₈, c₈, hC₈_pos, hc₈_pos, fun N μ hμ p hpN => ?_⟩
  -- Normalize μ outside [1, N] by dummy distribution at 0 if needed? No, all steps in [p+1, N] satisfy 1 ≤ r ≤ N!
  let E_α : ℕ → ℝ := fun m => Real.exp (α * (m : ℝ))
  let V : ℕ → ℝ := fun m => C₀ + E_α m
  -- Step 1: 1-step MGF bound for μ r (1 ≤ r ≤ N)
  have hmgf_r : ∀ r, 1 ≤ r → r ≤ N →
      ∑ i ∈ Finset.range (r + 1), μ r i * Real.exp (α * (i : ℝ)) ≤ K_mgf := by
    intro r hr1 hrN
    rcases hμ r hr1 hrN with ⟨hnn_r, hsum1_r, _, htail_r⟩
    let S_low := (Finset.range (r + 1)).filter (fun i => i ≤ L₀)
    let S_high := (Finset.range (r + 1)).filter (fun i => ¬ i ≤ L₀)
    have hsplit : ∑ i ∈ Finset.range (r + 1), μ r i * Real.exp (α * (i : ℝ)) =
        (∑ i ∈ S_low, μ r i * Real.exp (α * (i : ℝ))) +
        (∑ i ∈ S_high, μ r i * Real.exp (α * (i : ℝ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (r + 1)) (fun i => i ≤ L₀)]
    have hlow_le : ∑ i ∈ S_low, μ r i * Real.exp (α * (i : ℝ)) ≤ Real.exp (α * (L₀ : ℝ)) := by
      calc ∑ i ∈ S_low, μ r i * Real.exp (α * (i : ℝ))
          ≤ ∑ i ∈ S_low, μ r i * Real.exp (α * (L₀ : ℝ)) := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                (by exact_mod_cast (Finset.mem_filter.mp hi).2) hα_pos.le)) (hnn_r i)
        _ = (∑ i ∈ S_low, μ r i) * Real.exp (α * (L₀ : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * Real.exp (α * (L₀ : ℝ)) := mul_le_mul_of_nonneg_right
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ => hnn_r i)).trans_eq hsum1_r) (Real.exp_pos _).le
        _ = Real.exp (α * (L₀ : ℝ)) := one_mul _
    have hhigh_le : ∑ i ∈ S_high, μ r i * Real.exp (α * (i : ℝ)) ≤
        Real.exp (2 * α) / (1 - Real.exp (-α)) := by
      have hterm : ∀ i ∈ S_high,
          μ r i * Real.exp (α * (i : ℝ)) ≤ Real.exp (2 * α) * (Real.exp (-α)) ^ i := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hir, hgt⟩
        have hi_gt : L₀ < i := not_le.mp hgt
        have hl_ge : L₀ ≤ i - 1 := by omega
        have hi_mem : i ∈ (Finset.range (r + 1)).filter (fun j => i - 1 < j) :=
          Finset.mem_filter.mpr ⟨hir, by omega⟩
        have hμ_le : μ r i ≤ Real.exp (-c_H2 * ((i - 1 : ℕ) : ℝ)) :=
          (Finset.single_le_sum (fun j _ => hnn_r j) hi_mem).trans (htail_r (i - 1) hl_ge)
        calc μ r i * Real.exp (α * (i : ℝ))
            ≤ Real.exp (-c_H2 * ((i - 1 : ℕ) : ℝ)) * Real.exp (α * (i : ℝ)) :=
              mul_le_mul_of_nonneg_right hμ_le (Real.exp_pos _).le
          _ = Real.exp (2 * α) * (Real.exp (-α)) ^ i := by
              rw [← Real.exp_add, ← Real.exp_natCast_mul, ← Real.exp_add]
              congr 1
              have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
                have h1i : 1 ≤ i := by omega
                simpa using (Nat.cast_sub (R := ℝ) h1i)
              rw [hi1]; dsimp [α]; ring
      have hgeom : Summable (fun i : ℕ => (Real.exp (-α)) ^ i) :=
        summable_geometric_of_lt_one (Real.exp_pos _).le hexp_neg_α_lt1
      calc ∑ i ∈ S_high, μ r i * Real.exp (α * (i : ℝ))
          ≤ ∑ i ∈ S_high, Real.exp (2 * α) * (Real.exp (-α)) ^ i :=
            Finset.sum_le_sum hterm
        _ = Real.exp (2 * α) * ∑ i ∈ S_high, (Real.exp (-α)) ^ i := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (2 * α) * (∑' i : ℕ, (Real.exp (-α)) ^ i) :=
            mul_le_mul_of_nonneg_left
              (hgeom.sum_le_tsum S_high (fun _ _ => pow_nonneg (Real.exp_pos _).le _))
              (Real.exp_pos _).le
        _ = Real.exp (2 * α) / (1 - Real.exp (-α)) := by
            rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hexp_neg_α_lt1, div_eq_mul_inv]
    rw [hsplit]
    dsimp [K_mgf]
    linarith
  -- Step 2: 1-step & k-step bounds on E_α, constant 1, and low-overhang cut indicator
  have hstep_one : ∀ r, 1 ≤ r → r ≤ N → ∀ m, stepOp μ r (fun _ => 1) m ≤ 1 := by
    intro r hr1 hrN m
    rcases hμ r hr1 hrN with ⟨hnn_r, hsum1_r, _, _⟩
    dsimp [stepOp]
    calc ∑ i ∈ Finset.range (r + 1), μ r i * (if max m i = 0 then 0 else 1)
        ≤ ∑ i ∈ Finset.range (r + 1), μ r i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (by split_ifs <;> norm_num) (hnn_r i)
      _ = 1 := by simp [hsum1_r]
  have hiter_one : ∀ q len, q + len ≤ N → ∀ m, iterStep μ q len (fun _ => 1) m ≤ 1 := by
    intro q len
    induction len with
    | zero => intro _ _; exact le_rfl
    | succ len ih =>
      intro hqN m
      dsimp [iterStep]
      calc stepOp μ (q + len + 1) (iterStep μ q len (fun _ => 1)) m
          ≤ stepOp μ (q + len + 1) (fun _ => 1) m := by
            rcases hμ (q + len + 1) (by omega) (by omega) with ⟨hnn_r, _, _, _⟩
            dsimp [stepOp]
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hnn_r i)
            split_ifs
            · exact le_rfl
            · exact ih (by omega) _
        _ ≤ 1 := hstep_one (q + len + 1) (by omega) (by omega) m
  have hstep_E : ∀ r, 1 ≤ r → r ≤ N → ∀ m,
      stepOp μ r E_α m ≤ Real.exp (-α) * E_α m + K_mgf := by
    intro r hr1 hrN m
    rcases hμ r hr1 hrN with ⟨hnn_r, hsum1_r, _, _⟩
    have hpt : ∀ i : ℕ, (if max m i = 0 then 0 else E_α (max m i - 1)) ≤
        Real.exp (-α) * E_α m + Real.exp (α * (i : ℝ)) := by
      intro i
      split_ifs with h0
      · positivity
      · by_cases him : i ≤ m
        · have hm_eq : max m i = m := Nat.max_eq_left him
          have hm1 : 1 ≤ m := by omega
          rw [hm_eq]
          have hexp_eq : E_α (m - 1) = Real.exp (-α) * E_α m := by
            dsimp [E_α]
            rw [← Real.exp_add, Nat.cast_sub hm1]
            congr 1; ring
          rw [hexp_eq]
          linarith [Real.exp_pos (α * (i : ℝ))]
        · have hi_eq : max m i = i := Nat.max_eq_right (le_of_not_ge him)
          rw [hi_eq]
          have hle : E_α (i - 1) ≤ Real.exp (α * (i : ℝ)) := by
            dsimp [E_α]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (by exact_mod_cast Nat.sub_le i 1) hα_pos.le)
          have : 0 ≤ Real.exp (-α) * E_α m := by positivity
          linarith
    dsimp [stepOp]
    calc ∑ i ∈ Finset.range (r + 1), μ r i * (if max m i = 0 then 0 else E_α (max m i - 1))
        ≤ ∑ i ∈ Finset.range (r + 1),
            μ r i * (Real.exp (-α) * E_α m + Real.exp (α * (i : ℝ))) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (hnn_r i)
      _ = (∑ i ∈ Finset.range (r + 1), μ r i) * (Real.exp (-α) * E_α m) +
          ∑ i ∈ Finset.range (r + 1), μ r i * Real.exp (α * (i : ℝ)) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ Real.exp (-α) * E_α m + K_mgf := by
          rw [hsum1_r, one_mul]
          linarith [hmgf_r r hr1 hrN]
  have hB_rel : B_const * (1 - Real.exp (-α)) = K_mgf :=
    div_mul_cancel₀ K_mgf h1_sub_exp_pos.ne'
  have hiter_E : ∀ q len, q + len ≤ N → ∀ m,
      iterStep μ q len E_α m ≤
        Real.exp (-α * (len : ℝ)) * E_α m +
        B_const * (1 - Real.exp (-α * (len : ℝ))) := by
    intro q len
    induction len with
    | zero =>
      intro _ m
      dsimp [iterStep]
      simp
    | succ len ih =>
      intro hqN m
      let r := q + len + 1
      rcases hμ r (by omega) (by omega) with ⟨hnn_r, _, _, _⟩
      let C_len := B_const * (1 - Real.exp (-α * (len : ℝ)))
      have hC_len_nn : 0 ≤ C_len := by
        dsimp [C_len]
        have hlen_nn : (0 : ℝ) ≤ (len : ℝ) := Nat.cast_nonneg _
        have : Real.exp (-α * (len : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith
      have hstep_ih : stepOp μ r (iterStep μ q len E_α) m ≤
          Real.exp (-α * (len : ℝ)) * stepOp μ r E_α m + C_len * stepOp μ r (fun _ => 1) m := by
        dsimp [stepOp]
        calc ∑ i ∈ Finset.range (r + 1),
              μ r i * (if max m i = 0 then 0 else iterStep μ q len E_α (max m i - 1))
            ≤ ∑ i ∈ Finset.range (r + 1),
                μ r i * (if max m i = 0 then 0 else
                  Real.exp (-α * (len : ℝ)) * E_α (max m i - 1) + C_len * 1) := by
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hnn_r i)
              split_ifs
              · exact le_rfl
              · simpa [C_len] using ih (by omega) (max m i - 1)
          _ = Real.exp (-α * (len : ℝ)) * stepOp μ r E_α m +
              C_len * stepOp μ r (fun _ => 1) m := by
              dsimp [stepOp]
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
      dsimp [iterStep]
      have hE1 := hstep_E r (by omega) (by omega) m
      have h1 := hstep_one r (by omega) (by omega) m
      have hexp : Real.exp (-α * (len : ℝ)) * Real.exp (-α) =
          Real.exp (-α * ((len + 1 : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc stepOp μ r (iterStep μ q len E_α) m
          ≤ Real.exp (-α * (len : ℝ)) * (Real.exp (-α) * E_α m + K_mgf) + C_len * 1 := by
            refine hstep_ih.trans (add_le_add
              (mul_le_mul_of_nonneg_left hE1 (Real.exp_pos _).le)
              (mul_le_mul_of_nonneg_left h1 hC_len_nn))
        _ = Real.exp (-α * ((len + 1 : ℕ) : ℝ)) * E_α m +
            B_const * (1 - Real.exp (-α * ((len + 1 : ℕ) : ℝ))) := by
            dsimp [C_len]
            rw [← hB_rel]
            calc Real.exp (-α * (len : ℝ)) * (Real.exp (-α) * E_α m + B_const * (1 - Real.exp (-α))) +
                  B_const * (1 - Real.exp (-α * (len : ℝ))) * 1
                = (Real.exp (-α * (len : ℝ)) * Real.exp (-α)) * E_α m +
                  B_const * (1 - Real.exp (-α * (len : ℝ)) * Real.exp (-α)) := by ring
              _ = Real.exp (-α * ((len + 1 : ℕ) : ℝ)) * E_α m +
                  B_const * (1 - Real.exp (-α * ((len + 1 : ℕ) : ℝ))) := by rw [hexp]
  -- Low-overhang k-step bound: for m < len, iterStep μ q len 1 m ≤ 1 - ε₀ ^ len
  have hiter_cut : ∀ q len, q + len ≤ N → ∀ m,
      iterStep μ q len (fun _ => 1) m ≤ if m < len then 1 - ε₀ ^ len else 1 := by
    intro q len
    induction len with
    | zero =>
      intro _ m
      dsimp [iterStep]; simp
    | succ len ih =>
      intro hqN m
      let r := q + len + 1
      rcases hμ r (by omega) (by omega) with ⟨hnn_r, hsum1_r, hε_r, _⟩
      have hstep_ih : stepOp μ r (iterStep μ q len (fun _ => 1)) m ≤
          stepOp μ r (fun x => if x < len then 1 - ε₀ ^ len else 1) m := by
        dsimp [stepOp]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hnn_r i)
        by_cases h0 : max m i = 0
        · rw [ite_true h0, ite_true h0]
        · rw [ite_false h0, ite_false h0]
          exact ih (by omega) (max m i - 1)
      dsimp [iterStep]
      refine hstep_ih.trans ?_
      have hpow_le1 : ε₀ ^ len ≤ 1 := pow_le_one₀ hε₀_pos.le hε₀_lt1.le
      have hsum_pos_i : ∑ i ∈ (Finset.range (r + 1)).erase 0, μ r i = 1 - μ r 0 := by
        have h0_mem : (0 : ℕ) ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
        have := Finset.add_sum_erase (Finset.range (r + 1)) (fun i => μ r i) h0_mem
        linarith
      by_cases hml : m < len + 1
      · rw [ite_true hml]
        by_cases hm0 : m = 0
        · subst hm0
          dsimp [stepOp]
          have h0_mem : (0 : ℕ) ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ h0_mem]
          simp only [Nat.max_self, ↓reduceIte, mul_zero, zero_add]
          calc ∑ i ∈ (Finset.range (r + 1)).erase 0,
                μ r i * (if max 0 i = 0 then 0 else if max 0 i - 1 < len then 1 - ε₀ ^ len else 1)
              ≤ ∑ i ∈ (Finset.range (r + 1)).erase 0, μ r i * 1 := by
                refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hnn_r i)
                split_ifs
                · norm_num
                · linarith [pow_pos hε₀_pos len]
                · exact le_rfl
            _ = 1 - μ r 0 := by simpa using hsum_pos_i
            _ ≤ 1 - ε₀ := by linarith
            _ ≤ 1 - ε₀ ^ (len + 1) := by
                have : ε₀ ^ (len + 1) ≤ ε₀ := by
                  rw [pow_succ]; exact mul_le_of_le_one_left hε₀_pos.le hpow_le1
                linarith
        · have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          have hm1_lt : m - 1 < len := by omega
          dsimp [stepOp]
          have h0_mem : (0 : ℕ) ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ h0_mem]
          have hmax0 : max m 0 = m := Nat.max_eq_left (Nat.zero_le m)
          rw [hmax0, ite_false hm0, ite_true hm1_lt]
          have herase_le : ∑ i ∈ (Finset.range (r + 1)).erase 0,
              μ r i * (if max m i = 0 then 0 else if max m i - 1 < len then 1 - ε₀ ^ len else 1) ≤
              1 - μ r 0 := by
            calc ∑ i ∈ (Finset.range (r + 1)).erase 0,
                  μ r i * (if max m i = 0 then 0 else if max m i - 1 < len then 1 - ε₀ ^ len else 1)
                ≤ ∑ i ∈ (Finset.range (r + 1)).erase 0, μ r i * 1 := by
                  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hnn_r i)
                  split_ifs
                  · norm_num
                  · linarith [pow_pos hε₀_pos len]
                  · exact le_rfl
              _ = 1 - μ r 0 := by simpa using hsum_pos_i
          calc μ r 0 * (1 - ε₀ ^ len) +
                ∑ i ∈ (Finset.range (r + 1)).erase 0,
                  μ r i * (if max m i = 0 then 0 else if max m i - 1 < len then 1 - ε₀ ^ len else 1)
              ≤ μ r 0 * (1 - ε₀ ^ len) + (1 - μ r 0) := add_le_add_right herase_le _
            _ = 1 - μ r 0 * ε₀ ^ len := by ring
            _ ≤ 1 - ε₀ ^ (len + 1) := by
                rw [pow_succ']
                nlinarith [pow_pos hε₀_pos len]
      · rw [ite_false hml]
        calc stepOp μ r (fun x => if x < len then 1 - ε₀ ^ len else 1) m
            ≤ stepOp μ r (fun _ => 1) m := by
              dsimp [stepOp]
              refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hnn_r i)
              split_ifs
              · exact le_rfl
              · linarith [pow_pos hε₀_pos len]
              · exact le_rfl
          _ ≤ 1 := hstep_one r (by omega) (by omega) m
  -- Step 3: k₀-step Lyapunov contraction iterStep μ q k₀ V m ≤ ρ * V m
  have hblock_V : ∀ q, q + k₀ ≤ N → ∀ m, iterStep μ q k₀ V m ≤ ρ * V m := by
    intro q hqN m
    have hlin : iterStep μ q k₀ V m =
        C₀ * iterStep μ q k₀ (fun _ => 1) m + iterStep μ q k₀ E_α m := by
      have hV_eq : V = fun x => (fun y => C₀ * (1 : ℝ)) x + E_α x := by
        funext x; dsimp [V]; ring
      rw [hV_eq, iterStep_add, iterStep_smul]
    rw [hlin]
    have hE_k0 : iterStep μ q k₀ E_α m ≤ Real.exp (-α * (k₀ : ℝ)) * E_α m + B_const := by
      refine (hiter_E q k₀ hqN m).trans ?_
      have : 0 ≤ B_const * Real.exp (-α * (k₀ : ℝ)) := by positivity
      linarith
    have hE_quarter : iterStep μ q k₀ E_α m ≤ (1 / 4 : ℝ) * E_α m + B_const :=
      hE_k0.trans (add_le_add_left
        (mul_le_mul_of_nonneg_right hexp_neg_k₀_le (Real.exp_pos _).le) _)
    by_cases hmk : m < k₀
    · have hcut_k0 : iterStep μ q k₀ (fun _ => 1) m ≤ 1 - ε₀ ^ k₀ := by
        simpa [hmk] using hiter_cut q k₀ hqN m
      have h1 : C₀ * iterStep μ q k₀ (fun _ => 1) m + iterStep μ q k₀ E_α m ≤
          (C₀ - B_const) + (1 / 4 : ℝ) * E_α m := by
        have hCmul : C₀ * iterStep μ q k₀ (fun _ => 1) m ≤ C₀ - 2 * B_const := by
          calc C₀ * iterStep μ q k₀ (fun _ => 1) m
              ≤ C₀ * (1 - ε₀ ^ k₀) := mul_le_mul_of_nonneg_left hcut_k0 hC₀_pos.le
            _ = C₀ - C₀ * ε₀ ^ k₀ := by ring
            _ = C₀ - 2 * B_const := by rw [hC₀_eps]
        linarith
      refine h1.trans ?_
      dsimp [V, ρ]
      have hη1 : η ≤ B_const / C₀ := min_le_left _ _
      have hηC : η * C₀ ≤ B_const := by rwa [le_div_iff₀ hC₀_pos] at hη1
      have hE_nn : 0 ≤ E_α m := (Real.exp_pos _).le
      nlinarith
    · have hm_ge : k₀ ≤ m := not_lt.mp hmk
      have hEm_ge : 4 + 4 * B_const ≤ E_α m := by
        refine hexp_k₀_ge.trans ?_
        dsimp [E_α]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hm_ge) hα_pos.le)
      have h1_le : iterStep μ q k₀ (fun _ => 1) m ≤ 1 := hiter_one q k₀ hqN m
      have hsum_le : C₀ * iterStep μ q k₀ (fun _ => 1) m + iterStep μ q k₀ E_α m ≤
          C₀ + (1 / 2 : ℝ) * E_α m := by
        nlinarith
      refine hsum_le.trans ?_
      dsimp [V, ρ]
      have hη2 : η ≤ 1 / (4 * (C₀ + 1)) := min_le_right _ _
      have hηC_quarter : η * C₀ ≤ 1 / 4 := by
        have hpos : 0 < 4 * (C₀ + 1) := by positivity
        calc η * C₀ ≤ (1 / (4 * (C₀ + 1))) * C₀ := mul_le_mul_of_nonneg_right hη2 hC₀_pos.le
          _ ≤ (1 / (4 * (C₀ + 1))) * (C₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 1 / 4 := by field_simp [show C₀ + 1 ≠ 0 by positivity]
      nlinarith
  -- Step 4: Iterate j = (N - p) / k₀ blocks from top and absorb remainder r_rem = (N - p) % k₀
  have hiter_mono_sub : ∀ q len, q + len ≤ N →
      ∀ {g₁ g₂ : ℕ → ℝ}, (∀ m, g₁ m ≤ g₂ m) →
        ∀ m, iterStep μ q len g₁ m ≤ iterStep μ q len g₂ m := by
    intro q len
    induction len with
    | zero => intro _ _ _ hle m; exact hle m
    | succ len ih =>
      intro hqN g₁ g₂ hle m
      rcases hμ (q + len + 1) (by omega) (by omega) with ⟨hnn_r, _, _, _⟩
      dsimp [iterStep, stepOp]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hnn_r i)
      split_ifs
      · exact le_rfl
      · exact ih (by omega) hle _
  have hblocks : ∀ (j q : ℕ), q + j * k₀ ≤ N →
      ∀ m, iterStep μ q (j * k₀) V m ≤ ρ ^ j * V m := by
    intro j
    induction j with
    | zero => intro q _ m; simp [iterStep]
    | succ j ih =>
      intro q hqN m
      have hlen : (j + 1) * k₀ = j * k₀ + k₀ := Nat.succ_mul j k₀
      rw [hlen, iterStep_append]
      calc iterStep μ (q + j * k₀) k₀ (iterStep μ q (j * k₀) V) m
          ≤ iterStep μ (q + j * k₀) k₀ (fun x => ρ ^ j * V x) m :=
            hiter_mono_sub (q + j * k₀) k₀ (by omega) (ih q (by omega)) m
        _ = ρ ^ j * iterStep μ (q + j * k₀) k₀ V m := iterStep_smul _ _ _ _ _ _
        _ ≤ ρ ^ j * (ρ * V m) :=
            mul_le_mul_of_nonneg_left (hblock_V (q + j * k₀) (by omega) m) (pow_nonneg hρ_pos.le j)
        _ = ρ ^ (j + 1) * V m := by rw [pow_succ]; ring
  let len := N - p
  let j := len / k₀
  let rem := len % k₀
  have hdiv_mod : rem + j * k₀ = len := by
    have := Nat.mod_add_div len k₀
    rw [mul_comm] at this
    exact this
  have h1_le_V : ∀ m, (1 : ℝ) ≤ V m := fun m => by
    dsimp [V, E_α]
    have : (1 : ℝ) ≤ Real.exp (α * (m : ℝ)) :=
      Real.one_le_exp (mul_nonneg hα_pos.le (Nat.cast_nonneg m))
    linarith
  have hsurv_le_V : survProb μ p len 0 ≤ ρ ^ j * V 0 := by
    unfold survProb
    rw [← hdiv_mod, iterStep_append]
    have hrem1 : ∀ m, iterStep μ p rem (fun _ => 1) m ≤ V m := fun m =>
      (hiter_one p rem (by omega) m).trans (h1_le_V m)
    calc iterStep μ (p + rem) (j * k₀) (iterStep μ p rem (fun _ => 1)) 0
        ≤ iterStep μ (p + rem) (j * k₀) V 0 :=
          hiter_mono_sub (p + rem) (j * k₀) (by omega) hrem1 0
      _ ≤ ρ ^ j * V 0 := hblocks j (p + rem) (by omega) 0
  have hV0 : V 0 = C₀ + 1 := by simp [V, E_α]
  have hpow_exp : ρ ^ j ≤ ρ⁻¹ * Real.exp (-c₈ * (len : ℝ)) := by
    have hrem_lt : (rem : ℝ) < (k₀ : ℝ) := by
      exact_mod_cast Nat.mod_lt len (by omega)
    have hj_ge : (len : ℝ) / (k₀ : ℝ) - 1 ≤ (j : ℝ) := by
      have hlen_eq : (len : ℝ) = (rem : ℝ) + (j : ℝ) * (k₀ : ℝ) := by exact_mod_cast hdiv_mod.symm
      rw [hlen_eq, add_div, mul_div_cancel_right₀ _ hk₀_pos_R.ne']
      have : (rem : ℝ) / (k₀ : ℝ) ≤ 1 := (div_le_one hk₀_pos_R).mpr hrem_lt.le
      linarith
    have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt1
    calc ρ ^ j
        = Real.exp ((j : ℝ) * Real.log ρ) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log hρ_pos, Real.rpow_natCast]
      _ ≤ Real.exp (((len : ℝ) / (k₀ : ℝ) - 1) * Real.log ρ) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-Real.log ρ) * Real.exp (-c₈ * (len : ℝ)) := by
          rw [← Real.exp_add]
          congr 1; dsimp [c₈]; ring
      _ = ρ⁻¹ * Real.exp (-c₈ * (len : ℝ)) := by
          rw [Real.exp_neg, Real.exp_log hρ_pos]
  calc survProb μ p len 0
      ≤ (ρ⁻¹ * Real.exp (-c₈ * (len : ℝ))) * (C₀ + 1) := by
        rw [hV0] at hsurv_le_V
        exact hsurv_le_V.trans (mul_le_mul_of_nonneg_right hpow_exp (by linarith))
    _ = C₈ * Real.exp (-c₈ * (len : ℝ)) := by
        dsimp [C₈]; ring


end IsingAnalyticMass.FixedConeRenewalInternal
