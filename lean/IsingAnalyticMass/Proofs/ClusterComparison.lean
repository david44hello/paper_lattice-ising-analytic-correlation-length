-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core
public import IsingAnalyticMass.External.RandomCurrent
public import IsingAnalyticMass.Proofs.ComplexPair
public import IsingAnalyticMass.Proofs.SpinInterpolation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section

/-!
# Lemma 3.2 (`oz:comp`) & Lemma 3.3 (`oz:cont`): Cluster-Weight Comparison and Continuity of `τ_u`
-/

namespace IsingAnalyticMass

open Filter Topology ProbabilityTheory SimpleGraph
open scoped BigOperators Nat

/-! ### Stage 1: Lattice geometric sums and infinite-volume limit of `q_graph` -/

private lemma l1NormZ_zero {d : ℕ} : l1NormZ (0 : ZLat d) = 0 := by
  simp [l1NormZ]

private lemma l1NormZ_neg {d : ℕ} (x : ZLat d) : l1NormZ (-x) = l1NormZ x := by
  simp [l1NormZ]

private lemma l1NormZ_sub_comm {d : ℕ} (x y : ZLat d) : l1NormZ (x - y) = l1NormZ (y - x) := by
  have h : y - x = -(x - y) := by abel
  rw [h, l1NormZ_neg]

private lemma l1NormZ_add_le {d : ℕ} (x y : ZLat d) : l1NormZ (x + y) ≤ l1NormZ x + l1NormZ y := by
  unfold l1NormZ
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le (x i) (y i)

private lemma natAbs_le_l1NormZ {d : ℕ} (x : ZLat d) (i : Fin d) :
    (x i).natAbs ≤ l1NormZ x :=
  Finset.single_le_sum (f := fun j : Fin d => (x j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma mem_box_iff {d n : ℕ} {x : ZLat d} :
    x ∈ box d n ↔ ∀ i : Fin d, (x i).natAbs ≤ n := by
  unfold box
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc]
  omega

private lemma zero_mem_box (d n : ℕ) : (0 : ZLat d) ∈ box d n := by
  rw [mem_box_iff]; intro _; simp

private lemma box_mono {d : ℕ} {n m : ℕ} (hnm : n ≤ m) : box d n ⊆ box d m := by
  intro x hx
  rw [mem_box_iff] at hx ⊢
  exact fun i => (hx i).trans hnm

private lemma sum_Icc_pow_natAbs (R : ℕ) {r : ℝ} (hr1 : r ≠ 1) :
    ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), r ^ k.natAbs =
      (1 + r - 2 * r ^ (R + 1)) / (1 - r) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  induction R with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      Int.natAbs_zero, pow_zero, zero_add, pow_one]
    field_simp [h1r]; ring
  | succ R ih =>
    have hdisj1 : -((R + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
      rw [Finset.mem_Icc]; push_cast; omega
    have hdisj2 : ((R + 1 : ℕ) : ℤ) ∉ insert (-((R + 1 : ℕ) : ℤ)) (Finset.Icc (-(R : ℤ)) (R : ℤ)) := by
      rw [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    have hset : Finset.Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) =
        insert ((R + 1 : ℕ) : ℤ) (insert (-((R + 1 : ℕ) : ℤ)) (Finset.Icc (-(R : ℤ)) (R : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hset, Finset.sum_insert hdisj2, Finset.sum_insert hdisj1, ih,
      Int.natAbs_neg, Int.natAbs_natCast]
    field_simp [h1r]; ring

private lemma sum_exp_neg_l1NormZ_le {d : ℕ} (F : Finset (ZLat d)) (z : ZLat d)
    {c : ℝ} (hc : 0 < c) :
    ∑ y ∈ F, Real.exp (-c * (l1NormZ (z - y) : ℝ)) ≤
      ((1 + Real.exp (-c)) / (1 - Real.exp (-c))) ^ d := by
  let F' : Finset (ZLat d) := F.image (fun y => z - y)
  have hinj : Function.Injective (fun y : ZLat d => z - y) := fun a b h => by
    have : z - (z - a) = z - (z - b) := congrArg (z - ·) h
    simpa using this
  have hshift : ∑ y ∈ F, Real.exp (-c * (l1NormZ (z - y) : ℝ)) =
      ∑ w ∈ F', Real.exp (-c * (l1NormZ w : ℝ)) := by
    dsimp [F']
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  rw [hshift]
  let R : ℕ := F'.sup (fun w => Finset.univ.sup (fun i : Fin d => (w i).natAbs))
  have hsub : F' ⊆ box d R := by
    intro w hw
    rw [mem_box_iff]
    intro i
    exact le_trans (Finset.le_sup (f := fun j : Fin d => (w j).natAbs) (Finset.mem_univ i))
      (Finset.le_sup (f := fun u : ZLat d => Finset.univ.sup (fun j : Fin d => (u j).natAbs)) hw)
  let r : ℝ := Real.exp (-c)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_pos : 0 < 1 - r := by linarith
  calc ∑ w ∈ F', Real.exp (-c * (l1NormZ w : ℝ))
      ≤ ∑ w ∈ box d R, Real.exp (-c * (l1NormZ w : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
    _ = ∑ w ∈ box d R, ∏ i : Fin d, r ^ (w i).natAbs := by
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold l1NormZ
        rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [r]
        rw [← Real.exp_natCast_mul, mul_comm]
    _ = ∏ _i : Fin d, ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), r ^ k.natAbs := by
        unfold box
        exact Finset.sum_prod_piFinset (Finset.Icc (-(R : ℤ)) (R : ℤ))
          (fun (_ : Fin d) (k : ℤ) => r ^ k.natAbs)
    _ = ((1 + r - 2 * r ^ (R + 1)) / (1 - r)) ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          sum_Icc_pow_natAbs R hr_lt1.ne]
    _ ≤ ((1 + r) / (1 - r)) ^ d := by
        apply pow_le_pow_left₀
        · rw [← sum_Icc_pow_natAbs R hr_lt1.ne]
          exact Finset.sum_nonneg fun _ _ => pow_nonneg hr_pos.le _
        · apply div_le_div_of_nonneg_right _ h1r_pos.le
          have : 0 ≤ 2 * r ^ (R + 1) := mul_nonneg (by norm_num) (pow_nonneg hr_pos.le _)
          linarith

private lemma Z_tilde_pos {d : ℕ} (V : Finset (ZLat d)) (J : Matrix V V ℝ) (h : ℝ) :
    0 < Z_tilde V J h :=
  mul_pos (pow_pos (by norm_num) _) (isingPartition_pos _ _ _)

private lemma q_graph_pos {d : ℕ} (V : Finset (ZLat d)) (u : ℝ × ℝ) (S : Finset (ZLat d)) :
    0 < q_graph V u S :=
  sq_pos_of_pos (div_pos (Z_tilde_pos _ _ _) (Z_tilde_pos _ _ _))

private lemma Z_tilde_translate {d : ℕ} (V : Finset (ZLat d)) (x : ZLat d) (β h : ℝ) :
    Z_tilde (V.image (· + x)) (β • nnAdj (V.image (· + x))) h =
      Z_tilde V (β • nnAdj V) h := by
  let V' := V.image (· + x)
  have hinj : Function.Injective (fun v : ZLat d => v + x) := fun a b hab => add_right_cancel hab
  have hcard : V'.card = V.card := Finset.card_image_of_injective V hinj
  let eV : V ≃ V' :=
    { toFun := fun v => ⟨v.1 + x, Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩
      invFun := fun w => ⟨w.1 - x, by
        rcases Finset.mem_image.mp w.2 with ⟨v, hv, hvw⟩
        have : w.1 - x = v := by rw [← hvw]; abel
        rwa [this]⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun w => Subtype.ext (by simp) }
  let eCfg : (V' → Bool) ≃ (V → Bool) := Equiv.arrowCongr eV.symm (Equiv.refl Bool)
  unfold Z_tilde
  rw [hcard]
  congr 1
  let _ : Fintype (V' → Bool) := Fintype.ofFinite _
  let _ : Fintype (V → Bool) := Fintype.ofFinite _
  rw [isingPartition_eq_tsum, isingPartition_eq_tsum, tsum_fintype, tsum_fintype]
  refine Fintype.sum_equiv eCfg _ _ fun ω => ?_
  simp only [isingBoltzmannWeight_def, isingHamiltonian_def]
  have hcoup : ∑ i : V', ∑ j : V', (β • nnAdj V') i j * isingSpin (ω i) * isingSpin (ω j) =
      ∑ a : V, ∑ b : V, (β • nnAdj V) a b * isingSpin (eCfg ω a) * isingSpin (eCfg ω b) := by
    refine Fintype.sum_equiv eV.symm _ _ fun i => ?_
    refine Fintype.sum_equiv eV.symm _ _ fun j => ?_
    have hnn : isNearestNeighbor i.1 j.1 ↔ isNearestNeighbor (eV.symm i).1 (eV.symm j).1 := by
      unfold isNearestNeighbor
      have hsub : i.1 - j.1 = (eV.symm i).1 - (eV.symm j).1 := by dsimp [eV]; abel
      rw [hsub]
    have hi : eCfg ω (eV.symm i) = ω i := by simp [eCfg]
    have hj : eCfg ω (eV.symm j) = ω j := by simp [eCfg]
    rw [hi, hj]
    simp only [Matrix.smul_apply, nnAdj, smul_eq_mul, hnn]
  have hfield : ∑ i : V', h * isingSpin (ω i) = ∑ a : V, h * isingSpin (eCfg ω a) :=
    Fintype.sum_equiv eV.symm _ _ fun i => by simp [eCfg]
  rw [hcoup, hfield]

private lemma q_graph_translate {d : ℕ} (V S : Finset (ZLat d)) (u : ℝ × ℝ) (x : ZLat d) :
    q_graph (V.image (· + x)) u (S.image (· + x)) = q_graph V u S := by
  have hinj : Function.Injective (fun v : ZLat d => v + x) := fun a b hab => add_right_cancel hab
  have hsdiff : V.image (· + x) \ S.image (· + x) = (V \ S).image (· + x) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hnot⟩
      exact ⟨v, ⟨hv, fun hvS => hnot ⟨v, hvS, rfl⟩⟩, rfl⟩
    · rintro ⟨v, ⟨hvV, hvS⟩, rfl⟩
      refine ⟨⟨v, hvV, rfl⟩, ?_⟩
      rintro ⟨v', hv'S, heq⟩
      exact hvS (hinj heq ▸ hv'S)
  unfold q_graph
  rw [hsdiff, Z_tilde_translate (V \ S) x u.1 u.2, Z_tilde_translate V x u.1 u.2]

private lemma q_graph_subset_log_diff_le {d : ℕ} (ext : ExternalIsingInputs d)
    {β_min β_max h_min h_max : ℝ}
    (hβ0 : 0 < β_min) (hβ : β_min ≤ β_max) (hh0 : 0 < h_min) (hh : h_min ≤ h_max)
    {u : ℝ × ℝ} (huβ : β_min ≤ u.1 ∧ u.1 ≤ β_max) (huh : h_min ≤ u.2 ∧ u.2 ≤ h_max)
    {S V₁ V₂ : Finset (ZLat d)} (hSV₁ : S ⊆ V₁) (hV₁V₂ : V₁ ⊆ V₂)
    {K : ℕ} (hK2 : 2 ≤ K)
    (hdist : ∀ z ∈ S, ∀ y ∈ V₂ \ V₁, K ≤ l1NormZ (z - y)) :
    let a : ℝ := Real.log (Real.cosh h_min)
    let C_int : ℝ := 8 * (d : ℝ) ^ 2 * β_max ^ 2 * (1 + Real.exp a) ^ 2
    |Real.log (q_graph V₁ u S) - Real.log (q_graph V₂ u S)| ≤
      C_int * (S.card : ℝ) * ((1 + Real.exp (-(a / 2))) / (1 - Real.exp (-(a / 2)))) ^ d *
        Real.exp (-(a / 2) * (K : ℝ)) := by
  intro a C_int
  have hcosh_gt1 : 1 < Real.cosh h_min := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hexp : 1 < Real.exp h_min := Real.one_lt_exp_iff.mpr hh0
    have hp : 0 < Real.exp h_min := Real.exp_pos h_min
    have hsq : 0 < (Real.exp h_min - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : Real.exp h_min + (Real.exp h_min)⁻¹ - 2 = (Real.exp h_min - 1) ^ 2 / Real.exp h_min := by
      field_simp [hp.ne']; ring
    linarith [div_pos hsq hp]
  have ha_pos : 0 < a := Real.log_pos hcosh_gt1
  have ha2_pos : 0 < a / 2 := half_pos ha_pos
  have hpart3 := (lemma_3_1_spin_interpolation ext hβ0 hβ hh0 hh V₂ huβ huh).2.2.2
    S (V₂ \ V₁) (hSV₁.trans hV₁V₂) Finset.sdiff_subset
    (fun z hz y hy => lt_of_lt_of_le (by omega : 1 < K) (hdist z hz y hy))
  have hset1 : V₂ \ (S ∪ (V₂ \ V₁)) = V₁ \ S := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hw2, hnot⟩ => ⟨by tauto, fun hwS => hnot (Or.inl hwS)⟩,
      fun ⟨hw1, hwS⟩ => ⟨hV₁V₂ hw1, fun h => h.elim hwS (fun ⟨_, hn1⟩ => hn1 hw1)⟩⟩
  have hset2 : V₂ \ (V₂ \ V₁) = V₁ := by
    ext w
    simp only [Finset.mem_sdiff]
    exact ⟨fun ⟨_, hnot⟩ => by tauto, fun hw1 => ⟨hV₁V₂ hw1, fun ⟨_, hn1⟩ => hn1 hw1⟩⟩
  have hratio : q_graph V₂ u (S ∪ (V₂ \ V₁)) / (q_graph V₂ u S * q_graph V₂ u (V₂ \ V₁)) =
      q_graph V₁ u S / q_graph V₂ u S := by
    unfold q_graph
    have hZ1 : Z_tilde (V₂ \ (S ∪ (V₂ \ V₁))) (u.1 • nnAdj (V₂ \ (S ∪ (V₂ \ V₁)))) u.2 =
        Z_tilde (V₁ \ S) (u.1 • nnAdj (V₁ \ S)) u.2 := by rw [hset1]
    have hZ2 : Z_tilde (V₂ \ (V₂ \ V₁)) (u.1 • nnAdj (V₂ \ (V₂ \ V₁))) u.2 =
        Z_tilde V₁ (u.1 • nnAdj V₁) u.2 := by rw [hset2]
    rw [hZ1, hZ2]
    have hne1 : Z_tilde V₁ (u.1 • nnAdj V₁) u.2 ≠ 0 := (Z_tilde_pos _ _ _).ne'
    have hne2 : Z_tilde V₂ (u.1 • nnAdj V₂) u.2 ≠ 0 := (Z_tilde_pos _ _ _).ne'
    have hne3 : Z_tilde (V₂ \ S) (u.1 • nnAdj (V₂ \ S)) u.2 ≠ 0 := (Z_tilde_pos _ _ _).ne'
    field_simp [hne1, hne2, hne3]
  rw [hratio, Real.log_div (q_graph_pos V₁ u S).ne' (q_graph_pos V₂ u S).ne'] at hpart3
  refine hpart3.trans ?_
  have hC_nn : 0 ≤ C_int := by dsimp [C_int]; positivity
  calc C_int * ∑ z ∈ S, ∑ y ∈ V₂ \ V₁, Real.exp (-a * (l1NormZ (z - y) : ℝ))
      ≤ C_int * ∑ _z ∈ S,
          Real.exp (-(a / 2) * (K : ℝ)) *
            ((1 + Real.exp (-(a / 2))) / (1 - Real.exp (-(a / 2)))) ^ d := by
        apply mul_le_mul_of_nonneg_left _ hC_nn
        refine Finset.sum_le_sum fun z hz => ?_
        calc ∑ y ∈ V₂ \ V₁, Real.exp (-a * (l1NormZ (z - y) : ℝ))
            ≤ ∑ y ∈ V₂ \ V₁, Real.exp (-(a / 2) * (K : ℝ)) *
                Real.exp (-(a / 2) * (l1NormZ (z - y) : ℝ)) := by
              refine Finset.sum_le_sum fun y hy => ?_
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hKL : (K : ℝ) ≤ (l1NormZ (z - y) : ℝ) := by exact_mod_cast hdist z hz y hy
              nlinarith [ha2_pos, hKL]
          _ = Real.exp (-(a / 2) * (K : ℝ)) *
                ∑ y ∈ V₂ \ V₁, Real.exp (-(a / 2) * (l1NormZ (z - y) : ℝ)) := by
              rw [← Finset.mul_sum]
          _ ≤ Real.exp (-(a / 2) * (K : ℝ)) *
                ((1 + Real.exp (-(a / 2))) / (1 - Real.exp (-(a / 2)))) ^ d :=
              mul_le_mul_of_nonneg_left (sum_exp_neg_l1NormZ_le (V₂ \ V₁) z ha2_pos)
                (Real.exp_pos _).le
    _ = C_int * (S.card : ℝ) * ((1 + Real.exp (-(a / 2))) / (1 - Real.exp (-(a / 2)))) ^ d *
          Real.exp (-(a / 2) * (K : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma tendsto_q_graph_and_translate {d : ℕ} (ext : ExternalIsingInputs d)
    {β_min β_max h_min h_max : ℝ}
    (hβ0 : 0 < β_min) (hβ : β_min ≤ β_max) (hh0 : 0 < h_min) (hh : h_min ≤ h_max)
    (S : Finset (ZLat d)) {u : ℝ × ℝ}
    (huβ : β_min ≤ u.1 ∧ u.1 ≤ β_max) (huh : h_min ≤ u.2 ∧ u.2 ≤ h_max) :
    Tendsto (fun n : ℕ => q_graph (box d n) u S) atTop (nhds (q_inf d u S)) ∧
    0 < q_inf d u S ∧
    ∀ x : ZLat d, q_inf d u (S.image (· + x)) = q_inf d u S := by
  let a : ℝ := Real.log (Real.cosh h_min)
  have hcosh_gt1 : 1 < Real.cosh h_min := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hexp : 1 < Real.exp h_min := Real.one_lt_exp_iff.mpr hh0
    have hp : 0 < Real.exp h_min := Real.exp_pos h_min
    have hsq : 0 < (Real.exp h_min - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : Real.exp h_min + (Real.exp h_min)⁻¹ - 2 = (Real.exp h_min - 1) ^ 2 / Real.exp h_min := by
      field_simp [hp.ne']; ring
    linarith [div_pos hsq hp]
  have ha_pos : 0 < a := Real.log_pos hcosh_gt1
  have ha2_pos : 0 < a / 2 := half_pos ha_pos
  have h_exists_lim : ∀ T : Finset (ZLat d),
      ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => q_graph (box d n) u T) atTop (nhds L) := by
    intro T
    let rT : ℕ := T.sup (fun z => Finset.univ.sup (fun i : Fin d => (z i).natAbs))
    have hT_box : ∀ z ∈ T, ∀ i : Fin d, (z i).natAbs ≤ rT := fun z hz i =>
      le_trans (Finset.le_sup (f := fun j : Fin d => (z j).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun w : ZLat d => Finset.univ.sup (fun j : Fin d => (w j).natAbs)) hz)
    let C_int : ℝ := 8 * (d : ℝ) ^ 2 * β_max ^ 2 * (1 + Real.exp a) ^ 2
    let M : ℝ := C_int * (T.card : ℝ) *
      ((1 + Real.exp (-(a / 2))) / (1 - Real.exp (-(a / 2)))) ^ d
    let N₀ : ℕ := rT + 2
    let f : ℕ → ℝ := fun k => Real.log (q_graph (box d (k + N₀)) u T)
    let b : ℕ → ℝ := fun k => M * Real.exp (-(a / 2) * ((k + 3 : ℕ) : ℝ))
    have hdist_f : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → dist (f k₁) (f k₂) ≤ b k₁ := by
      intro k₁ k₂ hk
      rw [Real.dist_eq]
      have hT_sub : T ⊆ box d (k₁ + N₀) := by
        intro z hz; rw [mem_box_iff]; intro i
        exact (hT_box z hz i).trans (by dsimp [N₀]; omega)
      have hbox_sub : box d (k₁ + N₀) ⊆ box d (k₂ + N₀) := box_mono (by omega)
      have hK_dist : ∀ z ∈ T, ∀ y ∈ box d (k₂ + N₀) \ box d (k₁ + N₀),
          k₁ + 3 ≤ l1NormZ (z - y) := by
        intro z hz y hy
        have hynot : y ∉ box d (k₁ + N₀) := (Finset.mem_sdiff.mp hy).2
        rw [mem_box_iff] at hynot
        push Not at hynot
        rcases hynot with ⟨i, hi⟩
        have hzi : (z i).natAbs ≤ rT := hT_box z hz i
        have hle1 : (y i).natAbs ≤ (z i - y i).natAbs + (z i).natAbs := by
          have : y i = -(z i - y i) + z i := by ring
          calc (y i).natAbs = (-(z i - y i) + z i).natAbs := congrArg Int.natAbs this
            _ ≤ (-(z i - y i)).natAbs + (z i).natAbs := Int.natAbs_add_le _ _
            _ = (z i - y i).natAbs + (z i).natAbs := by rw [Int.natAbs_neg]
        have hle2 : (z i - y i).natAbs ≤ l1NormZ (z - y) := natAbs_le_l1NormZ (z - y) i
        dsimp [N₀] at hi
        omega
      exact q_graph_subset_log_diff_le ext hβ0 hβ hh0 hh huβ huh hT_sub hbox_sub (by omega) hK_dist
    have hb_tendsto : Tendsto b atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => -(a / 2) * ((k + 3 : ℕ) : ℝ)) atTop atBot := by
        have hnat : Tendsto (fun k : ℕ => ((k + 3 : ℕ) : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
        exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith [ha2_pos]) hnat
      simpa [b, mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul M
    have hcauchy : CauchySeq f := cauchySeq_of_le_tendsto_0' b hdist_f hb_tendsto
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨L_log, hL_log⟩
    have hexp_f : Tendsto (fun k : ℕ => q_graph (box d (k + N₀)) u T) atTop (nhds (Real.exp L_log)) := by
      have hcomp := (Real.continuous_exp.tendsto L_log).comp hL_log
      refine hcomp.congr fun k => ?_
      dsimp [f]
      exact Real.exp_log (q_graph_pos _ _ _)
    exact ⟨Real.exp L_log, Real.exp_pos L_log, (tendsto_add_atTop_iff_nat N₀).mp hexp_f⟩
  rcases h_exists_lim S with ⟨LS, hLS_pos, hLS_tendsto⟩
  have hqS_eq : q_inf d u S = LS := hLS_tendsto.limUnder_eq
  refine ⟨hqS_eq ▸ hLS_tendsto, hqS_eq ▸ hLS_pos, fun x => ?_⟩
  let S' := S.image (· + x)
  rcases h_exists_lim S' with ⟨LS', hLS'_pos, hLS'_tendsto⟩
  have hqS'_eq : q_inf d u S' = LS' := hLS'_tendsto.limUnder_eq
  rw [hqS'_eq, hqS_eq]
  let rx : ℕ := Finset.univ.sup (fun i : Fin d => (x i).natAbs)
  have hrx : ∀ i : Fin d, (x i).natAbs ≤ rx := fun i =>
    Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
  let rS' : ℕ := S'.sup (fun z => Finset.univ.sup (fun i : Fin d => (z i).natAbs))
  have hS'_box : ∀ z ∈ S', ∀ i : Fin d, (z i).natAbs ≤ rS' := fun z hz i =>
    le_trans (Finset.le_sup (f := fun j : Fin d => (z j).natAbs) (Finset.mem_univ i))
      (Finset.le_sup (f := fun w : ZLat d => Finset.univ.sup (fun j : Fin d => (w j).natAbs)) hz)
  let N₁ : ℕ := rx + rS' + 2
  let C_int : ℝ := 8 * (d : ℝ) ^ 2 * β_max ^ 2 * (1 + Real.exp a) ^ 2
  let M' : ℝ := C_int * (S'.card : ℝ) *
    ((1 + Real.exp (-(a / 2))) / (1 - Real.exp (-(a / 2)))) ^ d
  have hlog_diff_tendsto :
      Tendsto (fun k : ℕ => Real.log (q_graph (box d (k + N₁)) u S) -
        Real.log (q_graph (box d (k + N₁ + rx)) u S')) atTop (nhds 0) := by
    have hbound : ∀ k : ℕ,
        |Real.log (q_graph (box d (k + N₁)) u S) -
          Real.log (q_graph (box d (k + N₁ + rx)) u S')| ≤
        M' * Real.exp (-(a / 2) * ((k + 2 : ℕ) : ℝ)) := by
      intro k
      let V₁ := (box d (k + N₁)).image (· + x)
      let V₂ := box d (k + N₁ + rx)
      have htr : q_graph V₁ u S' = q_graph (box d (k + N₁)) u S :=
        q_graph_translate (box d (k + N₁)) S u x
      rw [← htr]
      have hS'_V₁ : S' ⊆ V₁ := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hwS, rfl⟩
        refine Finset.mem_image.mpr ⟨w, ?_, rfl⟩
        rw [mem_box_iff]; intro i
        have h1 : (w i + x i).natAbs ≤ rS' := hS'_box (w + x) hz i
        have h2 : (x i).natAbs ≤ rx := hrx i
        have h3 : (w i).natAbs ≤ (w i + x i).natAbs + (-(x i)).natAbs := by
          have : w i = (w i + x i) + (-(x i)) := by ring
          exact (congrArg Int.natAbs this).le.trans (Int.natAbs_add_le _ _)
        rw [Int.natAbs_neg] at h3
        dsimp [N₁]; omega
      have hV₁_V₂ : V₁ ⊆ V₂ := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        rw [mem_box_iff] at hw ⊢
        intro i
        have h1 := hw i
        have h2 := hrx i
        have h3 := Int.natAbs_add_le (w i) (x i)
        exact h3.trans (by omega)
      have hK_dist : ∀ z ∈ S', ∀ y ∈ V₂ \ V₁, k + 2 ≤ l1NormZ (z - y) := by
        intro z hz y hy
        have hynot : y ∉ V₁ := (Finset.mem_sdiff.mp hy).2
        have hyx_not : y - x ∉ box d (k + N₁) := by
          intro hmem
          apply hynot
          refine Finset.mem_image.mpr ⟨y - x, hmem, by abel⟩
        rw [mem_box_iff] at hyx_not
        push Not at hyx_not
        rcases hyx_not with ⟨i, hi⟩
        have hzi : (z i).natAbs ≤ rS' := hS'_box z hz i
        have hxi : (x i).natAbs ≤ rx := hrx i
        have htri : (y i - x i).natAbs ≤ (z i - y i).natAbs + (z i).natAbs + (x i).natAbs := by
          have : y i - x i = (-(z i - y i) + z i) + (-x i) := by ring
          calc (y i - x i).natAbs = ((-(z i - y i) + z i) + (-x i)).natAbs := congrArg Int.natAbs this
            _ ≤ (-(z i - y i) + z i).natAbs + (-x i).natAbs := Int.natAbs_add_le _ _
            _ ≤ (-(z i - y i)).natAbs + (z i).natAbs + (-x i).natAbs :=
                Nat.add_le_add_right (Int.natAbs_add_le _ _) _
            _ = (z i - y i).natAbs + (z i).natAbs + (x i).natAbs := by
                rw [Int.natAbs_neg, Int.natAbs_neg]
        have hle2 : (z i - y i).natAbs ≤ l1NormZ (z - y) := natAbs_le_l1NormZ (z - y) i
        dsimp [N₁] at hi
        omega
      exact q_graph_subset_log_diff_le ext hβ0 hβ hh0 hh huβ huh hS'_V₁ hV₁_V₂ (by omega) hK_dist
    have hzero : Tendsto (fun k : ℕ => M' * Real.exp (-(a / 2) * ((k + 2 : ℕ) : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => -(a / 2) * ((k + 2 : ℕ) : ℝ)) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith [ha2_pos])
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul M'
    exact squeeze_zero_norm (fun k => by simpa [Real.norm_eq_abs] using hbound k) hzero
  have hlog1 : Tendsto (fun k : ℕ => Real.log (q_graph (box d (k + N₁)) u S)) atTop
      (nhds (Real.log LS)) :=
    ((Real.continuousAt_log hLS_pos.ne').tendsto).comp
      ((tendsto_add_atTop_iff_nat N₁).mpr hLS_tendsto)
  have hlog2 : Tendsto (fun k : ℕ => Real.log (q_graph (box d (k + N₁ + rx)) u S')) atTop
      (nhds (Real.log LS')) := by
    simp_rw [add_assoc]
    exact ((Real.continuousAt_log hLS'_pos.ne').tendsto).comp
      ((tendsto_add_atTop_iff_nat (N₁ + rx)).mpr hLS'_tendsto)
  have hdiff_lim : Real.log LS - Real.log LS' = 0 :=
    tendsto_nhds_unique (hlog1.sub hlog2) hlog_diff_tendsto
  have hlog_eq : Real.log LS' = Real.log LS := by linarith
  calc LS' = Real.exp (Real.log LS') := (Real.exp_log hLS'_pos).symm
    _ = Real.exp (Real.log LS) := by rw [hlog_eq]
    _ = LS := Real.exp_log hLS_pos

/-! ### Stage 2: Ghost random-current representation, cluster decomposition, and volume tail -/

private lemma SpatialCluster_ext {d : ℕ} {C₁ C₂ : SpatialCluster d}
    (hv : C₁.verts = C₂.verts) (he : C₁.edges = C₂.edges) : C₁ = C₂ := by
  cases C₁; cases C₂; simp only [SpatialCluster.mk.injEq]; exact ⟨hv, he⟩

private lemma cluster_l1NormZ_lt_card {d : ℕ} (C : SpatialCluster d)
    (h0 : (0 : ZLat d) ∈ C.verts) {y : ZLat d} (hy : y ∈ C.verts) :
    l1NormZ y < C.verts.card := by
  have hwalk := C.connected 0 h0 y hy
  have hrange : ∀ z : ZLat d,
      Relation.ReflTransGen (fun a b => s(a, b) ∈ C.edges) 0 z →
      Finset.range (l1NormZ z + 1) ⊆ C.verts.image l1NormZ := by
    intro z hz
    induction hz with
    | refl =>
      rw [l1NormZ_zero, zero_add, Finset.range_one]
      intro m hm
      rw [Finset.mem_singleton.mp hm, ← l1NormZ_zero]
      exact Finset.mem_image_of_mem l1NormZ h0
    | @tail b c _ hbc ih =>
      rcases C.edges_valid s(b, c) hbc with ⟨u, v, heq, hu, hv, hnn⟩
      rw [Sym2.eq_iff] at heq
      have hc_mem : c ∈ C.verts := by rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have hnn_bc : isNearestNeighbor b c := by
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnn
        · exact isNearestNeighbor_symm hnn
      have hstep : l1NormZ c ≤ l1NormZ b + 1 := by
        have hadd : c = (c - b) + b := by abel
        calc l1NormZ c = l1NormZ ((c - b) + b) := congrArg l1NormZ hadd
          _ ≤ l1NormZ (c - b) + l1NormZ b := l1NormZ_add_le (c - b) b
          _ = l1NormZ b + 1 := by
              have h1 : l1NormZ (c - b) = 1 := isNearestNeighbor_symm hnn_bc
              omega
      intro m hm
      rw [Finset.mem_range] at hm
      by_cases hmb : m ≤ l1NormZ b
      · exact ih (Finset.mem_range.mpr (Nat.lt_succ_of_le hmb))
      · have hmc : m = l1NormZ c := by omega
        rw [hmc]
        exact Finset.mem_image_of_mem l1NormZ hc_mem
  have hsub := hrange y hwalk
  have hcard1 : (Finset.range (l1NormZ y + 1)).card ≤ (C.verts.image l1NormZ).card :=
    Finset.card_le_card hsub
  rw [Finset.card_range] at hcard1
  have hcard2 : (C.verts.image l1NormZ).card ≤ C.verts.card := Finset.card_image_le
  omega

private lemma cluster_verts_subset_box {d : ℕ} (C : SpatialCluster d)
    (h0 : (0 : ZLat d) ∈ C.verts) {K : ℕ} (hK : C.verts.card ≤ K) :
    C.verts ⊆ box d K := by
  intro y hy
  rw [mem_box_iff]
  intro i
  have h1 : (y i).natAbs ≤ l1NormZ y := natAbs_le_l1NormZ y i
  have h2 : l1NormZ y < C.verts.card := cluster_l1NormZ_lt_card C h0 hy
  omega

private noncomputable def clustersInFinset {d : ℕ} (V : Finset (ZLat d)) :
    Finset (SpatialCluster d) :=
  open Classical in
  (V.powerset ×ˢ (spatialEdges V).powerset).biUnion fun p =>
    if h : p.1.Nonempty ∧
           (∀ e ∈ p.2, ∃ x y : ZLat d, e = s(x, y) ∧ x ∈ p.1 ∧ y ∈ p.1 ∧ isNearestNeighbor x y) ∧
           (∀ x ∈ p.1, ∀ y ∈ p.1, Relation.ReflTransGen (fun a b => s(a, b) ∈ p.2) x y)
    then {⟨p.1, p.2, h.1, h.2.1, h.2.2⟩}
    else ∅

private lemma mem_clustersInFinset_iff {d : ℕ} (V : Finset (ZLat d)) (C : SpatialCluster d) :
    C ∈ clustersInFinset V ↔ C.verts ⊆ V := by
  classical
  unfold clustersInFinset
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hC⟩
    split_ifs at hC with h
    · rw [Finset.mem_singleton] at hC
      rw [hC]
      exact Finset.mem_powerset.mp (Finset.mem_product.mp hp).1
    · exact (Finset.notMem_empty C hC).elim
  · intro hCV
    have hEV : C.edges ⊆ spatialEdges V := by
      intro e he
      rcases C.edges_valid e he with ⟨x, y, rfl, hx, hy, hnn⟩
      have hne : x ≠ y := fun hxy => isNearestNeighbor_irrefl x (hxy ▸ hnn)
      unfold spatialEdges
      exact Finset.mem_image.mpr ⟨(x, y),
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hCV hx, hCV hy, hne⟩, hnn⟩, rfl⟩
    refine ⟨(C.verts, C.edges),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hCV, Finset.mem_powerset.mpr hEV⟩, ?_⟩
    dsimp only
    split_ifs with h
    · rw [Finset.mem_singleton]
    · exact (h ⟨C.verts_nonempty, C.edges_valid, C.connected⟩).elim

private abbrev GhostSpEdge {d : ℕ} (W : Finset (ZLat d)) : Type :=
  {e : Sym2 W // e ∈ (inducedNN W).edgeFinset}

private abbrev GhostEdge {d : ℕ} (W : Finset (ZLat d)) : Type :=
  GhostSpEdge W ⊕ W

private def ghostSpEnds {d : ℕ} (W : Finset (ZLat d)) : GhostSpEdge W → Sym2 (Option W) :=
  fun e => e.1.map some

private def ghostGhEnds {d : ℕ} (W : Finset (ZLat d)) : W → Sym2 (Option W) :=
  fun v => s(some v, none)

private def ghostEnds {d : ℕ} (W : Finset (ZLat d)) : GhostEdge W → Sym2 (Option W) :=
  Sum.elim (ghostSpEnds W) (ghostGhEnds W)

private def ghostCoupling {d : ℕ} (W : Finset (ZLat d)) (u : ℝ × ℝ) : GhostEdge W → ℝ :=
  Sum.elim (fun _ => u.1) (fun _ => u.2)

private lemma multigraphBoltzmannWeight_flipConfig {V' E' : Type*} [Fintype E']
    (ends' : E' → Sym2 V') (J' : E' → ℝ) (τ : V' → Bool) :
    multigraphBoltzmannWeight ends' J' (flipConfig τ) =
      multigraphBoltzmannWeight ends' J' τ := by
  simp only [multigraphBoltzmannWeight_def]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  exact Sym2.ind (fun a b => by simp [flipConfig]) (ends' e)

private lemma multigraphBoltzmannWeight_ghost_extendTrue {d : ℕ} (W : Finset (ZLat d))
    (u : ℝ × ℝ) (σ : W → Bool) :
    multigraphBoltzmannWeight (ghostEnds W) (ghostCoupling W u)
      (fun w => Option.casesOn w true σ) =
    isingBoltzmannWeight 1 (u.1 • nnAdj W) (fun _ => u.2) σ := by
  simp only [multigraphBoltzmannWeight_def, isingBoltzmannWeight_def, isingHamiltonian_def,
    ghostEnds, ghostCoupling, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  congr 1
  have hgh : ∑ v : W, u.2 *
      Sym2.lift ⟨fun x y => isingSpin (Option.casesOn x true σ) *
        isingSpin (Option.casesOn y true σ), fun _ _ => mul_comm _ _⟩ (ghostGhEnds W v) =
      ∑ v : W, u.2 * isingSpin (σ v) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [ghostGhEnds]
  have hsp : ∑ e : GhostSpEdge W, u.1 *
      Sym2.lift ⟨fun x y => isingSpin (Option.casesOn x true σ) *
        isingSpin (Option.casesOn y true σ), fun _ _ => mul_comm _ _⟩ (ghostSpEnds W e) =
      (1 / 2 : ℝ) * ∑ a : W, ∑ b : W,
        (u.1 • nnAdj W) a b * isingSpin (σ a) * isingSpin (σ b) := by
    let pairs : Finset (W × W) :=
      Finset.univ.filter (fun p : W × W => isNearestNeighbor p.1.1 p.2.1)
    have h1 : ∑ a : W, ∑ b : W, (u.1 • nnAdj W) a b * isingSpin (σ a) * isingSpin (σ b) =
        ∑ p ∈ pairs, u.1 * (isingSpin (σ p.1) * isingSpin (σ p.2)) := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]
      split_ifs <;> ring
    rw [h1]
    have hmap : ∀ p ∈ pairs, s(p.1, p.2) ∈ (inducedNN W).edgeFinset := by
      intro p hp
      rw [SimpleGraph.mem_edgeFinset]
      exact (Finset.mem_filter.mp hp).2
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum, ← Finset.sum_coe_sort (inducedNN W).edgeFinset]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases e with ⟨e_val, he⟩
    refine Sym2.ind (fun a b he_mem => ?_) e_val he
    have hadj : isNearestNeighbor a.1 b.1 := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he_mem
      exact he_mem
    have hab : a ≠ b := fun h => isNearestNeighbor_irrefl a.1 (h ▸ hadj)
    have hfib : pairs.filter (fun p : W × W => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, pairs, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
      exact ⟨And.right, fun h => h.elim
        (fun ⟨hx, hy⟩ => ⟨hx ▸ hy ▸ hadj, Or.inl ⟨hx, hy⟩⟩)
        (fun ⟨hx, hy⟩ => ⟨hx ▸ hy ▸ isNearestNeighbor_symm hadj, Or.inr ⟨hx, hy⟩⟩)⟩
    rw [hfib, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1)]
    change u.1 * (isingSpin (σ a) * isingSpin (σ b)) =
      (1 / 2 : ℝ) * (u.1 * (isingSpin (σ a) * isingSpin (σ b)) +
        u.1 * (isingSpin (σ b) * isingSpin (σ a)))
    ring
  rw [hsp, hgh]
  ring

private lemma sum_ghost_even_sources {d : ℕ} (W : Finset (ZLat d)) (u : ℝ × ℝ)
    {A : Finset (Option W)} (hA : Even A.card) :
    (2 : ℝ) ^ W.card * currentPartition (ghostEnds W) (ghostCoupling W u) A =
      ∑ σ : W → Bool, isingSpinProd A (fun w => Option.casesOn w true σ) *
        isingBoltzmannWeight 1 (u.1 • nnAdj W) (fun _ => u.2) σ := by
  let _ : Fintype (Option W → Bool) := Fintype.ofFinite _
  have h1 := sum_isingSpinProd_mul_multigraphBoltzmannWeight (ghostEnds W) (ghostCoupling W u) A
  change (∑ τ : Option W → Bool,
    isingSpinProd A τ * multigraphBoltzmannWeight (ghostEnds W) (ghostCoupling W u) τ) = _ at h1
  let eOpt : ((W → Bool) × Bool) ≃ (Option W → Bool) :=
    { toFun := fun p => if p.2 then (fun w => Option.casesOn w true p.1)
                        else flipConfig (fun w => Option.casesOn w true p.1)
      invFun := fun τ => (if τ none then (fun v => τ (some v)) else (fun v => !(τ (some v))), τ none)
      left_inv := fun ⟨σ, b⟩ => by
        cases b <;> simp [flipConfig]
      right_inv := fun τ => by
        funext w
        cases h : τ none <;> cases w <;> simp [h, flipConfig] }
  rw [← eOpt.sum_comp, Fintype.sum_prod_type] at h1
  have hpair : ∀ σ : W → Bool,
      ∑ b : Bool, isingSpinProd A (eOpt (σ, b)) *
        multigraphBoltzmannWeight (ghostEnds W) (ghostCoupling W u) (eOpt (σ, b)) =
      2 * (isingSpinProd A (fun w => Option.casesOn w true σ) *
        isingBoltzmannWeight 1 (u.1 • nnAdj W) (fun _ => u.2) σ) := by
    intro σ
    rw [Fintype.sum_bool]
    dsimp [eOpt]
    rw [isingSpinProd_flipConfig, hA.neg_one_pow, one_mul,
      multigraphBoltzmannWeight_flipConfig, multigraphBoltzmannWeight_ghost_extendTrue]
    ring
  simp_rw [hpair, ← Finset.mul_sum, Fintype.card_option, Fintype.card_coe, pow_succ] at h1
  dsimp only [Option.casesOn] at h1 ⊢
  linarith [h1]

private lemma currentPartition_ghost_empty_eq_Z_tilde {d : ℕ} (W : Finset (ZLat d)) (u : ℝ × ℝ) :
    currentPartition (ghostEnds W) (ghostCoupling W u) ∅ =
      Z_tilde W (u.1 • nnAdj W) u.2 := by
  have h := sum_ghost_even_sources W u (A := ∅) Even.zero
  simp only [isingSpinProd_empty, one_mul] at h
  have hpart : ∑ σ : W → Bool, isingBoltzmannWeight 1 (u.1 • nnAdj W) (fun _ => u.2) σ =
      isingPartition 1 (u.1 • nnAdj W) (fun _ => u.2) := by
    rw [isingPartition_eq_tsum, tsum_fintype]
  rw [hpart] at h
  unfold Z_tilde
  rw [inv_pow]
  have h2pos : (2 : ℝ) ^ W.card ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [h2pos]
  linarith [h]

private lemma isingExpect_single_eq_ghost_div {d : ℕ} (W : Finset (ZLat d)) (u : ℝ × ℝ) (v : W) :
    isingExpect 1 (u.1 • nnAdj W) (fun _ => u.2) (isingSpinProd {v}) =
      currentPartition (ghostEnds W) (ghostCoupling W u) {some v, none} /
        currentPartition (ghostEnds W) (ghostCoupling W u) ∅ := by
  have hne : (some v : Option W) ≠ none := Option.some_ne_none v
  have hcard : ({some v, none} : Finset (Option W)).card = 2 := Finset.card_pair hne
  have hev : Even ({some v, none} : Finset (Option W)).card := by rw [hcard]; exact even_two
  have hnum := sum_ghost_even_sources W u hev
  have hden := sum_ghost_even_sources W u (A := ∅) Even.zero
  simp only [isingSpinProd_empty, one_mul] at hden
  have hspin : ∀ σ : W → Bool,
      isingSpinProd ({some v, none} : Finset (Option W)) (fun w => Option.casesOn w true σ) =
        isingSpinProd {v} σ := by
    intro σ
    rw [isingSpinProd_def, Finset.prod_pair hne, isingSpinProd_singleton]
    simp
  simp_rw [hspin] at hnum
  rw [isingExpect_eq_tsum, isingPartition_eq_tsum, tsum_fintype, tsum_fintype]
  have hcomm : (∑ ω : W → Bool, isingBoltzmannWeight 1 (u.1 • nnAdj W) (fun _ => u.2) ω *
      isingSpinProd {v} ω) =
      ∑ σ : W → Bool, isingSpinProd {v} σ *
        isingBoltzmannWeight 1 (u.1 • nnAdj W) (fun _ => u.2) σ :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm, ← hnum, ← hden, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]

private lemma isingExpect_pair_eq_ghost_div {d : ℕ} (W : Finset (ZLat d)) (u : ℝ × ℝ) (v w : W) :
    isingExpect 1 (u.1 • nnAdj W) (fun _ => u.2)
      (fun σ => isingSpinProd {v} σ * isingSpinProd {w} σ) =
      currentPartition (ghostEnds W) (ghostCoupling W u)
        (symmDiff ({some v, none} : Finset (Option W)) {some w, none}) /
      currentPartition (ghostEnds W) (ghostCoupling W u) ∅ := by
  let D : Finset (Option W) := symmDiff ({some v, none} : Finset (Option W)) {some w, none}
  have hD_eq : D = if v = w then ∅ else {some v, some w} := by
    by_cases hvw : v = w
    · subst hvw; simp [D]
    · rw [ite_eq_right_iff.mpr fun h => (hvw h).elim]
      ext z
      simp only [D, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      cases z with
      | none => simp
      | some u' =>
        simp only [Option.some.injEq, reduceCtorEq, or_false]
        by_cases huv : u' = v <;> by_cases huw : u' = w <;> simp_all
  have hev : Even D.card := by
    rw [hD_eq]
    by_cases hvw : v = w
    · simp [hvw]
    · simp only [hvw, ↓reduceIte]
      rw [Finset.card_pair (fun h => hvw (Option.some.inj h))]
      exact even_two
  have hnum := sum_ghost_even_sources W u hev
  have hden := sum_ghost_even_sources W u (A := ∅) Even.zero
  simp only [isingSpinProd_empty, one_mul] at hden
  have hspin : ∀ σ : W → Bool,
      isingSpinProd D (fun z => Option.casesOn z true σ) =
        isingSpinProd {v} σ * isingSpinProd {w} σ := by
    intro σ
    rw [hD_eq, isingSpinProd_singleton, isingSpinProd_singleton]
    by_cases hvw : v = w
    · subst hvw
      simp only [↓reduceIte, isingSpinProd_empty]
      have hsq := isingSpin_sq (σ v)
      linarith [sq (isingSpin (σ v))]
    · simp only [hvw, ↓reduceIte, isingSpinProd_def,
        Finset.prod_pair (fun h => hvw (Option.some.inj h))]
  simp_rw [hspin] at hnum
  rw [isingExpect_eq_tsum, isingPartition_eq_tsum, tsum_fintype, tsum_fintype]
  have hcomm : (∑ ω : W → Bool, isingBoltzmannWeight 1 (u.1 • nnAdj W) (fun _ => u.2) ω *
      (isingSpinProd {v} ω * isingSpinProd {w} ω)) =
      ∑ σ : W → Bool, (isingSpinProd {v} σ * isingSpinProd {w} σ) *
        isingBoltzmannWeight 1 (u.1 • nnAdj W) (fun _ => u.2) σ :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm, ← hnum, ← hden, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]

private lemma summable_double_ghost_norm {d : ℕ} (W : Finset (ZLat d)) (u : ℝ × ℝ) :
    Summable fun p : (GhostEdge W → ℕ) × (GhostEdge W → ℕ) =>
      ‖currentWeight (ghostCoupling W u) p.1 * currentWeight (ghostCoupling W u) p.2‖ := by
  have h1 := summable_currentWeight_norm (ghostCoupling W u)
  exact (summable_mul_of_summable_norm
    (h1.congr fun _ => (Real.norm_of_nonneg (norm_nonneg _)).symm)
    (h1.congr fun _ => (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr
    fun _ => (norm_mul _ _).symm

open Classical in
private lemma Z_tilde_sq_mul_spinCov_eq_doubleCurrent {d : ℕ} (V : Finset (ZLat d))
    (u : ℝ × ℝ) (x₀ x₁ : V) :
    (Z_tilde V (u.1 • nnAdj V) u.2) ^ 2 *
      isingSpinCov 1 (u.1 • nnAdj V) (fun _ => u.2) {x₀} {x₁} =
    ∑' p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ),
      if currentSources (ghostEnds V) p.1 = ∅ ∧
         currentSources (ghostEnds V) p.2 =
           symmDiff ({some x₀, none} : Finset (Option V)) {some x₁, none} ∧
         ¬ (doubleCurrentOpenGraph (ghostEnds V) p.1 p.2).Reachable (some x₀) none
      then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
      else 0 := by
  classical
  let ends := ghostEnds V
  let J := ghostCoupling V u
  let A : Finset (Option V) := {some x₀, none}
  let B : Finset (Option V) := {some x₁, none}
  have hZ : currentPartition ends J ∅ = Z_tilde V (u.1 • nnAdj V) u.2 :=
    currentPartition_ghost_empty_eq_Z_tilde V u
  have hZne : currentPartition ends J ∅ ≠ 0 := by
    rw [hZ]; exact (Z_tilde_pos _ _ _).ne'
  rw [isingSpinCov_def, isingExpect_pair_eq_ghost_div, isingExpect_single_eq_ghost_div,
    isingExpect_single_eq_ghost_div, ← hZ]
  have halg : currentPartition ends J ∅ ^ 2 *
      (currentPartition ends J (symmDiff A B) / currentPartition ends J ∅ -
        (currentPartition ends J A / currentPartition ends J ∅) *
        (currentPartition ends J B / currentPartition ends J ∅)) =
      currentPartition ends J ∅ * currentPartition ends J (symmDiff A B) -
        currentPartition ends J A * currentPartition ends J B := by
    field_simp [hZne]
  rw [halg]
  have hprod : currentPartition ends J ∅ * currentPartition ends J (symmDiff A B) =
      ∑' p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ),
        if currentSources ends p.1 = ∅ ∧ currentSources ends p.2 = symmDiff A B
        then currentWeight J p.1 * currentWeight J p.2 else 0 := by
    rw [currentPartition_def, currentPartition_def,
      tsum_mul_tsum_of_summable_norm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => by split_ifs <;> simp)
          (summable_currentWeight_norm J))
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => by split_ifs <;> simp)
          (summable_currentWeight_norm J))]
    refine tsum_congr fun p => ?_
    by_cases h1 : currentSources ends p.1 = ∅ <;>
      by_cases h2 : currentSources ends p.2 = symmDiff A B <;> simp [h1, h2]
  have hsw := switching_lemma ends J A B
  have hsw' : currentPartition ends J A * currentPartition ends J B =
      ∑' p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ),
        if currentSources ends p.1 = ∅ ∧ currentSources ends p.2 = symmDiff A B ∧
           (doubleCurrentOpenGraph ends p.1 p.2).Reachable (some x₀) none
        then currentWeight J p.1 * currentWeight J p.2 else 0 := by
    rw [hsw, ← (Equiv.prodComm (GhostEdge V → ℕ) (GhostEdge V → ℕ)).tsum_eq]
    refine tsum_congr fun ⟨p1, p2⟩ => ?_
    have hgraph : doubleCurrentOpenGraph ends p2 p1 = doubleCurrentOpenGraph ends p1 p2 := by
      simp only [doubleCurrentOpenGraph_def, add_comm]
    have heven_iff : IsEvenComponentIntersect (doubleCurrentOpenGraph ends p2 p1) A ↔
        (doubleCurrentOpenGraph ends p1 p2).Reachable (some x₀) none := by
      rw [hgraph]
      exact isEvenComponentIntersect_pair_iff _ (Option.some_ne_none x₀)
    have hconv : ∀ (P : Prop) (d1 d2 : Decidable P) (a b : ℝ),
        @ite ℝ P d1 a b = @ite ℝ P d2 a b :=
      fun _ d1 d2 _ _ => by cases Subsingleton.elim d1 d2; rfl
    change @ite ℝ (currentSources ends p2 = symmDiff A B ∧
        currentSources ends p1 = ∅ ∧
        IsEvenComponentIntersect (doubleCurrentOpenGraph ends p2 p1) A)
      (Classical.dec _) (currentWeight J p2 * currentWeight J p1) 0 = _
    rw [hconv _ (Classical.dec _) inferInstance]
    by_cases hR : currentSources ends p1 = ∅ ∧ currentSources ends p2 = symmDiff A B ∧
        (doubleCurrentOpenGraph ends p1 p2).Reachable (some x₀) none
    · have hL : currentSources ends p2 = symmDiff A B ∧ currentSources ends p1 = ∅ ∧
          IsEvenComponentIntersect (doubleCurrentOpenGraph ends p2 p1) A :=
        ⟨hR.2.1, hR.1, heven_iff.mpr hR.2.2⟩
      rw [ite_eq_left_iff.mpr fun h => (h hL).elim, ite_eq_left_iff.mpr fun h => (h hR).elim]
      exact mul_comm (currentWeight J p2) (currentWeight J p1)
    · have hL : ¬ (currentSources ends p2 = symmDiff A B ∧ currentSources ends p1 = ∅ ∧
          IsEvenComponentIntersect (doubleCurrentOpenGraph ends p2 p1) A) :=
        fun h => hR ⟨h.2.1, h.1, heven_iff.mp h.2.2⟩
      rw [ite_eq_right_iff.mpr fun h => (hL h).elim, ite_eq_right_iff.mpr fun h => (hR h).elim]
  have hs1 : Summable fun p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ) =>
      if currentSources ends p.1 = ∅ ∧ currentSources ends p.2 = symmDiff A B
      then currentWeight J p.1 * currentWeight J p.2 else 0 :=
    Summable.of_norm_bounded (summable_double_ghost_norm V u) fun _ => by
      split_ifs
      · exact le_rfl
      · simp only [norm_zero]; exact norm_nonneg _
  have hs2 : Summable fun p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ) =>
      if currentSources ends p.1 = ∅ ∧ currentSources ends p.2 = symmDiff A B ∧
         (doubleCurrentOpenGraph ends p.1 p.2).Reachable (some x₀) none
      then currentWeight J p.1 * currentWeight J p.2 else 0 :=
    Summable.of_norm_bounded (summable_double_ghost_norm V u) fun _ => by
      split_ifs
      · exact le_rfl
      · simp only [norm_zero]; exact norm_nonneg _
  rw [hprod, hsw', ← hs1.tsum_sub hs2]
  refine tsum_congr fun p => ?_
  by_cases h1 : currentSources ends p.1 = ∅
  · by_cases h2 : currentSources ends p.2 = symmDiff A B
    · by_cases h3 : (doubleCurrentOpenGraph ends p.1 p.2).Reachable (some x₀) none
      · simp [ends, J, A, B, h1, h2, h3]
      · simp [ends, J, A, B, h1, h2, h3]
    · simp [ends, A, B, h1, h2]
  · simp [ends, A, B, h1]

/-! #### Multi-edge zero tolerance via `currentPartition_zero_edge_le_div_cosh` -/

private lemma currentPartition_subtype_compl {W E' : Type*} [Fintype W] [Fintype E']
    [DecidableEq W] [DecidableEq E']
    (ends' : E' → Sym2 W) (J' : E' → ℝ) (A' : Finset W) (S : Finset E') :
    currentPartition (fun e : {e : E' // e ∉ S} => ends' e.1)
      (fun e : {e : E' // e ∉ S} => J' e.1) A' =
    ∑' n : E' → ℕ, if currentSources ends' n = A' ∧ (∀ e ∈ S, n e = 0)
      then currentWeight J' n else 0 := by
  classical
  let E_sub := {e : E' // e ∉ S}
  let extZero (m : E_sub → ℕ) : E' → ℕ := fun e => if h : e ∉ S then m ⟨e, h⟩ else 0
  have hinj : Function.Injective extZero := by
    intro m₁ m₂ h
    funext ⟨e, he⟩
    have h1 := congrFun h e
    simpa [extZero, he] using h1
  have hsrc : ∀ m : E_sub → ℕ,
      currentSources ends' (extZero m) =
        currentSources (fun e : E_sub => ends' e.1) m := by
    intro m; ext x
    simp only [mem_currentSources_iff, currentDegree_def]
    have hsum : ∑ e : E', extZero m e * edgeIncidence x (ends' e) =
        ∑ e : E_sub, m e * edgeIncidence x (ends' e.1) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun e : E' => e ∉ S))
        (Finset.subset_univ _) (fun e _ he => by
          have heS : e ∈ S := by simpa using he
          simp [extZero, heS])]
      refine Finset.sum_bij (fun e he => (⟨e, (Finset.mem_filter.mp he).2⟩ : E_sub))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
        (fun e he => by simp [extZero, (Finset.mem_filter.mp he).2])
    rw [hsum]
  have hwt : ∀ m : E_sub → ℕ,
      currentWeight J' (extZero m) = currentWeight (fun e : E_sub => J' e.1) m := by
    intro m
    simp only [currentWeight_def]
    rw [← Finset.prod_subset (s₁ := Finset.univ.filter (fun e : E' => e ∉ S))
      (Finset.subset_univ _) (fun e _ he => by
        have heS : e ∈ S := by simpa using he
        simp [extZero, heS])]
    refine Finset.prod_bij (fun e he => (⟨e, (Finset.mem_filter.mp he).2⟩ : E_sub))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩)
      (fun e he => by simp [extZero, (Finset.mem_filter.mp he).2])
  rw [currentPartition_def]
  symm
  refine (Function.Injective.tsum_eq hinj ?_).symm.trans ?_
  · intro n hn
    have hn' : currentSources ends' n = A' ∧ ∀ e ∈ S, n e = 0 := by
      by_contra hnot; simp [hnot] at hn
    refine ⟨fun e => n e.1, ?_⟩
    funext e
    by_cases he : e ∉ S
    · simp [extZero, he]
    · have heS : e ∈ S := by simpa using he
      simp [extZero, heS, hn'.2 e heS]
  · refine tsum_congr fun m => ?_
    have hz : ∀ e ∈ S, extZero m e = 0 := fun e he => by simp [extZero, he]
    rw [hsrc m, hwt m]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 h1.1).elim
    · exact (h1 ⟨h2, hz⟩).elim
    · rfl

private lemma currentPartition_zero_finset_le {W E' : Type*} [Fintype W] [Fintype E']
    [DecidableEq W] [DecidableEq E']
    (ends' : E' → Sym2 W) {J' : E' → ℝ} (hJ' : ∀ e, 0 ≤ J' e)
    (A' : Finset W) (F : Finset E') :
    (∑' n : E' → ℕ, if currentSources ends' n = A' ∧ (∀ e ∈ F, n e = 0)
      then currentWeight J' n else 0) ≤
    currentPartition ends' J' A' / ∏ e ∈ F, Real.cosh (J' e) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      Finset.prod_empty, div_one, ← currentPartition_def, le_rfl]
  | @insert e₀ S he₀ ih =>
    rw [← currentPartition_subtype_compl ends' J' A' (insert e₀ S), Finset.prod_insert he₀]
    let E_S := {e : E' // e ∉ S}
    have hstep := currentPartition_zero_edge_le_div_cosh
      (fun e : E_S => ends' e.1) (J := fun e : E_S => J' e.1) (fun e => hJ' e.1) A' ⟨e₀, he₀⟩
    have hsub_eq : currentPartition (fun e : {e : E' // e ∉ insert e₀ S} => ends' e.1)
        (fun e : {e : E' // e ∉ insert e₀ S} => J' e.1) A' =
      ∑' m : E_S → ℕ, if currentSources (fun e : E_S => ends' e.1) m = A' ∧ m ⟨e₀, he₀⟩ = 0
        then currentWeight (fun e : E_S => J' e.1) m else 0 := by
      have h2 := currentPartition_subtype_compl (fun e : E_S => ends' e.1)
        (fun e : E_S => J' e.1) A' ({⟨e₀, he₀⟩} : Finset E_S)
      have h2' : currentPartition (fun e : {e : E_S // e ∉ ({⟨e₀, he₀⟩} : Finset E_S)} => ends' e.1.1)
          (fun e : {e : E_S // e ∉ ({⟨e₀, he₀⟩} : Finset E_S)} => J' e.1.1) A' =
          ∑' m : E_S → ℕ, if currentSources (fun e : E_S => ends' e.1) m = A' ∧ m ⟨e₀, he₀⟩ = 0
            then currentWeight (fun e : E_S => J' e.1) m else 0 := by
        refine h2.trans (tsum_congr fun m => ?_)
        simp only [Finset.mem_singleton, forall_eq]
      rw [← h2']
      let equivSub : {e : E' // e ∉ insert e₀ S} ≃ {e : E_S // e ∉ ({⟨e₀, he₀⟩} : Finset E_S)} :=
        { toFun := fun x => ⟨⟨x.1, fun h => x.2 (Finset.mem_insert_of_mem h)⟩, by
            simp only [Finset.mem_singleton]
            exact fun h => x.2 (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h)))⟩
          invFun := fun y => ⟨y.1.1, fun h => by
            rcases Finset.mem_insert.mp h with heq | hS
            · exact y.2 (Finset.mem_singleton.mpr (Subtype.ext heq))
            · exact y.1.2 hS⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let equivArr : ({e : E_S // e ∉ ({⟨e₀, he₀⟩} : Finset E_S)} → ℕ) ≃
          ({e : E' // e ∉ insert e₀ S} → ℕ) :=
        Equiv.arrowCongr equivSub.symm (Equiv.refl ℕ)
      rw [currentPartition_def, currentPartition_def, ← equivArr.tsum_eq]
      refine tsum_congr fun m => ?_
      have hsrc_eq : currentSources (fun e : {e : E' // e ∉ insert e₀ S} => ends' e.1) (equivArr m) =
          currentSources (fun e => ends' e.1.1) m := by
        ext x; simp only [mem_currentSources_iff, currentDegree_def]
        have hs : ∑ e : {e : E' // e ∉ insert e₀ S}, equivArr m e * edgeIncidence x (ends' e.1) =
            ∑ e : {e : E_S // e ∉ ({⟨e₀, he₀⟩} : Finset E_S)}, m e * edgeIncidence x (ends' e.1.1) :=
          Fintype.sum_equiv equivSub _ _ fun e => by simp [equivArr, equivSub]
        rw [hs]
      have hwt_eq : currentWeight (fun e : {e : E' // e ∉ insert e₀ S} => J' e.1) (equivArr m) =
          currentWeight (fun e => J' e.1.1) m := by
        simp only [currentWeight_def]
        exact Fintype.prod_equiv equivSub _ _ fun e => by simp [equivArr, equivSub]
      rw [hsrc_eq, hwt_eq]
    rw [hsub_eq]
    calc (∑' m : E_S → ℕ, if currentSources (fun e : E_S => ends' e.1) m = A' ∧ m ⟨e₀, he₀⟩ = 0
            then currentWeight (fun e : E_S => J' e.1) m else 0)
        ≤ currentPartition (fun e : E_S => ends' e.1) (fun e : E_S => J' e.1) A' /
            Real.cosh (J' e₀) := hstep
      _ ≤ (currentPartition ends' J' A' / ∏ e ∈ S, Real.cosh (J' e)) / Real.cosh (J' e₀) := by
          rw [currentPartition_subtype_compl ends' J' A' S]
          exact div_le_div_of_nonneg_right ih (Real.cosh_pos _).le
      _ = currentPartition ends' J' A' / (Real.cosh (J' e₀) * ∏ e ∈ S, Real.cosh (J' e)) := by
          rw [div_div, mul_comm (∏ e ∈ S, Real.cosh (J' e)) (Real.cosh (J' e₀))]

/-! #### Infinite product / parity-class helper for `a_cluster` -/

private def parityClass (k : ℕ) : Fin 3 :=
  if k = 0 then 0 else if Odd k then 1 else 2

private lemma tsum_parityClass_pow_div_factorial (β : ℝ) (s : Fin 3) :
    (∑' k : ℕ, if parityClass k = s then β ^ k / (k ! : ℝ) else 0) =
      edgeParityWeight β s := by
  have hexp_summ : Summable fun k : ℕ => ‖β ^ k / (k ! : ℝ)‖ :=
    (NormedSpace.expSeries_div_hasSum_exp |β|).summable.congr fun k => by
      have hnn : (0 : ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hnn]
  fin_cases s
  · -- s = 0
    dsimp only
    rw [tsum_eq_single 0]
    · simp [parityClass, edgeParityWeight]
    · intro k hk
      have hne : parityClass k ≠ 0 := by
        unfold parityClass
        rw [ite_eq_right_iff.mpr fun h => (hk h).elim]
        split_ifs <;> decide
      simp [hne]
  · -- s = 1
    dsimp only
    have hcongr : (fun k : ℕ => if parityClass k = (1 : Fin 3) then β ^ k / (k ! : ℝ) else 0) =
        fun k : ℕ => if Odd k then β ^ k / (k ! : ℝ) else 0 := by
      funext k
      by_cases hk0 : k = 0
      · subst hk0; simp [parityClass]
      · unfold parityClass
        rw [ite_eq_right_iff.mpr fun h => (hk0 h).elim]
        by_cases ho : Odd k <;> simp [ho]
    change (∑' k : ℕ, if parityClass k = (1 : Fin 3) then β ^ k / (k ! : ℝ) else 0) = Real.sinh β
    rw [hcongr, tsum_odd_pow_div_factorial_eq_sinh]
  · -- s = 2
    dsimp only
    have h1 : Summable fun k : ℕ => if k = 0 then β ^ k / (k ! : ℝ) else 0 :=
      Summable.of_norm_bounded hexp_summ fun k => by
        split_ifs <;> [exact le_rfl; exact le_trans (by simp) (norm_nonneg _)]
    have h2 : Summable fun k : ℕ => if parityClass k = (2 : Fin 3) then β ^ k / (k ! : ℝ) else 0 :=
      Summable.of_norm_bounded hexp_summ fun k => by
        split_ifs <;> [exact le_rfl; exact le_trans (by simp) (norm_nonneg _)]
    have hadd : (fun k : ℕ => if Even k then β ^ k / (k ! : ℝ) else 0) =
        fun k : ℕ => (if k = 0 then β ^ k / (k ! : ℝ) else 0) +
          (if parityClass k = (2 : Fin 3) then β ^ k / (k ! : ℝ) else 0) := by
      funext k
      by_cases hk0 : k = 0
      · subst hk0; simp [parityClass]
      · unfold parityClass
        rw [ite_eq_right_iff.mpr fun h => (hk0 h).elim]
        by_cases ho : Odd k
        · have hne : ¬ Even k := Nat.not_even_iff_odd.mpr ho
          simp [hk0, ho, hne]
        · have hev : Even k := Nat.not_odd_iff_even.mp ho
          simp [hk0, ho, hev]
    have hcosh := tsum_even_pow_div_factorial_eq_cosh β
    rw [hadd, h1.tsum_add h2, tsum_eq_single 0 (fun k hk => by simp [hk])] at hcosh
    simp only [↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hcosh
    change (∑' k : ℕ, if parityClass k = (2 : Fin 3) then β ^ k / (k ! : ℝ) else 0) =
      Real.cosh β - 1
    linarith [hcosh]

private def finConsEquiv (m : ℕ) : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) :=
  ⟨fun n => (n 0, fun i => n i.succ), fun p => Fin.cons p.1 p.2,
   fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i, fun ⟨_, _⟩ => Prod.ext rfl rfl⟩

private lemma summable_fin_prod_norm_local :
    ∀ {m : ℕ} (f : Fin m → ℕ → ℝ), (∀ i, Summable fun k : ℕ => ‖f i k‖) →
      Summable fun n : Fin m → ℕ => ‖∏ i : Fin m, f i (n i)‖
  | 0, _, _ => (hasSum_fintype _).summable
  | m + 1, f, hf =>
    ((finConsEquiv m).summable_iff.mpr (summable_mul_of_summable_norm
      ((hf 0).congr fun _ => (Real.norm_of_nonneg (norm_nonneg _)).symm)
      ((summable_fin_prod_norm_local (fun i => f i.succ) (fun i => hf i.succ)).congr fun _ =>
        (Real.norm_of_nonneg (norm_nonneg _)).symm))).congr fun n => by
      change ‖f 0 (n 0)‖ * ‖∏ i : Fin m, f i.succ (n i.succ)‖ = _
      rw [← norm_mul, Fin.prod_univ_succ]

private lemma tsum_fin_prod_local :
    ∀ {m : ℕ} (f : Fin m → ℕ → ℝ), (∀ i, Summable fun k : ℕ => ‖f i k‖) →
      ∑' n : Fin m → ℕ, ∏ i : Fin m, f i (n i) = ∏ i : Fin m, ∑' k : ℕ, f i k
  | 0, _, _ => by rw [tsum_fintype]; simp
  | m + 1, f, hf => by
    rw [show (fun n : Fin (m + 1) → ℕ => ∏ i : Fin (m + 1), f i (n i)) =
        fun n => (fun p : ℕ × (Fin m → ℕ) => f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i))
          (finConsEquiv m n) from funext fun _ => Fin.prod_univ_succ _,
      (finConsEquiv m).tsum_eq (fun p => f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i)),
      ← tsum_mul_tsum_of_summable_norm (hf 0)
        (summable_fin_prod_norm_local (fun i => f i.succ) (fun i => hf i.succ)),
      tsum_fin_prod_local (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

private lemma summable_pi_prod_norm_local {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i, Summable fun k : ℕ => ‖f i k‖) :
    Summable fun n : ι → ℕ => ‖∏ i : ι, f i (n i)‖ := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  exact ((Equiv.arrowCongr e (Equiv.refl ℕ)).summable_iff.mpr
    (summable_fin_prod_norm_local (fun i => f (e.symm i)) (fun i => hf (e.symm i)))).congr fun n => by
      change ‖∏ i : Fin (Fintype.card ι), f (e.symm i) (n (e.symm i))‖ = _
      rw [e.symm.prod_comp (fun i => f i (n i))]

private lemma tsum_pi_prod_local {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ)
    (hf : ∀ i, Summable fun k : ℕ => ‖f i k‖) :
    ∑' n : ι → ℕ, ∏ i : ι, f i (n i) = ∏ i : ι, ∑' k : ℕ, f i k := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  let eA : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  have h1 : (∑' n : ι → ℕ, ∏ i : ι, f i (n i)) =
      ∑' n : ι → ℕ, (fun m : Fin (Fintype.card ι) → ℕ => ∏ i, f (e.symm i) (m i)) (eA n) :=
    tsum_congr fun n => (e.symm.prod_comp (fun i => f i (n i))).symm
  rw [h1, eA.tsum_eq (fun m : Fin (Fintype.card ι) → ℕ => ∏ i, f (e.symm i) (m i)),
    tsum_fin_prod_local _ (fun i => hf (e.symm i))]
  exact e.symm.prod_comp (fun i => ∑' k : ℕ, f i k)

private lemma tsum_parityClass_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ℝ) (P : (ι → Fin 3) → Prop) [DecidablePred P] :
    (∑' f : ι → ℕ, if P (fun i => parityClass (f i))
      then ∏ i : ι, β ^ (f i) / ((f i)! : ℝ) else 0) =
    ∑ c : ι → Fin 3, if P c then ∏ i : ι, edgeParityWeight β (c i) else 0 := by
  have hexp_summ : Summable fun k : ℕ => ‖β ^ k / (k ! : ℝ)‖ :=
    (NormedSpace.expSeries_div_hasSum_exp |β|).summable.congr fun k => by
      have hnn : (0 : ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hnn]
  have hpt : ∀ f : ι → ℕ,
      (if P (fun i => parityClass (f i)) then ∏ i : ι, β ^ (f i) / ((f i)! : ℝ) else 0) =
      ∑ c : ι → Fin 3, if P c then
        (∏ i : ι, if parityClass (f i) = c i then β ^ (f i) / ((f i)! : ℝ) else 0) else 0 := by
    intro f
    symm
    rw [Finset.sum_eq_single (fun i => parityClass (f i))]
    · split_ifs <;> simp
    · intro c _ hne
      have hex : ∃ i : ι, parityClass (f i) ≠ c i := by
        by_contra hall; push Not at hall; exact hne (funext fun i => (hall i).symm)
      rcases hex with ⟨i₀, hi₀⟩
      split_ifs
      · exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hpt]
  have hsumm_c : ∀ c : ι → Fin 3, Summable fun f : ι → ℕ =>
      if P c then (∏ i : ι, if parityClass (f i) = c i then β ^ (f i) / ((f i)! : ℝ) else 0) else 0 := by
    intro c
    refine Summable.of_norm_bounded (summable_pi_prod_norm_local
      (fun _ k => β ^ k / (k ! : ℝ)) (fun _ => hexp_summ)) fun f => ?_
    by_cases hPc : P c
    · simp only [hPc, ↓reduceIte, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
        split_ifs
        · exact le_rfl
        · simp only [norm_zero]; exact norm_nonneg _
    · simp only [hPc, ↓reduceIte, norm_zero]
      exact norm_nonneg _
  rw [Summable.tsum_finsetSum fun c _ => hsumm_c c]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hPc : P c
  · simp only [hPc, ↓reduceIte]
    have hsumm_i : ∀ i : ι,
        Summable fun k : ℕ => ‖if parityClass k = c i then β ^ k / (k ! : ℝ) else 0‖ :=
      fun i => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by
          split_ifs
          · exact le_rfl
          · simp only [norm_zero]; exact norm_nonneg (β ^ k / (k ! : ℝ)))
        hexp_summ
    rw [tsum_pi_prod_local
      (fun i k => if parityClass k = c i then β ^ k / (k ! : ℝ) else 0) hsumm_i]
    exact Finset.prod_congr rfl fun i _ => tsum_parityClass_pow_div_factorial β (c i)
  · simp [hPc]

/-! #### Cluster event decomposition and finite-volume expansion + tail -/

private def IsClusterCurrentPair {d : ℕ} (V : Finset (ZLat d)) (x₀ x₁ : V)
    (C : SpatialCluster d) (p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ)) : Prop :=
  C.verts ⊆ V ∧
  (0 : ZLat d) ∈ C.verts ∧
  x₁.1 ∈ C.verts ∧
  currentSources (ghostEnds V) p.1 = ∅ ∧
  currentSources (ghostEnds V) p.2 =
    symmDiff ({some x₀, none} : Finset (Option V)) {some x₁, none} ∧
  (∀ e : GhostSpEdge V,
    if e.1.map Subtype.val ∈ C.edges then 0 < p.1 (Sum.inl e) + p.2 (Sum.inl e)
    else if ∃ v ∈ e.1, v.1 ∈ C.verts then p.1 (Sum.inl e) = 0 ∧ p.2 (Sum.inl e) = 0
    else True) ∧
  (∀ v : V, v.1 ∈ C.verts → p.1 (Sum.inr v) = 0 ∧ p.2 (Sum.inr v) = 0)

private def spatialOpenGraph {d : ℕ} (V : Finset (ZLat d))
    (n_sp m_sp : GhostSpEdge V → ℕ) : SimpleGraph V :=
  currentOpenGraph (fun e : GhostSpEdge V => e.1) (n_sp + m_sp)

private lemma isClusterCurrentPair_reachable_iff {d : ℕ} (V : Finset (ZLat d))
    (x₀ x₁ : V) (hx₀ : x₀.1 = 0) (C : SpatialCluster d)
    (p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ))
    (hC : IsClusterCurrentPair V x₀ x₁ C p) :
    (¬ (doubleCurrentOpenGraph (ghostEnds V) p.1 p.2).Reachable (some x₀) none) ∧
    (∀ v : V, (spatialOpenGraph V (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl)).Reachable x₀ v ↔
      v.1 ∈ C.verts) := by
  rcases hC with ⟨hCV, h0C, hx1C, _, _, hsp, hgh⟩
  let H := doubleCurrentOpenGraph (ghostEnds V) p.1 p.2
  let H_sp := spatialOpenGraph V (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl)
  have hcut_H : ∀ w₁ w₂ : Option V, H.Adj w₁ w₂ →
      (∃ v₁ : V, w₁ = some v₁ ∧ v₁.1 ∈ C.verts) →
      (∃ v₂ : V, w₂ = some v₂ ∧ v₂.1 ∈ C.verts) := by
    rintro w₁ w₂ ⟨_, eg, heg, hpos⟩ ⟨v₁, rfl, hv₁C⟩
    simp only [Pi.add_apply] at hpos
    cases eg with
    | inr v =>
      simp only [ghostEnds, Sum.elim_inr, ghostGhEnds, Sym2.eq_iff] at heg
      have hv_eq : v = v₁ := by
        rcases heg with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Option.some.inj h1
        · exact (Option.some_ne_none v₁ h2.symm).elim
      subst hv_eq
      have hz := hgh v hv₁C
      omega
    | inl e =>
      simp only [ghostEnds, Sum.elim_inl, ghostSpEnds] at heg
      obtain ⟨a, b, he_ab⟩ : ∃ a b : V, e.1 = s(a, b) :=
        Sym2.ind (fun a b => ⟨a, b, rfl⟩) e.1
      have hab_eq : (some a = some v₁ ∧ some b = w₂) ∨ (some a = w₂ ∧ some b = some v₁) := by
        rw [he_ab] at heg
        exact Sym2.eq_iff.mp heg
      have hspec := hsp e
      have hv1_in : v₁ ∈ e.1 := by
        rw [he_ab, Sym2.mem_iff]
        rcases hab_eq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl (Option.some.inj h1).symm
        · exact Or.inr (Option.some.inj h2).symm
      have heC : e.1.map Subtype.val ∈ C.edges := by
        by_contra hnot
        rw [ite_eq_right_iff.mpr fun h => (hnot h).elim,
          ite_eq_left_iff.mpr fun h => (h ⟨v₁, hv1_in, hv₁C⟩).elim] at hspec
        omega
      rcases C.edges_valid _ heC with ⟨x', y', hxy_eq, hx'C, hy'C, _⟩
      have hmap_ab : e.1.map Subtype.val = s(a.1, b.1) := by rw [he_ab]; rfl
      rw [hmap_ab, Sym2.eq_iff] at hxy_eq
      have haC : a.1 ∈ C.verts := by rcases hxy_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
      have hbC : b.1 ∈ C.verts := by rcases hxy_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      rcases hab_eq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact ⟨b, h2.symm, hbC⟩
      · exact ⟨a, h1.symm, haC⟩
  have hreach_H : ∀ w₁ w₂ : Option V, H.Reachable w₁ w₂ →
      (∃ v₁ : V, w₁ = some v₁ ∧ v₁.1 ∈ C.verts) →
      ∃ v₂ : V, w₂ = some v₂ ∧ v₂.1 ∈ C.verts := by
    intro w₁ w₂ ⟨w⟩
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun h1 => ih (hcut_H _ _ hadj h1)
  have hnot_none : ¬ H.Reachable (some x₀) none := by
    intro hr
    rcases hreach_H (some x₀) none hr ⟨x₀, rfl, hx₀.symm ▸ h0C⟩ with ⟨v, hv, _⟩
    exact Option.some_ne_none v hv.symm
  refine ⟨hnot_none, fun v => ⟨?_, ?_⟩⟩
  · intro hreach_sp
    have hsub : ∀ a b : V, H_sp.Reachable a b → H.Reachable (some a) (some b) := by
      intro a b ⟨w⟩
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a₁ a₂ a₃ hadj _ ih =>
        rcases hadj with ⟨hne, e, he, hpos⟩
        have hadj_H : H.Adj (some a₁) (some a₂) :=
          ⟨fun h => hne (Option.some.inj h), Sum.inl e, by simp [ghostEnds, ghostSpEnds, he], hpos⟩
        exact hadj_H.reachable.trans ih
    rcases hreach_H (some x₀) (some v) (hsub x₀ v hreach_sp) ⟨x₀, rfl, hx₀.symm ▸ h0C⟩ with
      ⟨v', hv', hv'C⟩
    rw [Option.some.inj hv']
    exact hv'C
  · intro hvC
    have hconn := C.connected 0 h0C v.1 hvC
    have hwalk : ∀ (z : ZLat d),
        Relation.ReflTransGen (fun a b => s(a, b) ∈ C.edges) 0 z →
        ∀ (hzC : z ∈ C.verts), H_sp.Reachable x₀ ⟨z, hCV hzC⟩ := by
      intro z hrel
      induction hrel with
      | refl =>
        intro hzC
        have hxeq : x₀ = ⟨0, hCV hzC⟩ := Subtype.ext hx₀
        rw [← hxeq]
      | @tail a b _ hbc ih =>
        intro _
        rcases C.edges_valid _ hbc with ⟨u', v', heq, hu'C, hv'C, hnn⟩
        rw [Sym2.eq_iff] at heq
        have haC : a ∈ C.verts := by rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
        have hbC : b ∈ C.verts := by rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        have hnn_ab : isNearestNeighbor a b := by
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnn
          · exact isNearestNeighbor_symm hnn
        let va : V := ⟨a, hCV haC⟩
        let vb : V := ⟨b, hCV hbC⟩
        have hvab_ne : va ≠ vb := fun h => by
          have hab_eq : a = b := congrArg Subtype.val h
          exact isNearestNeighbor_irrefl a (hab_eq ▸ hnn_ab)
        have he_mem : s(va, vb) ∈ (inducedNN V).edgeFinset := by
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hnn_ab
        let e : GhostSpEdge V := ⟨s(va, vb), he_mem⟩
        have he_in : e.1.map Subtype.val ∈ C.edges := by simpa [e, va, vb] using hbc
        have hspec := hsp e
        rw [ite_eq_left_iff.mpr fun h => (h he_in).elim] at hspec
        have hadj_sp : H_sp.Adj va vb := ⟨hvab_ne, e, rfl, hspec⟩
        exact (ih haC).trans hadj_sp.reachable
    exact hwalk v.1 hconn hvC

private lemma isClusterCurrentPair_unique {d : ℕ} (V : Finset (ZLat d))
    (x₀ x₁ : V) (hx₀ : x₀.1 = 0) {C₁ C₂ : SpatialCluster d}
    {p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ)}
    (h1 : IsClusterCurrentPair V x₀ x₁ C₁ p) (h2 : IsClusterCurrentPair V x₀ x₁ C₂ p) :
    C₁ = C₂ := by
  have hr1 := (isClusterCurrentPair_reachable_iff V x₀ x₁ hx₀ C₁ p h1).2
  have hr2 := (isClusterCurrentPair_reachable_iff V x₀ x₁ hx₀ C₂ p h2).2
  have hverts : C₁.verts = C₂.verts := by
    ext z
    constructor
    · intro hz
      have hzV : z ∈ V := h1.1 hz
      exact (hr2 ⟨z, hzV⟩).mp ((hr1 ⟨z, hzV⟩).mpr hz)
    · intro hz
      have hzV : z ∈ V := h2.1 hz
      exact (hr1 ⟨z, hzV⟩).mp ((hr2 ⟨z, hzV⟩).mpr hz)
  have hedges : C₁.edges = C₂.edges := by
    have hsub : ∀ A B : SpatialCluster d,
        IsClusterCurrentPair V x₀ x₁ A p → IsClusterCurrentPair V x₀ x₁ B p →
        A.verts = B.verts → A.edges ⊆ B.edges := by
      intro A B hA hB hv e₀ he₀
      rcases A.edges_valid e₀ he₀ with ⟨a, b, rfl, haA, hbA, hnn⟩
      let va : V := ⟨a, hA.1 haA⟩
      let vb : V := ⟨b, hA.1 hbA⟩
      have he_mem : s(va, vb) ∈ (inducedNN V).edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]; exact hnn
      let e : GhostSpEdge V := ⟨s(va, vb), he_mem⟩
      have he_inA : e.1.map Subtype.val ∈ A.edges := by simpa [e, va, vb] using he₀
      have hposA := hA.2.2.2.2.2.1 e
      rw [ite_eq_left_iff.mpr fun h => (h he_inA).elim] at hposA
      by_contra hnotB
      have hnotB' : e.1.map Subtype.val ∉ B.edges := by simpa [e, va, vb] using hnotB
      have hzeroB := hB.2.2.2.2.2.1 e
      have hva_in : ∃ v ∈ e.1, v.1 ∈ B.verts := ⟨va, Sym2.mem_mk_left va vb, hv ▸ haA⟩
      rw [ite_eq_right_iff.mpr fun h => (hnotB' h).elim,
        ite_eq_left_iff.mpr fun h => (h hva_in).elim] at hzeroB
      omega
    exact Finset.Subset.antisymm (hsub C₁ C₂ h1 h2 hverts) (hsub C₂ C₁ h2 h1 hverts.symm)
  exact SpatialCluster_ext hverts hedges

private lemma exists_clusterCurrentPair_of_good {d : ℕ} (V : Finset (ZLat d))
    (x₀ x₁ : V) (hx₀ : x₀.1 = 0) (p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ))
    (hp1 : currentSources (ghostEnds V) p.1 = ∅)
    (hp2 : currentSources (ghostEnds V) p.2 =
      symmDiff ({some x₀, none} : Finset (Option V)) {some x₁, none})
    (hnr : ¬ (doubleCurrentOpenGraph (ghostEnds V) p.1 p.2).Reachable (some x₀) none) :
    ∃ C ∈ clustersInFinset V, IsClusterCurrentPair V x₀ x₁ C p := by
  classical
  let H := doubleCurrentOpenGraph (ghostEnds V) p.1 p.2
  let S_V : Finset V := Finset.univ.filter (fun v : V => H.Reachable (some x₀) (some v))
  have hx0_SV : x₀ ∈ S_V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  -- Handshaking parity on the connected component of some x₀ shows some x₁ is reachable from some x₀
  have hx1_SV : x₁ ∈ S_V := by
    by_cases hx01 : x₀ = x₁
    · exact hx01 ▸ hx0_SV
    · let S_all : Finset (Option V) := Finset.univ.filter (fun w => H.Reachable (some x₀) w)
      have hsum_even : Even (∑ w ∈ S_all, currentDegree (ghostEnds V) p.2 w) := by
        simp_rw [currentDegree_def]
        rw [Finset.sum_comm]
        refine Finset.even_sum _ fun eg _ => ?_
        rw [← Finset.mul_sum]
        rcases Nat.eq_zero_or_pos (p.2 eg) with h0 | hpos
        · simp [h0]
        · refine Even.mul_left ?_ (p.2 eg)
          obtain ⟨w₁, w₂, hw_eq⟩ : ∃ w₁ w₂ : Option V, ghostEnds V eg = s(w₁, w₂) :=
            Sym2.ind (fun w₁ w₂ => ⟨w₁, w₂, rfl⟩) (ghostEnds V eg)
          rw [hw_eq]
          by_cases hw12 : w₁ = w₂
          · subst hw12
            simp_rw [edgeIncidence_diag]
            exact Finset.even_sum _ fun _ _ => by split_ifs <;> simp
          · have hadj : H.Adj w₁ w₂ := ⟨hw12, eg, hw_eq, by simp only [Pi.add_apply]; omega⟩
            have hsame : w₁ ∈ S_all ↔ w₂ ∈ S_all := by
              simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
            simp only [edgeIncidence_mk, Finset.sum_add_distrib, Finset.sum_ite_eq]
            by_cases hw1 : w₁ ∈ S_all <;> simp [hw1, hsame.mp, mt hsame.mpr]
      have hmod : (∑ w ∈ S_all, currentDegree (ghostEnds V) p.2 w) % 2 =
          (S_all.filter (fun w => Odd (currentDegree (ghostEnds V) p.2 w))).card % 2 := by
        have hcard : (S_all.filter (fun w => Odd (currentDegree (ghostEnds V) p.2 w))).card =
            ∑ w ∈ S_all, if Odd (currentDegree (ghostEnds V) p.2 w) then 1 else 0 := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter (s := S_all)]
        rw [hcard, Finset.sum_nat_mod, Finset.sum_nat_mod]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases ho : Odd (currentDegree (ghostEnds V) p.2 w)
        · simp [ho, Nat.odd_iff.mp ho]
        · simp [ho, Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)]
      have heven_filt : Even (S_all.filter (fun w => w ∈ currentSources (ghostEnds V) p.2)).card := by
        simp_rw [mem_currentSources_iff]
        rw [Nat.even_iff, ← hmod, ← Nat.even_iff]
        exact hsum_even
      have hsrc_pair : currentSources (ghostEnds V) p.2 = {some x₀, some x₁} := by
        rw [hp2]
        ext w
        simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
        cases w with
        | none => simp
        | some v =>
          simp only [Option.some.injEq, reduceCtorEq, or_false]
          by_cases hv0 : v = x₀ <;> by_cases hv1 : v = x₁ <;> simp_all
      rw [hsrc_pair] at heven_filt
      by_contra hnot1
      have hnr1 : ¬ H.Reachable (some x₀) (some x₁) := by
        simpa [S_V] using hnot1
      have hfilt_eq : S_all.filter (fun w => w ∈ ({some x₀, some x₁} : Finset (Option V))) =
          {some x₀} := by
        ext w
        simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hr, rfl | rfl⟩
          · rfl
          · exact (hnr1 hr).elim
        · rintro rfl
          exact ⟨SimpleGraph.Reachable.refl _, Or.inl rfl⟩
      rw [hfilt_eq, Finset.card_singleton] at heven_filt
      exact Nat.not_even_one heven_filt
  have hgh_zero : ∀ v ∈ S_V, p.1 (Sum.inr v) = 0 ∧ p.2 (Sum.inr v) = 0 := by
    intro v hv
    have hreach : H.Reachable (some x₀) (some v) := (Finset.mem_filter.mp hv).2
    by_contra hnot
    have hpos : 0 < p.1 (Sum.inr v) + p.2 (Sum.inr v) := by omega
    have hadj : H.Adj (some v) none :=
      ⟨Option.some_ne_none v, Sum.inr v, rfl, hpos⟩
    exact hnr (hreach.trans hadj.reachable)
  let S : Finset (ZLat d) := S_V.image Subtype.val
  have hSV_iff : ∀ v : V, v.1 ∈ S ↔ v ∈ S_V := fun v => by
    simp only [S, Finset.mem_image]
    exact ⟨fun ⟨w, hw, heq⟩ => Subtype.ext heq ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  let E_C : Finset (Sym2 (ZLat d)) :=
    ((Finset.univ : Finset (GhostSpEdge V)).filter (fun e =>
      (∀ v ∈ e.1, v ∈ S_V) ∧ 0 < p.1 (Sum.inl e) + p.2 (Sum.inl e))).image
      (fun e => e.1.map Subtype.val)
  have hS_ne : S.Nonempty := ⟨0, hx₀ ▸ Finset.mem_image_of_mem Subtype.val hx0_SV⟩
  have hEC_valid : ∀ e₀ ∈ E_C,
      ∃ a b : ZLat d, e₀ = s(a, b) ∧ a ∈ S ∧ b ∈ S ∧ isNearestNeighbor a b := by
    intro e₀ he₀
    rcases Finset.mem_image.mp he₀ with ⟨e, he_filt, rfl⟩
    rcases Finset.mem_filter.mp he_filt with ⟨_, hall, _⟩
    refine Sym2.ind (fun va vb he_mem hall' => ?_) e.1 e.2 hall
    have hnn : isNearestNeighbor va.1 vb.1 := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he_mem
      exact he_mem
    exact ⟨va.1, vb.1, rfl,
      Finset.mem_image_of_mem Subtype.val (hall' va (Sym2.mem_mk_left va vb)),
      Finset.mem_image_of_mem Subtype.val (hall' vb (Sym2.mem_mk_right va vb)), hnn⟩
  have hEC_conn : ∀ y ∈ S, ∀ z ∈ S,
      Relation.ReflTransGen (fun a b => s(a, b) ∈ E_C) y z := by
    have hwalk : ∀ w₁ w₂ : Option V, H.Reachable w₁ w₂ → H.Reachable (some x₀) w₁ →
        ∃ v₁ v₂ : V, v₁ ∈ S_V ∧ v₂ ∈ S_V ∧ w₁ = some v₁ ∧ w₂ = some v₂ ∧
          Relation.ReflTransGen (fun a b => s(a, b) ∈ E_C) v₁.1 v₂.1 := by
      intro w₁ w₂ ⟨w⟩
      induction w with
      | @nil w =>
        intro hw
        cases w with
        | none => exact (hnr hw).elim
        | some v =>
          exact ⟨v, v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl, rfl, Relation.ReflTransGen.refl⟩
      | @cons w₁ w₂ w₃ h12 _ ih =>
        intro hw1
        have hw2 : H.Reachable (some x₀) w₂ := hw1.trans h12.reachable
        rcases ih hw2 with ⟨v₂, v₃, hv₂, hv₃, hw2_eq, rfl, hrel23⟩
        cases w₁ with
        | none => exact (hnr hw1).elim
        | some v₁ =>
          subst hw2_eq
          have hv₁ : v₁ ∈ S_V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩
          rcases h12 with ⟨_, eg, heg, hpos⟩
          simp only [Pi.add_apply] at hpos
          cases eg with
          | inr v =>
            simp only [ghostEnds, Sum.elim_inr, ghostGhEnds, Sym2.eq_iff] at heg
            rcases heg with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact (Option.some_ne_none v₂ h2.symm).elim
            · exact (Option.some_ne_none v₁ h2.symm).elim
          | inl e =>
            simp only [ghostEnds, Sum.elim_inl, ghostSpEnds] at heg
            have he_pair : e.1 = s(v₁, v₂) :=
              Sym2.map.injective (Option.some_injective V) (by simpa using heg)
            have he_EC : s(v₁.1, v₂.1) ∈ E_C := by
              have hmap : e.1.map Subtype.val = s(v₁.1, v₂.1) := by rw [he_pair]; rfl
              rw [← hmap]
              refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hpos⟩)
              intro v hv
              rw [he_pair, Sym2.mem_iff] at hv
              rcases hv with rfl | rfl <;> assumption
            exact ⟨v₁, v₃, hv₁, hv₃, rfl, rfl, Relation.ReflTransGen.head he_EC hrel23⟩
    intro y hy z hz
    rcases Finset.mem_image.mp hy with ⟨vy, hvy, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨vz, hvz, rfl⟩
    have hry : H.Reachable (some x₀) (some vy) := (Finset.mem_filter.mp hvy).2
    have hrz : H.Reachable (some x₀) (some vz) := (Finset.mem_filter.mp hvz).2
    rcases hwalk (some vy) (some vz) (hry.symm.trans hrz) hry with
      ⟨v₁, v₂, _, _, h1, h2, hrel⟩
    rw [Option.some.inj h1, Option.some.inj h2]
    exact hrel
  let C : SpatialCluster d := ⟨S, E_C, hS_ne, hEC_valid, hEC_conn⟩
  have hCV : C.verts ⊆ V := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
    exact v.2
  refine ⟨C, (mem_clustersInFinset_iff V C).mpr hCV, hCV,
    hx₀ ▸ Finset.mem_image_of_mem Subtype.val hx0_SV,
    Finset.mem_image_of_mem Subtype.val hx1_SV, hp1, hp2, ?_, ?_⟩
  · intro e
    have hinj_map : Function.Injective (Sym2.map (Subtype.val : V → ZLat d)) :=
      Sym2.map.injective Subtype.val_injective
    by_cases heC : e.1.map Subtype.val ∈ E_C
    · change if e.1.map Subtype.val ∈ E_C then _ else _
      rw [ite_eq_left_iff.mpr fun h => (h heC).elim]
      rcases Finset.mem_image.mp heC with ⟨e', he'_filt, heq⟩
      have he_eq : e = e' := Subtype.ext (hinj_map heq.symm)
      subst he_eq
      exact (Finset.mem_filter.mp he'_filt).2.2
    · change if e.1.map Subtype.val ∈ E_C then _ else _
      rw [ite_eq_right_iff.mpr fun h => (heC h).elim]
      by_cases hex : ∃ v ∈ e.1, v.1 ∈ C.verts
      · rw [ite_eq_left_iff.mpr fun h => (h hex).elim]
        rcases hex with ⟨v₀, hv₀_e, hv₀_S⟩
        have hv₀_SV : v₀ ∈ S_V := (hSV_iff v₀).mp hv₀_S
        by_contra hnot0
        have hpos : 0 < p.1 (Sum.inl e) + p.2 (Sum.inl e) := by omega
        have hall_SV : ∀ v ∈ e.1, v ∈ S_V := by
          obtain ⟨a, b, he_ab⟩ : ∃ a b : V, e.1 = s(a, b) :=
            Sym2.ind (fun a b => ⟨a, b, rfl⟩) e.1
          have he_mem : s(a, b) ∈ (inducedNN V).edgeFinset := he_ab ▸ e.2
          have hnn : isNearestNeighbor a.1 b.1 := by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he_mem
            exact he_mem
          have hab : a ≠ b := fun h => isNearestNeighbor_irrefl a.1 (h ▸ hnn)
          have hadj : H.Adj (some a) (some b) :=
            ⟨fun h => hab (Option.some.inj h), Sum.inl e,
             by simp [ghostEnds, ghostSpEnds, he_ab], hpos⟩
          have hv0_ab : v₀ = a ∨ v₀ = b := by rwa [he_ab, Sym2.mem_iff] at hv₀_e
          have ha_SV : a ∈ S_V := by
            rcases hv0_ab with rfl | rfl
            · exact hv₀_SV
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hv₀_SV).2.trans hadj.symm.reachable⟩
          have hb_SV : b ∈ S_V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp ha_SV).2.trans hadj.reachable⟩
          intro v hv
          rw [he_ab, Sym2.mem_iff] at hv
          rcases hv with rfl | rfl <;> assumption
        exact heC (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_SV, hpos⟩))
      · rw [ite_eq_right_iff.mpr fun h => (hex h).elim]
        trivial
  · intro v hvC
    exact hgh_zero v ((hSV_iff v).mp hvC)

/-! #### Evaluating the single-cluster `tsum` into `a_cluster * Z_tilde(V \ S)^2` -/

private def isOutGhostEdge {d : ℕ} (V S : Finset (ZLat d)) : GhostEdge V → Prop
  | Sum.inl e => ∀ v ∈ e.1, v.1 ∉ S
  | Sum.inr v => v.1 ∉ S

private def isInClusterGhostEdge {d : ℕ} (V : Finset (ZLat d)) (C : SpatialCluster d) :
    GhostEdge V → Prop
  | Sum.inl e => e.1.map Subtype.val ∈ C.edges
  | Sum.inr _ => False

private def embedOutEdge {d : ℕ} (V S : Finset (ZLat d)) :
    GhostEdge (V \ S) → GhostEdge V
  | Sum.inr w => Sum.inr ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩
  | Sum.inl e' =>
    Sum.inl ⟨e'.1.map (fun w => ⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩), by
      rcases e' with ⟨e_val, he_mem⟩
      refine Sym2.ind (fun a b hmem => ?_) e_val he_mem
      change s((⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ : V),
        ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩) ∈ (inducedNN V).edgeFinset
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem ⊢
      exact hmem⟩

private lemma embedOutEdge_isOut {d : ℕ} (V S : Finset (ZLat d)) (eg' : GhostEdge (V \ S)) :
    isOutGhostEdge V S (embedOutEdge V S eg') := by
  cases eg' with
  | inr w => exact (Finset.mem_sdiff.mp w.2).2
  | inl e' =>
    intro v hv
    rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩
    exact (Finset.mem_sdiff.mp w.2).2

private lemma embedOutEdge_injective {d : ℕ} (V S : Finset (ZLat d)) :
    Function.Injective (embedOutEdge V S) := by
  have hincl : Function.Injective (fun w : (V \ S : Finset (ZLat d)) =>
      (⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩ : V)) :=
    fun a b h => Subtype.ext (congrArg (fun v : V => v.1) h)
  intro x y h
  cases x with
  | inl e₁ =>
    cases y with
    | inl e₂ =>
      dsimp only [embedOutEdge] at h
      apply congrArg Sum.inl; apply Subtype.ext
      exact Sym2.map.injective hincl (congrArg Subtype.val (Sum.inl.inj h))
    | inr _ =>
      dsimp only [embedOutEdge] at h
      nomatch h
  | inr w₁ =>
    cases y with
    | inl _ =>
      dsimp only [embedOutEdge] at h
      nomatch h
    | inr w₂ =>
      dsimp only [embedOutEdge] at h
      exact congrArg Sum.inr (hincl (Sum.inr.inj h))

private lemma embedOutEdge_surj {d : ℕ} (V S : Finset (ZLat d)) {eg : GhostEdge V}
    (heg : isOutGhostEdge V S eg) :
    ∃ eg' : GhostEdge (V \ S), embedOutEdge V S eg' = eg := by
  cases eg with
  | inr v =>
    exact ⟨Sum.inr ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, heg⟩⟩, rfl⟩
  | inl e =>
    obtain ⟨a, b, he_ab⟩ : ∃ a b : V, e.1 = s(a, b) :=
      Sym2.ind (fun a b => ⟨a, b, rfl⟩) e.1
    have ha : a.1 ∉ S := heg a (he_ab ▸ Sym2.mem_mk_left a b)
    have hb : b.1 ∉ S := heg b (he_ab ▸ Sym2.mem_mk_right a b)
    let a' : (V \ S : Finset (ZLat d)) := ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩
    let b' : (V \ S : Finset (ZLat d)) := ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩
    have hnn : isNearestNeighbor a.1 b.1 := by
      have hmem := he_ab ▸ e.2
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
      exact hmem
    have he'_mem : s(a', b') ∈ (inducedNN (V \ S)).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hnn
    refine ⟨Sum.inl ⟨s(a', b'), he'_mem⟩, ?_⟩
    apply congrArg Sum.inl; apply Subtype.ext
    exact he_ab.symm

private noncomputable def inClusterEdgeEquiv {d : ℕ} (V : Finset (ZLat d))
    (C : SpatialCluster d) (hCV : C.verts ⊆ V) :
    {eg : GhostEdge V // isInClusterGhostEdge V C eg} ≃ C.edges := by
  let toEdges : {eg : GhostEdge V // isInClusterGhostEdge V C eg} → C.edges := fun ⟨eg, heg⟩ =>
    match eg, heg with
    | Sum.inl e, he => ⟨e.1.map Subtype.val, he⟩
    | Sum.inr _, hf => hf.elim
  refine Equiv.ofBijective toEdges ⟨?_, ?_⟩
  · rintro ⟨eg₁, h₁⟩ ⟨eg₂, h₂⟩ heq
    cases eg₁ with
    | inr _ => exact h₁.elim
    | inl e₁ =>
      cases eg₂ with
      | inr _ => exact h₂.elim
      | inl e₂ =>
        apply Subtype.ext; apply congrArg Sum.inl; apply Subtype.ext
        exact Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq)
  · rintro ⟨e₀, he₀⟩
    rcases C.edges_valid e₀ he₀ with ⟨a, b, rfl, haC, hbC, hnn⟩
    let va : V := ⟨a, hCV haC⟩
    let vb : V := ⟨b, hCV hbC⟩
    have hmem : s(va, vb) ∈ (inducedNN V).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hnn
    exact ⟨⟨Sum.inl ⟨s(va, vb), hmem⟩, he₀⟩, rfl⟩

private lemma inClusterEdgeEquiv_symm_spec {d : ℕ} (V : Finset (ZLat d))
    (C : SpatialCluster d) (hCV : C.verts ⊆ V) (ec : C.edges) :
    ∃ (e : GhostSpEdge V) (va vb : V),
      ((inClusterEdgeEquiv V C hCV).symm ec).1 = Sum.inl e ∧
      e.1 = s(va, vb) ∧ ec.1 = s(va.1, vb.1) ∧
      va.1 ∈ C.verts ∧ vb.1 ∈ C.verts ∧ va ≠ vb := by
  set sub := (inClusterEdgeEquiv V C hCV).symm ec
  have happ : inClusterEdgeEquiv V C hCV sub = ec :=
    (inClusterEdgeEquiv V C hCV).apply_symm_apply ec
  rcases sub with ⟨eg, heg⟩
  cases eg with
  | inr _ => exact heg.elim
  | inl e =>
    obtain ⟨va, vb, he_ab⟩ : ∃ va vb : V, e.1 = s(va, vb) :=
      Sym2.ind (fun va vb => ⟨va, vb, rfl⟩) e.1
    have hmap : ec.1 = s(va.1, vb.1) := by
      have h1 : e.1.map Subtype.val = ec.1 := congrArg Subtype.val happ
      rw [← h1, he_ab]; rfl
    rcases C.edges_valid ec.1 ec.2 with ⟨x', y', hxy, hx'C, hy'C, _⟩
    rw [hmap, Sym2.eq_iff] at hxy
    have hvaC : va.1 ∈ C.verts := by rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hvbC : vb.1 ∈ C.verts := by rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hnn : isNearestNeighbor va.1 vb.1 := by
      have hmem := he_ab ▸ e.2
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
      exact hmem
    have hne : va ≠ vb := fun h => isNearestNeighbor_irrefl va.1 (congrArg Subtype.val h ▸ hnn)
    exact ⟨e, va, vb, rfl, he_ab, hmap, hvaC, hvbC, hne⟩

open Classical in
private lemma tsum_isClusterCurrentPair_eq {d : ℕ} (V : Finset (ZLat d))
    (u : ℝ × ℝ) (x₀ x₁ : V) (hx₀ : x₀.1 = 0)
    (C : SpatialCluster d) (hCV : C.verts ⊆ V)
    (h0C : (0 : ZLat d) ∈ C.verts) (hx1C : x₁.1 ∈ C.verts) :
    (∑' p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ),
      if IsClusterCurrentPair V x₀ x₁ C p
      then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
      else 0) =
    a_cluster d u.1 C x₁.1 * (Z_tilde (V \ C.verts) (u.1 • nnAdj (V \ C.verts)) u.2) ^ 2 := by
  classical
  let S := C.verts
  let E := GhostEdge V
  let E_zero := {eg : E // ¬ isOutGhostEdge V S eg ∧ ¬ isInClusterGhostEdge V C eg}
  have hdisj_in_out : ∀ eg : E, isInClusterGhostEdge V C eg → ¬ isOutGhostEdge V S eg := by
    intro eg hin hout
    cases eg with
    | inr _ => exact hin
    | inl e =>
      rcases C.edges_valid _ hin with ⟨a, b, hab, haS, _, _⟩
      have ha_mem : a ∈ e.1.map Subtype.val := by rw [hab]; exact Sym2.mem_mk_left a b
      rcases Sym2.mem_map.mp ha_mem with ⟨va, hva_e, hva_eq⟩
      exact hout va hva_e (hva_eq ▸ haS)
  let embedAll : GhostEdge (V \ S) ⊕ (C.edges ⊕ E_zero) → E
    | Sum.inl eg' => embedOutEdge V S eg'
    | Sum.inr (Sum.inl ec) => ((inClusterEdgeEquiv V C hCV).symm ec).1
    | Sum.inr (Sum.inr z) => z.1
  have hembed_bij : Function.Bijective embedAll := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rcases x with eg₁ | (ec₁ | z₁) <;> rcases y with eg₂ | (ec₂ | z₂)
      · dsimp only [embedAll] at hxy
        exact congrArg Sum.inl (embedOutEdge_injective V S hxy)
      · exfalso; dsimp only [embedAll] at hxy
        exact hdisj_in_out _ ((inClusterEdgeEquiv V C hCV).symm ec₂).2
          (hxy ▸ embedOutEdge_isOut V S eg₁)
      · exfalso; dsimp only [embedAll] at hxy
        exact z₂.2.1 (hxy ▸ embedOutEdge_isOut V S eg₁)
      · exfalso; dsimp only [embedAll] at hxy
        exact hdisj_in_out _ ((inClusterEdgeEquiv V C hCV).symm ec₁).2
          (hxy.symm ▸ embedOutEdge_isOut V S eg₂)
      · dsimp only [embedAll] at hxy
        exact congrArg (Sum.inr ∘ Sum.inl)
          ((inClusterEdgeEquiv V C hCV).symm.injective (Subtype.ext hxy))
      · exfalso; dsimp only [embedAll] at hxy
        exact z₂.2.2 (hxy ▸ ((inClusterEdgeEquiv V C hCV).symm ec₁).2)
      · exfalso; dsimp only [embedAll] at hxy
        exact z₁.2.1 (hxy.symm ▸ embedOutEdge_isOut V S eg₂)
      · exfalso; dsimp only [embedAll] at hxy
        exact z₁.2.2 (hxy.symm ▸ ((inClusterEdgeEquiv V C hCV).symm ec₂).2)
      · dsimp only [embedAll] at hxy
        exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext hxy)
    · intro eg
      by_cases hout : isOutGhostEdge V S eg
      · rcases embedOutEdge_surj V S hout with ⟨eg', heg'⟩
        exact ⟨Sum.inl eg', heg'⟩
      · by_cases hin : isInClusterGhostEdge V C eg
        · let ec := inClusterEdgeEquiv V C hCV ⟨eg, hin⟩
          have hsym : ((inClusterEdgeEquiv V C hCV).symm ec).1 = eg :=
            congrArg Subtype.val ((inClusterEdgeEquiv V C hCV).symm_apply_apply ⟨eg, hin⟩)
          exact ⟨Sum.inr (Sum.inl ec), hsym⟩
        · exact ⟨Sum.inr (Sum.inr ⟨eg, hout, hin⟩), rfl⟩
  let eE : E ≃ GhostEdge (V \ S) ⊕ (C.edges ⊕ E_zero) := (Equiv.ofBijective embedAll hembed_bij).symm
  have heE_symm : ∀ x, eE.symm x = embedAll x := fun _ => rfl
  let eCur : (E → ℕ) ≃ (GhostEdge (V \ S) → ℕ) × (C.edges → ℕ) × (E_zero → ℕ) :=
    (Equiv.arrowCongr eE (Equiv.refl ℕ)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ ℕ).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ ℕ)))
  have heCur_out : ∀ (n : E → ℕ) (eg' : GhostEdge (V \ S)),
      (eCur n).1 eg' = n (embedOutEdge V S eg') := fun _ _ => rfl
  have heCur_in : ∀ (n : E → ℕ) (ec : C.edges),
      (eCur n).2.1 ec = n ((inClusterEdgeEquiv V C hCV).symm ec).1 := fun _ _ => rfl
  have heCur_zero : ∀ (n : E → ℕ) (z : E_zero),
      (eCur n).2.2 z = n z.1 := fun _ _ => rfl
  have hwt_split : ∀ n : E → ℕ, (eCur n).2.2 = 0 →
      currentWeight (ghostCoupling V u) n =
        currentWeight (ghostCoupling (V \ S) u) (eCur n).1 *
          ∏ e : C.edges, u.1 ^ ((eCur n).2.1 e) / (((eCur n).2.1 e)! : ℝ) := by
    intro n hnz
    rw [currentWeight_def, ← (Fintype.prod_equiv eE.symm
      (fun x => ghostCoupling V u (embedAll x) ^ n (embedAll x) / ((n (embedAll x))! : ℝ))
      (fun eg => ghostCoupling V u eg ^ n eg / ((n eg)! : ℝ))
      (fun _ => rfl))]
    rw [Fintype.prod_sum_type]
    have h1 : ∏ eg' : GhostEdge (V \ S),
        ghostCoupling V u (embedAll (Sum.inl eg')) ^ n (embedAll (Sum.inl eg')) /
          ((n (embedAll (Sum.inl eg')))! : ℝ) =
        currentWeight (ghostCoupling (V \ S) u) (eCur n).1 := by
      rw [currentWeight_def]
      refine Finset.prod_congr rfl fun eg' _ => ?_
      have hc : ghostCoupling V u (embedOutEdge V S eg') = ghostCoupling (V \ S) u eg' := by
        cases eg' <;> rfl
      dsimp only [embedAll]
      rw [hc, heCur_out]
    have h2 : ∏ ec : C.edges,
        ghostCoupling V u (embedAll (Sum.inr (Sum.inl ec))) ^ n (embedAll (Sum.inr (Sum.inl ec))) /
          ((n (embedAll (Sum.inr (Sum.inl ec))))! : ℝ) =
        ∏ ec : C.edges, u.1 ^ ((eCur n).2.1 ec) / (((eCur n).2.1 ec)! : ℝ) := by
      refine Finset.prod_congr rfl fun ec _ => ?_
      rcases inClusterEdgeEquiv_symm_spec V C hCV ec with ⟨e_sp, _, _, hsub, _, _, _, _, _⟩
      dsimp only [embedAll]
      rw [heCur_in, hsub]
      rfl
    have h3 : ∏ z : E_zero,
        ghostCoupling V u (embedAll (Sum.inr (Sum.inr z))) ^ n (embedAll (Sum.inr (Sum.inr z))) /
          ((n (embedAll (Sum.inr (Sum.inr z))))! : ℝ) = 1 := by
      refine Finset.prod_eq_one fun z _ => ?_
      have hz0 : n z.1 = 0 := by rw [← heCur_zero n z]; exact congrFun hnz z
      dsimp only [embedAll]
      simp [hz0]
    rw [h1, Fintype.prod_sum_type, h2, h3, mul_one]
  have hdeg_split : ∀ n : E → ℕ, (eCur n).2.2 = 0 →
      (currentDegree (ghostEnds V) n none =
        currentDegree (ghostEnds (V \ S)) (eCur n).1 none) ∧
      (∀ v : V, ∀ hv : v.1 ∉ S,
        currentDegree (ghostEnds V) n (some v) =
          currentDegree (ghostEnds (V \ S)) (eCur n).1
            (some ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩)) ∧
      (∀ v : V, v.1 ∈ S →
        currentDegree (ghostEnds V) n (some v) =
          ∑ e : C.edges, if v.1 ∈ e.1 then (eCur n).2.1 e else 0) := by
    intro n hnz
    have hsum_base : ∀ w : Option V,
        currentDegree (ghostEnds V) n w =
        (∑ eg' : GhostEdge (V \ S),
          (eCur n).1 eg' * edgeIncidence w (ghostEnds V (embedOutEdge V S eg'))) +
        (∑ ec : C.edges,
          (eCur n).2.1 ec *
            edgeIncidence w (ghostEnds V ((inClusterEdgeEquiv V C hCV).symm ec).1)) := by
      intro w
      rw [currentDegree_def, ← (Fintype.sum_equiv eE.symm
        (fun x => n (embedAll x) * edgeIncidence w (ghostEnds V (embedAll x)))
        (fun eg => n eg * edgeIncidence w (ghostEnds V eg)) (fun _ => rfl)),
        Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) rfl ?_
      rw [Fintype.sum_sum_type]
      have hz : ∑ z : E_zero, n (embedAll (Sum.inr (Sum.inr z))) *
          edgeIncidence w (ghostEnds V (embedAll (Sum.inr (Sum.inr z)))) = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        have hz0 : n z.1 = 0 := by rw [← heCur_zero n z]; exact congrFun hnz z
        dsimp only [embedAll]; simp [hz0]
      rw [hz, add_zero]
      rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hsum_base none, currentDegree_def]
      have h_in0 : ∑ ec : C.edges,
          (eCur n).2.1 ec *
            edgeIncidence none (ghostEnds V ((inClusterEdgeEquiv V C hCV).symm ec).1) = 0 := by
        refine Finset.sum_eq_zero fun ec _ => ?_
        rcases inClusterEdgeEquiv_symm_spec V C hCV ec with ⟨e_sp, va, vb, hsub, he_ab, _, _, _, _⟩
        rw [hsub]
        have hinc : edgeIncidence (none : Option V) (ghostEnds V (Sum.inl e_sp)) = 0 := by
          change edgeIncidence (none : Option V) (e_sp.1.map some) = 0
          rw [he_ab]; rfl
        rw [hinc, mul_zero]
      rw [h_in0, add_zero]
      refine Finset.sum_congr rfl fun eg' _ => ?_
      congr 1
      cases eg' with
      | inr w' => rfl
      | inl e' =>
        obtain ⟨a, b, he_ab⟩ : ∃ a b : (V \ S : Finset (ZLat d)), e'.1 = s(a, b) :=
          Sym2.ind (fun a b => ⟨a, b, rfl⟩) e'.1
        change edgeIncidence (none : Option V)
            ((e'.1.map (fun w => (⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩ : V))).map some) =
          edgeIncidence (none : Option (V \ S : Finset (ZLat d))) (e'.1.map some)
        rw [he_ab]; rfl
    · intro v hv
      rw [hsum_base (some v), currentDegree_def]
      let v' : (V \ S : Finset (ZLat d)) := ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩
      have h_in0 : ∑ ec : C.edges,
          (eCur n).2.1 ec *
            edgeIncidence (some v) (ghostEnds V ((inClusterEdgeEquiv V C hCV).symm ec).1) = 0 := by
        refine Finset.sum_eq_zero fun ec _ => ?_
        rcases inClusterEdgeEquiv_symm_spec V C hCV ec with
          ⟨e_sp, va, vb, hsub, he_ab, _, hvaC, hvbC, _⟩
        rw [hsub]
        have hne1 : va ≠ v := fun h => hv (congrArg Subtype.val h ▸ hvaC)
        have hne2 : vb ≠ v := fun h => hv (congrArg Subtype.val h ▸ hvbC)
        have hinc : edgeIncidence (some v) (ghostEnds V (Sum.inl e_sp)) = 0 := by
          change edgeIncidence (some v) (e_sp.1.map some) = 0
          rw [he_ab]
          change (if some va = some v then 1 else 0) + (if some vb = some v then 1 else 0) = 0
          simp [hne1, hne2]
        rw [hinc, mul_zero]
      rw [h_in0, add_zero]
      refine Finset.sum_congr rfl fun eg' _ => ?_
      congr 1
      have hinj_sub : ∀ w : (V \ S : Finset (ZLat d)),
          ((⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩ : V) = v) ↔ (w = v') := fun w =>
        ⟨fun h => Subtype.ext (congrArg (fun x : V => x.1) h),
         fun h => Subtype.ext (congrArg (fun x : (V \ S : Finset (ZLat d)) => x.1) h)⟩
      cases eg' with
      | inr w' =>
        change (if some (⟨w'.1, (Finset.mem_sdiff.mp w'.2).1⟩ : V) = some v then 1 else 0) +
            (if (none : Option V) = some v then 1 else 0) =
          (if some w' = some v' then 1 else 0) +
            (if (none : Option (V \ S : Finset (ZLat d))) = some v' then 1 else 0)
        simp [hinj_sub w']
      | inl e' =>
        obtain ⟨a, b, he_ab⟩ : ∃ a b : (V \ S : Finset (ZLat d)), e'.1 = s(a, b) :=
          Sym2.ind (fun a b => ⟨a, b, rfl⟩) e'.1
        change edgeIncidence (some v)
            ((e'.1.map (fun w => (⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩ : V))).map some) =
          edgeIncidence (some v') (e'.1.map some)
        rw [he_ab]
        change (if some (⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ : V) = some v then 1 else 0) +
            (if some (⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ : V) = some v then 1 else 0) =
          (if some a = some v' then 1 else 0) + (if some b = some v' then 1 else 0)
        simp [hinj_sub a, hinj_sub b]
    · intro v hv
      rw [hsum_base (some v)]
      have h_out0 : ∑ eg' : GhostEdge (V \ S),
          (eCur n).1 eg' * edgeIncidence (some v) (ghostEnds V (embedOutEdge V S eg')) = 0 := by
        refine Finset.sum_eq_zero fun eg' _ => ?_
        have hne_sub : ∀ w : (V \ S : Finset (ZLat d)),
            (⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩ : V) ≠ v :=
          fun w h => (Finset.mem_sdiff.mp w.2).2 (congrArg (fun x : V => x.1) h ▸ hv)
        cases eg' with
        | inr w' =>
          have hinc : edgeIncidence (some v) (ghostEnds V (embedOutEdge V S (Sum.inr w'))) = 0 := by
            change (if some (⟨w'.1, (Finset.mem_sdiff.mp w'.2).1⟩ : V) = some v then 1 else 0) +
              (if (none : Option V) = some v then 1 else 0) = 0
            simp [hne_sub w']
          rw [hinc, mul_zero]
        | inl e' =>
          obtain ⟨a, b, he_ab⟩ : ∃ a b : (V \ S : Finset (ZLat d)), e'.1 = s(a, b) :=
            Sym2.ind (fun a b => ⟨a, b, rfl⟩) e'.1
          have hinc : edgeIncidence (some v) (ghostEnds V (embedOutEdge V S (Sum.inl e'))) = 0 := by
            change edgeIncidence (some v)
              ((e'.1.map (fun w => (⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩ : V))).map some) = 0
            rw [he_ab]
            change (if some (⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ : V) = some v then 1 else 0) +
              (if some (⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ : V) = some v then 1 else 0) = 0
            simp [hne_sub a, hne_sub b]
          rw [hinc, mul_zero]
      rw [h_out0, zero_add]
      refine Finset.sum_congr rfl fun ec _ => ?_
      rcases inClusterEdgeEquiv_symm_spec V C hCV ec with
        ⟨e_sp, va, vb, hsub, he_ab, hmap_ec, _, _, hvab_ne⟩
      rw [hsub, hmap_ec]
      have hinc : edgeIncidence (some v) (ghostEnds V (Sum.inl e_sp)) =
          if v.1 ∈ (s(va.1, vb.1) : Sym2 (ZLat d)) then 1 else 0 := by
        change edgeIncidence (some v) (e_sp.1.map some) = _
        rw [he_ab]
        change (if some va = some v then 1 else 0) + (if some vb = some v then 1 else 0) = _
        have ha_iff : va = v ↔ v.1 = va.1 :=
          ⟨fun h => (congrArg (fun x : V => x.1) h).symm, fun h => Subtype.ext h.symm⟩
        have hb_iff : vb = v ↔ v.1 = vb.1 :=
          ⟨fun h => (congrArg (fun x : V => x.1) h).symm, fun h => Subtype.ext h.symm⟩
        have hab_val_ne : va.1 ≠ vb.1 := fun h => hvab_ne (Subtype.ext h)
        simp only [Option.some.injEq, ha_iff, hb_iff, Sym2.mem_iff]
        by_cases h1 : v.1 = va.1 <;> by_cases h2 : v.1 = vb.1
        · exact (hab_val_ne (h1.symm.trans h2)).elim
        · simp [h1, hvab_ne]
        · simp [h2, hvab_ne.symm]
        · simp [h1, h2]
      rw [hinc]
      split_ifs <;> ring
  have hodd_parity : ∀ (f : C.edges → ℕ) (z : ZLat d),
      Odd (∑ e : C.edges, if z ∈ e.1 then f e else 0) ↔
        hasOddDegree C (fun e => parityClass (f e)) z := by
    intro f z
    unfold hasOddDegree
    have hmod : (∑ e : C.edges, if z ∈ e.1 then f e else 0) % 2 =
        (Finset.univ.filter (fun e : C.edges => z ∈ e.1 ∧ parityClass (f e) = 1)).card % 2 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_nat_mod, Finset.sum_nat_mod]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hze : z ∈ e.1
      · simp only [hze, ↓reduceIte, true_and]
        by_cases ho : Odd (f e)
        · have hne0 : f e ≠ 0 := fun h0 => by simp [h0] at ho
          have hp1 : parityClass (f e) = 1 := by simp [parityClass, hne0, ho]
          simp [hp1, Nat.odd_iff.mp ho]
        · have hp1 : parityClass (f e) ≠ 1 := by
            by_cases h0 : f e = 0 <;> simp [parityClass, h0, ho]
          simp [hp1, Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)]
      · simp [hze]
    rw [Nat.odd_iff, hmod, ← Nat.odd_iff]
  have hsrc_split : ∀ (n : E → ℕ), (eCur n).2.2 = 0 →
      ∀ (D : Finset (Option V)) (D_S : Finset (ZLat d)),
        none ∉ D →
        (∀ v : V, v.1 ∉ S → some v ∉ D) →
        D_S ⊆ S →
        (∀ v : V, v.1 ∈ S → (some v ∈ D ↔ v.1 ∈ D_S)) →
        (currentSources (ghostEnds V) n = D ↔
          currentSources (ghostEnds (V \ S)) (eCur n).1 = ∅ ∧
          paritySources C (fun e => parityClass ((eCur n).2.1 e)) = D_S) := by
    intro n hnz D D_S hnone hnotS hDS_sub hDS_iff
    rcases hdeg_split n hnz with ⟨hd_none, hd_out, hd_in⟩
    constructor
    · intro hsrc
      have hmem : ∀ w : Option V, Odd (currentDegree (ghostEnds V) n w) ↔ w ∈ D := by
        intro w; rw [← mem_currentSources_iff, hsrc]
      refine ⟨?_, ?_⟩
      · ext w'
        simp only [mem_currentSources_iff, Finset.notMem_empty, iff_false]
        cases w' with
        | none =>
          rw [← hd_none, hmem none]; exact hnone
        | some v' =>
          have hv : v'.1 ∉ S := (Finset.mem_sdiff.mp v'.2).2
          let v : V := ⟨v'.1, (Finset.mem_sdiff.mp v'.2).1⟩
          have hv_eq : (⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ : (V \ S : Finset (ZLat d))) = v' :=
            Subtype.ext rfl
          rw [← hv_eq, ← hd_out v hv, hmem (some v)]
          exact hnotS v hv
      · ext z
        simp only [paritySources, Finset.mem_filter]
        constructor
        · rintro ⟨hzS, hodd⟩
          let v : V := ⟨z, hCV hzS⟩
          have hod1 : Odd (currentDegree (ghostEnds V) n (some v)) := by
            rw [hd_in v hzS]; exact (hodd_parity _ z).mpr hodd
          exact (hDS_iff v hzS).mp ((hmem (some v)).mp hod1)
        · intro hzD
          have hzS : z ∈ S := hDS_sub hzD
          let v : V := ⟨z, hCV hzS⟩
          refine ⟨hzS, ?_⟩
          have hod1 : Odd (currentDegree (ghostEnds V) n (some v)) :=
            (hmem (some v)).mpr ((hDS_iff v hzS).mpr hzD)
          rw [hd_in v hzS] at hod1
          exact (hodd_parity _ z).mp hod1
    · rintro ⟨hout_empty, hpar_eq⟩
      ext w
      rw [mem_currentSources_iff]
      cases w with
      | none =>
        rw [hd_none]
        have h1 : ¬ Odd (currentDegree (ghostEnds (V \ S)) (eCur n).1 none) := by
          rw [← mem_currentSources_iff, hout_empty]; simp
        exact ⟨fun h => (h1 h).elim, fun h => (hnone h).elim⟩
      | some v =>
        by_cases hvS : v.1 ∈ S
        · rw [hd_in v hvS, hodd_parity, hDS_iff v hvS]
          have hmemP : v.1 ∈ paritySources C (fun e => parityClass ((eCur n).2.1 e)) ↔ v.1 ∈ D_S := by
            rw [hpar_eq]
          have hvC : v.1 ∈ C.verts := hvS
          simpa [paritySources, hvC] using hmemP
        · rw [hd_out v hvS]
          have h1 : ¬ Odd (currentDegree (ghostEnds (V \ S)) (eCur n).1
              (some ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hvS⟩⟩)) := by
            rw [← mem_currentSources_iff, hout_empty]; simp
          exact ⟨fun h => (h1 h).elim, fun h => (hnotS v hvS h).elim⟩
  let D₂ : Finset (Option V) := symmDiff ({some x₀, none} : Finset (Option V)) {some x₁, none}
  let D₂_S : Finset (ZLat d) := if x₁.1 = 0 then ∅ else {0, x₁.1}
  have hD₂_none : none ∉ D₂ := by simp [D₂, Finset.mem_symmDiff]
  have hD₂_notS : ∀ v : V, v.1 ∉ S → some v ∉ D₂ := by
    intro v hvS hmem
    simp only [D₂, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton,
      Option.some.injEq, reduceCtorEq, or_false] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1] at hvS; exact hvS (hx₀.symm ▸ h0C)
    · rw [h1] at hvS; exact hvS hx1C
  have hD₂_sub : D₂_S ⊆ S := by
    dsimp [D₂_S]
    split_ifs
    · exact Finset.empty_subset _
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hD₂_iff : ∀ v : V, v.1 ∈ S → (some v ∈ D₂ ↔ v.1 ∈ D₂_S) := by
    intro v _
    dsimp [D₂, D₂_S]
    by_cases hx10 : x₁.1 = 0
    · have hx1_eq : x₁ = x₀ := Subtype.ext (hx10.trans hx₀.symm)
      subst hx1_eq
      simp [hx₀]
    · have hx1_ne : x₁ ≠ x₀ := fun h => hx10 ((congrArg Subtype.val h).trans hx₀)
      rw [ite_eq_right_iff.mpr fun h => (hx10 h).elim]
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton,
        Option.some.injEq, reduceCtorEq, or_false]
      by_cases hv0 : v = x₀ <;> by_cases hv1 : v = x₁
      · exact (hx1_ne (hv1.symm.trans hv0)).elim
      · subst hv0; simp [hx₀, hx1_ne.symm]
      · subst hv1; simp [hx1_ne]
      · have hne0 : v.1 ≠ 0 := fun h => hv0 (Subtype.ext (h.trans hx₀.symm))
        have hne1 : v.1 ≠ x₁.1 := fun h => hv1 (Subtype.ext h)
        simp [hv0, hv1, hne0, hne1]
  have hcond_iff : ∀ p : (E → ℕ) × (E → ℕ),
      IsClusterCurrentPair V x₀ x₁ C p ↔
        (eCur p.1).2.2 = 0 ∧ (eCur p.2).2.2 = 0 ∧
        currentSources (ghostEnds (V \ S)) (eCur p.1).1 = ∅ ∧
        currentSources (ghostEnds (V \ S)) (eCur p.2).1 = ∅ ∧
        paritySources C (fun e => parityClass ((eCur p.1).2.1 e)) = ∅ ∧
        paritySources C (fun e => parityClass ((eCur p.2).2.1 e)) = D₂_S ∧
        (∀ e : C.edges, parityClass ((eCur p.1).2.1 e) ≠ 0 ∨
          parityClass ((eCur p.2).2.1 e) ≠ 0) := by
    intro p
    have hzero_iff : ((eCur p.1).2.2 = 0 ∧ (eCur p.2).2.2 = 0) ∧
        (∀ e : C.edges, 0 < (eCur p.1).2.1 e + (eCur p.2).2.1 e) ↔
        (∀ e : GhostSpEdge V,
          if e.1.map Subtype.val ∈ C.edges then 0 < p.1 (Sum.inl e) + p.2 (Sum.inl e)
          else if ∃ v ∈ e.1, v.1 ∈ C.verts then p.1 (Sum.inl e) = 0 ∧ p.2 (Sum.inl e) = 0
          else True) ∧
        (∀ v : V, v.1 ∈ C.verts → p.1 (Sum.inr v) = 0 ∧ p.2 (Sum.inr v) = 0) := by
      constructor
      · rintro ⟨⟨hz1, hz2⟩, hpos_in⟩
        refine ⟨fun e => ?_, fun v hv => ?_⟩
        · by_cases heC : e.1.map Subtype.val ∈ C.edges
          · rw [ite_eq_left_iff.mpr fun h => (h heC).elim]
            let e_c : C.edges := inClusterEdgeEquiv V C hCV ⟨Sum.inl e, heC⟩
            have he_eq : ((inClusterEdgeEquiv V C hCV).symm e_c).1 = Sum.inl e :=
              congrArg Subtype.val ((inClusterEdgeEquiv V C hCV).symm_apply_apply ⟨Sum.inl e, heC⟩)
            have hp := hpos_in e_c
            rw [heCur_in, heCur_in, he_eq] at hp
            exact hp
          · rw [ite_eq_right_iff.mpr fun h => (heC h).elim]
            by_cases hex : ∃ v ∈ e.1, v.1 ∈ C.verts
            · rw [ite_eq_left_iff.mpr fun h => (h hex).elim]
              have hnotOut : ¬ isOutGhostEdge V S (Sum.inl e) := by
                rcases hex with ⟨v, hve, hvS⟩
                exact fun hall => hall v hve hvS
              let z : E_zero := ⟨Sum.inl e, hnotOut, heC⟩
              exact ⟨(heCur_zero p.1 z).symm.trans (congrFun hz1 z),
                     (heCur_zero p.2 z).symm.trans (congrFun hz2 z)⟩
            · rw [ite_eq_right_iff.mpr fun h => (hex h).elim]
              trivial
        · have hnotOut : ¬ isOutGhostEdge V S (Sum.inr v) := fun h => h hv
          let z : E_zero := ⟨Sum.inr v, hnotOut, id⟩
          exact ⟨(heCur_zero p.1 z).symm.trans (congrFun hz1 z),
                 (heCur_zero p.2 z).symm.trans (congrFun hz2 z)⟩
      · rintro ⟨hsp, hgh⟩
        refine ⟨⟨funext fun z => ?_, funext fun z => ?_⟩, fun e_c => ?_⟩
        · rw [heCur_zero]
          rcases z with ⟨eg, hnotOut, hnotIn⟩
          cases eg with
          | inr v =>
            have hvS : v.1 ∈ S := by simpa [isOutGhostEdge] using hnotOut
            exact (hgh v hvS).1
          | inl e =>
            have hex : ∃ v ∈ e.1, v.1 ∈ C.verts := by simpa [isOutGhostEdge, S] using hnotOut
            dsimp only [isInClusterGhostEdge] at hnotIn
            have hs := hsp e
            rw [ite_eq_right_iff.mpr fun h => (hnotIn h).elim,
              ite_eq_left_iff.mpr fun h => (h hex).elim] at hs
            exact hs.1
        · rw [heCur_zero]
          rcases z with ⟨eg, hnotOut, hnotIn⟩
          cases eg with
          | inr v =>
            have hvS : v.1 ∈ S := by simpa [isOutGhostEdge] using hnotOut
            exact (hgh v hvS).2
          | inl e =>
            have hex : ∃ v ∈ e.1, v.1 ∈ C.verts := by simpa [isOutGhostEdge, S] using hnotOut
            dsimp only [isInClusterGhostEdge] at hnotIn
            have hs := hsp e
            rw [ite_eq_right_iff.mpr fun h => (hnotIn h).elim,
              ite_eq_left_iff.mpr fun h => (h hex).elim] at hs
            exact hs.2
        · rw [heCur_in, heCur_in]
          rcases h : (inClusterEdgeEquiv V C hCV).symm e_c with ⟨eg, heg⟩
          cases eg with
          | inr _ => exact heg.elim
          | inl e =>
            dsimp only [isInClusterGhostEdge] at heg
            have hs := hsp e
            rw [ite_eq_left_iff.mpr fun hnot => (hnot heg).elim] at hs
            exact hs
    have hpar_pos_iff : ∀ a b : ℕ, 0 < a + b ↔ (parityClass a ≠ 0 ∨ parityClass b ≠ 0) := by
      intro a b
      have h0 : ∀ k : ℕ, parityClass k = 0 ↔ k = 0 := fun k => by
        unfold parityClass
        by_cases hk : k = 0
        · simp [hk]
        · split_ifs <;> simp [hk]
      simp only [ne_eq, h0]
      omega
    unfold IsClusterCurrentPair
    constructor
    · rintro ⟨_, _, _, hs1, hs2, hsp, hgh⟩
      rcases hzero_iff.mpr ⟨hsp, hgh⟩ with ⟨⟨hz1, hz2⟩, hpos_in⟩
      rcases (hsrc_split p.1 hz1 ∅ ∅ (Finset.notMem_empty _)
        (fun _ _ => Finset.notMem_empty _) (Finset.empty_subset _)
        (fun _ _ => by simp)).mp hs1 with ⟨ho1, hp1⟩
      rcases (hsrc_split p.2 hz2 D₂ D₂_S hD₂_none hD₂_notS hD₂_sub hD₂_iff).mp hs2 with ⟨ho2, hp2⟩
      exact ⟨hz1, hz2, ho1, ho2, hp1, hp2, fun e => (hpar_pos_iff _ _).mp (hpos_in e)⟩
    · rintro ⟨hz1, hz2, ho1, ho2, hp1, hp2, hpar_pos⟩
      rcases hzero_iff.mp ⟨⟨hz1, hz2⟩, fun e => (hpar_pos_iff _ _).mpr (hpar_pos e)⟩ with ⟨hsp, hgh⟩
      have hs1 := (hsrc_split p.1 hz1 ∅ ∅ (Finset.notMem_empty _)
        (fun _ _ => Finset.notMem_empty _) (Finset.empty_subset _)
        (fun _ _ => by simp)).mpr ⟨ho1, hp1⟩
      have hs2 := (hsrc_split p.2 hz2 D₂ D₂_S hD₂_none hD₂_notS hD₂_sub hD₂_iff).mpr ⟨ho2, hp2⟩
      exact ⟨hCV, h0C, hx1C, hs1, hs2, hsp, hgh⟩
  let P_in : (C.edges ⊕ C.edges → Fin 3) → Prop := fun c =>
    paritySources C (c ∘ Sum.inl) = ∅ ∧
    paritySources C (c ∘ Sum.inr) = D₂_S ∧
    (∀ e : C.edges, c (Sum.inl e) ≠ 0 ∨ c (Sum.inr e) ≠ 0)
  let f_in : (C.edges ⊕ C.edges → ℕ) → ℝ := fun f =>
    if P_in (fun i => parityClass (f i))
    then ∏ i : C.edges ⊕ C.edges, u.1 ^ (f i) / ((f i)! : ℝ) else 0
  let f_out : ((GhostEdge (V \ S) → ℕ) × (GhostEdge (V \ S) → ℕ)) → ℝ := fun q =>
    if currentSources (ghostEnds (V \ S)) q.1 = ∅ ∧
       currentSources (ghostEnds (V \ S)) q.2 = ∅
    then currentWeight (ghostCoupling (V \ S) u) q.1 *
         currentWeight (ghostCoupling (V \ S) u) q.2 else 0
  let eAll : ((E → ℕ) × (E → ℕ)) ≃
      ((C.edges ⊕ C.edges → ℕ) × ((GhostEdge (V \ S) → ℕ) × (GhostEdge (V \ S) → ℕ))) ×
      ((E_zero → ℕ) × (E_zero → ℕ)) :=
    { toFun := fun p =>
        (((Sum.elim (eCur p.1).2.1 (eCur p.2).2.1), ((eCur p.1).1, (eCur p.2).1)),
         ((eCur p.1).2.2, (eCur p.2).2.2))
      invFun := fun r =>
        (eCur.symm (r.1.2.1, r.1.1 ∘ Sum.inl, r.2.1),
         eCur.symm (r.1.2.2, r.1.1 ∘ Sum.inr, r.2.2))
      left_inv := fun ⟨n, m⟩ => by
        dsimp only
        have h1 : Sum.elim (eCur n).2.1 (eCur m).2.1 ∘ Sum.inl = (eCur n).2.1 :=
          funext (Sum.elim_inl _ _)
        have h2 : Sum.elim (eCur n).2.1 (eCur m).2.1 ∘ Sum.inr = (eCur m).2.1 :=
          funext (Sum.elim_inr _ _)
        simp only [h1, h2, Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := fun ⟨⟨fin, ⟨no, mo⟩⟩, ⟨nz, mz⟩⟩ => by
        simp only [Equiv.apply_symm_apply]
        have hsum : Sum.elim (fin ∘ Sum.inl) (fin ∘ Sum.inr) = fin := by
          funext x; cases x <;> rfl
        rw [hsum] }
  rw [← eAll.symm.tsum_eq]
  have hterm_eq : ∀ r : ((C.edges ⊕ C.edges → ℕ) ×
      ((GhostEdge (V \ S) → ℕ) × (GhostEdge (V \ S) → ℕ))) × ((E_zero → ℕ) × (E_zero → ℕ)),
      (if IsClusterCurrentPair V x₀ x₁ C (eAll.symm r)
       then currentWeight (ghostCoupling V u) (eAll.symm r).1 *
            currentWeight (ghostCoupling V u) (eAll.symm r).2
       else 0) =
      (f_in r.1.1 * f_out r.1.2) * (if r.2 = (0, 0) then (1 : ℝ) else 0) := by
    rintro ⟨⟨fin, ⟨no, mo⟩⟩, ⟨nz, mz⟩⟩
    have heAll_symm : eAll.symm ((fin, (no, mo)), (nz, mz)) =
        (eCur.symm (no, fin ∘ Sum.inl, nz), eCur.symm (mo, fin ∘ Sum.inr, mz)) := rfl
    rw [heAll_symm]
    have hcond := hcond_iff (eCur.symm (no, fin ∘ Sum.inl, nz), eCur.symm (mo, fin ∘ Sum.inr, mz))
    simp only [Equiv.apply_symm_apply] at hcond
    by_cases hzz : nz = 0 ∧ mz = 0
    · rcases hzz with ⟨rfl, rfl⟩
      have hw1 := hwt_split (eCur.symm (no, fin ∘ Sum.inl, 0)) (by simp)
      have hw2 := hwt_split (eCur.symm (mo, fin ∘ Sum.inr, 0)) (by simp)
      simp only [Equiv.apply_symm_apply] at hw1 hw2
      rw [hw1, hw2]
      have hprod_in : (∏ e : C.edges, u.1 ^ (fin (Sum.inl e)) / ((fin (Sum.inl e))! : ℝ)) *
          (∏ e : C.edges, u.1 ^ (fin (Sum.inr e)) / ((fin (Sum.inr e))! : ℝ)) =
          ∏ i : C.edges ⊕ C.edges, u.1 ^ (fin i) / ((fin i)! : ℝ) :=
        (Fintype.prod_sum_type (fun i : C.edges ⊕ C.edges => u.1 ^ (fin i) / ((fin i)! : ℝ))).symm
      dsimp only [f_in, f_out]
      by_cases hPin : P_in (fun i => parityClass (fin i)) <;>
        by_cases hPout : currentSources (ghostEnds (V \ S)) no = ∅ ∧
          currentSources (ghostEnds (V \ S)) mo = ∅
      · have hC_true : IsClusterCurrentPair V x₀ x₁ C
            (eCur.symm (no, fin ∘ Sum.inl, 0), eCur.symm (mo, fin ∘ Sum.inr, 0)) :=
          hcond.mpr ⟨rfl, rfl, hPout.1, hPout.2, hPin.1, hPin.2.1, hPin.2.2⟩
        rw [ite_eq_left_iff.mpr fun h => (h hC_true).elim,
          ite_eq_left_iff.mpr fun h => (h hPin).elim,
          ite_eq_left_iff.mpr fun h => (h hPout).elim,
          ite_eq_left_iff.mpr fun h => (h rfl).elim,
          mul_one, ← hprod_in]
        simp only [Function.comp_apply]
        ring
      · have hC_false : ¬ IsClusterCurrentPair V x₀ x₁ C
            (eCur.symm (no, fin ∘ Sum.inl, 0), eCur.symm (mo, fin ∘ Sum.inr, 0)) :=
          fun h => hPout ⟨(hcond.mp h).2.2.1, (hcond.mp h).2.2.2.1⟩
        rw [ite_eq_right_iff.mpr fun h => (hC_false h).elim,
          ite_eq_right_iff.mpr fun h => (hPout h).elim, mul_zero, zero_mul]
      · have hC_false : ¬ IsClusterCurrentPair V x₀ x₁ C
            (eCur.symm (no, fin ∘ Sum.inl, 0), eCur.symm (mo, fin ∘ Sum.inr, 0)) :=
          fun h => hPin ⟨(hcond.mp h).2.2.2.2.1, (hcond.mp h).2.2.2.2.2.1, (hcond.mp h).2.2.2.2.2.2⟩
        rw [ite_eq_right_iff.mpr fun h => (hC_false h).elim,
          ite_eq_right_iff.mpr fun h => (hPin h).elim, zero_mul, zero_mul]
      · have hC_false : ¬ IsClusterCurrentPair V x₀ x₁ C
            (eCur.symm (no, fin ∘ Sum.inl, 0), eCur.symm (mo, fin ∘ Sum.inr, 0)) :=
          fun h => hPout ⟨(hcond.mp h).2.2.1, (hcond.mp h).2.2.2.1⟩
        rw [ite_eq_right_iff.mpr fun h => (hC_false h).elim,
          ite_eq_right_iff.mpr fun h => (hPin h).elim, zero_mul, zero_mul]
    · have hne00 : (nz, mz) ≠ (0, 0) := fun h => hzz ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
      have hC_false : ¬ IsClusterCurrentPair V x₀ x₁ C
          (eCur.symm (no, fin ∘ Sum.inl, nz), eCur.symm (mo, fin ∘ Sum.inr, mz)) :=
        fun h => hzz ⟨(hcond.mp h).1, (hcond.mp h).2.1⟩
      simp [hC_false, hne00]
  simp_rw [hterm_eq]
  have hexp_summ : Summable fun k : ℕ => ‖u.1 ^ k / (k ! : ℝ)‖ :=
    (NormedSpace.expSeries_div_hasSum_exp |u.1|).summable.congr fun k => by
      have hnn : (0 : ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg hnn]
  have hs_fin : Summable fun f => ‖f_in f‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun f => by
        dsimp only [f_in]
        split_ifs
        · exact le_rfl
        · simp only [norm_zero]; exact norm_nonneg _)
      (summable_pi_prod_norm_local (fun _ k => u.1 ^ k / (k ! : ℝ)) (fun _ => hexp_summ))
  have hs_fout : Summable fun q => ‖f_out q‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun q => by
        dsimp only [f_out]
        split_ifs
        · exact le_rfl
        · simp only [norm_zero]; exact norm_nonneg _)
      (summable_double_ghost_norm (V \ S) u)
  have hs_prod1 : Summable fun x : (C.edges ⊕ C.edges → ℕ) ×
      ((GhostEdge (V \ S) → ℕ) × (GhostEdge (V \ S) → ℕ)) => ‖f_in x.1 * f_out x.2‖ :=
    (summable_mul_of_summable_norm
      (hs_fin.congr fun _ => (Real.norm_of_nonneg (norm_nonneg _)).symm)
      (hs_fout.congr fun _ => (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr
      fun _ => (norm_mul _ _).symm
  have hs_zero : Summable fun z : (E_zero → ℕ) × (E_zero → ℕ) =>
      ‖if z = (0, 0) then (1 : ℝ) else 0‖ :=
    (hasSum_single ((0 : E_zero → ℕ), (0 : E_zero → ℕ)) fun z hz => by simp [hz]).summable
  rw [← tsum_mul_tsum_of_summable_norm hs_prod1 hs_zero,
    tsum_eq_single ((0 : E_zero → ℕ), (0 : E_zero → ℕ)) (fun z hz => by simp [hz]),
    ite_eq_left_iff.mpr fun h => (h rfl).elim, mul_one,
    ← tsum_mul_tsum_of_summable_norm hs_fin hs_fout]
  have hout_val : (∑' q, f_out q) =
      (Z_tilde (V \ S) (u.1 • nnAdj (V \ S)) u.2) ^ 2 := by
    rw [← currentPartition_ghost_empty_eq_Z_tilde (V \ S) u, sq,
      currentPartition_def,
      tsum_mul_tsum_of_summable_norm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => by split_ifs <;> simp)
          (summable_currentWeight_norm (ghostCoupling (V \ S) u)))
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => by split_ifs <;> simp)
          (summable_currentWeight_norm (ghostCoupling (V \ S) u)))]
    refine tsum_congr fun q => ?_
    dsimp [f_out]
    by_cases h1 : currentSources (ghostEnds (V \ S)) q.1 = ∅ <;>
      by_cases h2 : currentSources (ghostEnds (V \ S)) q.2 = ∅ <;> simp [h1, h2]
  have hin_val : (∑' f, f_in f) = a_cluster d u.1 C x₁.1 := by
    dsimp [f_in]
    rw [tsum_parityClass_pi u.1 P_in]
    unfold a_cluster
    have h0x : (0 : ZLat d) ∈ C.verts ∧ x₁.1 ∈ C.verts := ⟨h0C, hx1C⟩
    rw [ite_eq_left_iff.mpr fun h => (h h0x).elim]
    rw [← Fintype.sum_prod_type' (fun (n m : C.edges → Fin 3) =>
      if paritySources C n = ∅ ∧
         paritySources C m = (if x₁.1 = 0 then ∅ else {0, x₁.1}) ∧
         (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0) then
        ∏ e : C.edges, edgeParityWeight u.1 (n e) * edgeParityWeight u.1 (m e)
      else 0)]
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow C.edges C.edges (Fin 3)) _ _ fun c => ?_
    change (if P_in c then ∏ i : C.edges ⊕ C.edges, edgeParityWeight u.1 (c i) else 0) =
      if P_in c
      then ∏ e : C.edges, edgeParityWeight u.1 (c (Sum.inl e)) * edgeParityWeight u.1 (c (Sum.inr e))
      else 0
    by_cases hP : P_in c
    · simp only [hP, ↓reduceIte, Fintype.prod_sum_type, Finset.prod_mul_distrib]
    · simp only [hP, ↓reduceIte]
  rw [hin_val, hout_val]

private lemma G_box_eq_sum_clusters {d : ℕ} (n : ℕ) (u : ℝ × ℝ) (x : ZLat d) :
    G_box d n u x =
      ∑ C ∈ clustersInFinset (box d n), a_cluster d u.1 C x * q_graph (box d n) u C.verts := by
  classical
  let V := box d n
  have h0V : (0 : ZLat d) ∈ V := zero_mem_box d n
  by_cases hxV : x ∈ V
  · unfold G_box
    have h0V' : (0 : ZLat d) ∈ box d n := h0V
    have hxV' : x ∈ box d n := hxV
    simp only [h0V', hxV', and_self, ↓reduceDIte]
    let x₀ : V := ⟨0, h0V⟩
    let x₁ : V := ⟨x, hxV⟩
    have hZne : (Z_tilde V (u.1 • nnAdj V) u.2) ^ 2 ≠ 0 :=
      (sq_pos_of_pos (Z_tilde_pos _ _ _)).ne'
    apply mul_left_cancel₀ hZne
    rw [Z_tilde_sq_mul_spinCov_eq_doubleCurrent V u x₀ x₁, Finset.mul_sum]
    have hpt : ∀ p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ),
        (if currentSources (ghostEnds V) p.1 = ∅ ∧
            currentSources (ghostEnds V) p.2 =
              symmDiff ({some x₀, none} : Finset (Option V)) {some x₁, none} ∧
            ¬ (doubleCurrentOpenGraph (ghostEnds V) p.1 p.2).Reachable (some x₀) none
         then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
         else 0) =
        ∑ C ∈ clustersInFinset V,
          if IsClusterCurrentPair V x₀ x₁ C p
          then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
          else 0 := by
      intro p
      by_cases hgood : currentSources (ghostEnds V) p.1 = ∅ ∧
          currentSources (ghostEnds V) p.2 =
            symmDiff ({some x₀, none} : Finset (Option V)) {some x₁, none} ∧
          ¬ (doubleCurrentOpenGraph (ghostEnds V) p.1 p.2).Reachable (some x₀) none
      · rcases exists_clusterCurrentPair_of_good V x₀ x₁ rfl p hgood.1 hgood.2.1 hgood.2.2 with
          ⟨C₀, hC₀_mem, hC₀⟩
        rw [Finset.sum_eq_single C₀]
        · simp [hgood, hC₀]
        · intro C _ hne
          have hnot : ¬ IsClusterCurrentPair V x₀ x₁ C p :=
            fun hC => hne (isClusterCurrentPair_unique V x₀ x₁ rfl hC hC₀)
          simp [hnot]
        · intro hnotMem; exact (hnotMem hC₀_mem).elim
      · simp only [hgood, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun C _ => ?_
        have hnot : ¬ IsClusterCurrentPair V x₀ x₁ C p := fun hC =>
          hgood ⟨hC.2.2.2.1, hC.2.2.2.2.1,
            (isClusterCurrentPair_reachable_iff V x₀ x₁ rfl C p hC).1⟩
        simp [hnot]
    simp_rw [hpt]
    have hsumm_C : ∀ C : SpatialCluster d,
        Summable fun p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ) =>
          if IsClusterCurrentPair V x₀ x₁ C p
          then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
          else 0 :=
      fun C => Summable.of_norm_bounded (summable_double_ghost_norm V u) fun _ => by
        split_ifs
        · exact le_rfl
        · simp only [norm_zero]; exact norm_nonneg _
    rw [Summable.tsum_finsetSum fun C _ => hsumm_C C]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hCV : C.verts ⊆ V := (mem_clustersInFinset_iff V C).mp hC
    by_cases h0x : (0 : ZLat d) ∈ C.verts ∧ x ∈ C.verts
    · rw [tsum_isClusterCurrentPair_eq V u x₀ x₁ rfl C hCV h0x.1 h0x.2]
      unfold q_graph
      have hZ_ne : Z_tilde (box d n) (u.1 • nnAdj (box d n)) u.2 ≠ 0 := (Z_tilde_pos _ _ _).ne'
      dsimp only [x₁, V]
      field_simp [hZ_ne]
    · have htsum0 : (∑' p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ),
          if IsClusterCurrentPair V x₀ x₁ C p
          then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
          else 0) = 0 := by
        have hall0 : ∀ p, (if IsClusterCurrentPair V x₀ x₁ C p
            then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
            else 0) = 0 := by
          intro p
          have hnot : ¬ IsClusterCurrentPair V x₀ x₁ C p := fun h => h0x ⟨h.2.1, h.2.2.1⟩
          simp [hnot]
        simp [hall0]
      have ha0 : a_cluster d u.1 C x = 0 := by
        unfold a_cluster
        exact ite_eq_right_iff.mpr fun h => (h0x h).elim
      rw [htsum0, ha0, zero_mul, mul_zero]
  · unfold G_box
    have hxV' : x ∉ box d n := hxV
    simp only [hxV', and_false, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun C hC => ?_
    have hCV : C.verts ⊆ V := (mem_clustersInFinset_iff V C).mp hC
    have hxnotC : x ∉ C.verts := fun hxC => hxV (hCV hxC)
    have ha0 : a_cluster d u.1 C x = 0 := by
      unfold a_cluster
      exact ite_eq_right_iff.mpr fun h => (hxnotC h.2).elim
    rw [ha0, zero_mul]

private lemma one_le_cosh_local (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hp : 0 < Real.exp t := Real.exp_pos t
  have hid : Real.exp t + (Real.exp t)⁻¹ - 2 = (Real.exp t - 1) ^ 2 / Real.exp t := by
    field_simp [hp.ne']; ring
  linarith [div_nonneg (sq_nonneg (Real.exp t - 1)) hp.le]

private lemma a_cluster_nonneg {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (C : SpatialCluster d) (x : ZLat d) :
    0 ≤ a_cluster d β C x := by
  classical
  have hepw : ∀ s : Fin 3, 0 ≤ edgeParityWeight β s := by
    intro s; fin_cases s
    · simp [edgeParityWeight]
    · simp only [edgeParityWeight]
      rw [Real.sinh_eq]
      have h1 : 1 ≤ Real.exp β := Real.one_le_exp hβ
      have h2 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · simp only [edgeParityWeight]
      linarith [one_le_cosh_local β]
  unfold a_cluster
  by_cases h0x : (0 : ZLat d) ∈ C.verts ∧ x ∈ C.verts
  · rw [ite_eq_left_iff.mpr fun h => (h h0x).elim]
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ => ?_
    by_cases hcond : paritySources C n = ∅ ∧
        paritySources C m = (if x = 0 then ∅ else {0, x}) ∧
        (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0)
    · rw [ite_eq_left_iff.mpr fun h => (h hcond).elim]
      exact Finset.prod_nonneg fun e _ => mul_nonneg (hepw (n e)) (hepw (m e))
    · rw [ite_eq_right_iff.mpr fun h => (hcond h).elim]
  · rw [ite_eq_right_iff.mpr fun h => (h0x h).elim]

private lemma doubleCurrent_sum_zero_subset_le
    {W E₁ E₂ : Type*} [Fintype W] [DecidableEq W] [Fintype E₁] [Fintype E₂] [DecidableEq E₂]
    (ends₁ : E₁ → Sym2 W) (ends₂ : E₂ → Sym2 W)
    {J₁ : E₁ → ℝ} (hJ₁ : ∀ e, 0 ≤ J₁ e) {h_val : ℝ} (hh : 0 ≤ h_val)
    (S_sp : (E₁ → ℕ) → (E₁ → ℕ) → Finset E₂)
    (D₁ D₂ : Finset W) (k : ℕ) :
    (∑' p : (E₁ ⊕ E₂ → ℕ) × (E₁ ⊕ E₂ → ℕ),
      if k ≤ (S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl)).card ∧
         currentSources (Sum.elim ends₁ ends₂) p.1 = D₁ ∧
         currentSources (Sum.elim ends₁ ends₂) p.2 = D₂ ∧
         (∀ v ∈ S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl),
           p.1 (Sum.inr v) = 0 ∧ p.2 (Sum.inr v) = 0)
      then currentWeight (Sum.elim J₁ (fun _ => h_val)) p.1 *
           currentWeight (Sum.elim J₁ (fun _ => h_val)) p.2
      else 0) ≤
    (currentPartition (Sum.elim ends₁ ends₂) (Sum.elim J₁ (fun _ => h_val)) D₁ *
     currentPartition (Sum.elim ends₁ ends₂) (Sum.elim J₁ (fun _ => h_val)) D₂) /
    (Real.cosh h_val ^ (2 * k)) := by
  let J₂ : E₂ → ℝ := fun _ => h_val
  let J : E₁ ⊕ E₂ → ℝ := Sum.elim J₁ J₂
  let ends : E₁ ⊕ E₂ → Sym2 W := Sum.elim ends₁ ends₂
  have hJ₂ : ∀ v : E₂, 0 ≤ J₂ v := fun _ => hh
  let g_dom : (E₁ ⊕ E₂ → ℕ) × (E₁ ⊕ E₂ → ℕ) → ℝ := fun p =>
    if k ≤ (S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl)).card ∧
       currentSources ends p.1 = D₁ ∧
       currentSources ends p.2 = D₂ ∧
       (∀ v ∈ S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl),
         p.1 (Sum.inr v) = 0 ∧ p.2 (Sum.inr v) = 0)
    then currentWeight J p.1 * currentWeight J p.2
    else 0
  have hs_double : Summable fun p : (E₁ ⊕ E₂ → ℕ) × (E₁ ⊕ E₂ → ℕ) =>
      ‖currentWeight J p.1 * currentWeight J p.2‖ := by
    have h1 := summable_currentWeight_norm J
    exact (summable_mul_of_summable_norm
      (h1.congr fun _ => (Real.norm_of_nonneg (norm_nonneg _)).symm)
      (h1.congr fun _ => (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr
      fun _ => (norm_mul _ _).symm
  have hs_gdom : Summable g_dom :=
    Summable.of_norm_bounded hs_double fun _ => by
      dsimp only [g_dom]
      split_ifs
      · exact le_rfl
      · simp only [norm_zero]; exact norm_nonneg _
  have hsrc_sum : ∀ (n₁ : E₁ → ℕ) (n₂ : E₂ → ℕ) (X : Finset W),
      currentSources ends (Sum.elim n₁ n₂) = X ↔
        currentSources ends₂ n₂ = symmDiff X (currentSources ends₁ n₁) := by
    intro n₁ n₂ X
    have hdeg_add : ∀ w : W,
        currentDegree ends (Sum.elim n₁ n₂) w =
          currentDegree ends₁ n₁ w + currentDegree ends₂ n₂ w := by
      intro w
      simp only [currentDegree_def, ends, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hw_odd : ∀ w : W,
        w ∈ currentSources ends (Sum.elim n₁ n₂) ↔
          (w ∈ currentSources ends₁ n₁ ↔ w ∉ currentSources ends₂ n₂) := by
      intro w
      simp only [mem_currentSources_iff, hdeg_add w, Nat.odd_add, ← Nat.not_odd_iff_even]
    simp only [Finset.ext_iff, Finset.mem_symmDiff]
    constructor
    · intro hX w
      have hw := (hw_odd w).symm.trans (hX w)
      tauto
    · intro h2 w
      have hw := h2 w
      rw [hw_odd w]
      tauto
  have hwt_sum : ∀ (n₁ : E₁ → ℕ) (n₂ : E₂ → ℕ),
      currentWeight J (Sum.elim n₁ n₂) = currentWeight J₁ n₁ * currentWeight J₂ n₂ := by
    intro n₁ n₂
    simp only [currentWeight_def, J, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  let eSplit : ((E₁ ⊕ E₂ → ℕ) × (E₁ ⊕ E₂ → ℕ)) ≃
      ((E₁ → ℕ) × (E₁ → ℕ)) × ((E₂ → ℕ) × (E₂ → ℕ)) :=
    { toFun := fun p => ((p.1 ∘ Sum.inl, p.2 ∘ Sum.inl), (p.1 ∘ Sum.inr, p.2 ∘ Sum.inr))
      invFun := fun q => (Sum.elim q.1.1 q.2.1, Sum.elim q.1.2 q.2.2)
      left_inv := fun ⟨n, m⟩ => by
        ext eg <;> cases eg <;> rfl
      right_inv := fun ⟨⟨n₁, m₁⟩, ⟨n₂, m₂⟩⟩ =>
        Prod.ext (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl))
          (Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)) }
  change (∑' p, g_dom p) ≤ _
  rw [← eSplit.symm.tsum_eq]
  have hsumm_pair : Summable (fun c => g_dom (eSplit.symm c)) :=
    eSplit.symm.summable_iff.mpr hs_gdom
  rw [hsumm_pair.tsum_prod]
  have hfiber_le : ∀ q₁ : (E₁ → ℕ) × (E₁ → ℕ),
      (∑' q₂ : (E₂ → ℕ) × (E₂ → ℕ), g_dom (eSplit.symm (q₁, q₂))) ≤
      (currentWeight J₁ q₁.1 *
        currentPartition ends₂ J₂ (symmDiff D₁ (currentSources ends₁ q₁.1))) *
      (currentWeight J₁ q₁.2 *
        currentPartition ends₂ J₂ (symmDiff D₂ (currentSources ends₁ q₁.2))) /
      (Real.cosh h_val ^ (2 * k)) := by
    intro ⟨n₁, m₁⟩
    have hnn_rhs : 0 ≤
        (currentWeight J₁ n₁ *
          currentPartition ends₂ J₂ (symmDiff D₁ (currentSources ends₁ n₁))) *
        (currentWeight J₁ m₁ *
          currentPartition ends₂ J₂ (symmDiff D₂ (currentSources ends₁ m₁))) /
        (Real.cosh h_val ^ (2 * k)) :=
      div_nonneg (mul_nonneg
        (mul_nonneg (currentWeight_nonneg hJ₁ _) (currentPartition_nonneg _ hJ₂ _))
        (mul_nonneg (currentWeight_nonneg hJ₁ _) (currentPartition_nonneg _ hJ₂ _)))
        (pow_nonneg (Real.cosh_pos h_val).le _)
    by_cases hkS : k ≤ (S_sp n₁ m₁).card
    · let F := S_sp n₁ m₁
      let A₁ := symmDiff D₁ (currentSources ends₁ n₁)
      let A₂ := symmDiff D₂ (currentSources ends₁ m₁)
      have hrew : (fun q₂ : (E₂ → ℕ) × (E₂ → ℕ) => g_dom (eSplit.symm ((n₁, m₁), q₂))) =
          fun q₂ =>
            (currentWeight J₁ n₁ * currentWeight J₁ m₁) *
            ((if currentSources ends₂ q₂.1 = A₁ ∧ (∀ v ∈ F, q₂.1 v = 0)
              then currentWeight J₂ q₂.1 else 0) *
             (if currentSources ends₂ q₂.2 = A₂ ∧ (∀ v ∈ F, q₂.2 v = 0)
              then currentWeight J₂ q₂.2 else 0)) := by
        funext ⟨n₂, m₂⟩
        have hsub1 : Sum.elim n₁ n₂ ∘ Sum.inl = n₁ := funext (Sum.elim_inl _ _)
        have hsub2 : Sum.elim m₁ m₂ ∘ Sum.inl = m₁ := funext (Sum.elim_inl _ _)
        have heval : g_dom (eSplit.symm ((n₁, m₁), (n₂, m₂))) =
            if k ≤ F.card ∧ currentSources ends₂ n₂ = A₁ ∧
               currentSources ends₂ m₂ = A₂ ∧
               (∀ v ∈ F, n₂ v = 0 ∧ m₂ v = 0)
            then (currentWeight J₁ n₁ * currentWeight J₂ n₂) *
                 (currentWeight J₁ m₁ * currentWeight J₂ m₂)
            else 0 := by
          change (if k ≤ (S_sp (Sum.elim n₁ n₂ ∘ Sum.inl) (Sum.elim m₁ m₂ ∘ Sum.inl)).card ∧
              currentSources ends (Sum.elim n₁ n₂) = D₁ ∧
              currentSources ends (Sum.elim m₁ m₂) = D₂ ∧
              (∀ v ∈ S_sp (Sum.elim n₁ n₂ ∘ Sum.inl) (Sum.elim m₁ m₂ ∘ Sum.inl),
                n₂ v = 0 ∧ m₂ v = 0)
            then currentWeight J (Sum.elim n₁ n₂) * currentWeight J (Sum.elim m₁ m₂)
            else 0) = _
          simp only [hsub1, hsub2, hsrc_sum, hwt_sum, F, A₁, A₂]
        rw [heval]
        dsimp only
        have hiff : (k ≤ F.card ∧ currentSources ends₂ n₂ = A₁ ∧
            currentSources ends₂ m₂ = A₂ ∧ ∀ v ∈ F, n₂ v = 0 ∧ m₂ v = 0) ↔
            (currentSources ends₂ n₂ = A₁ ∧ ∀ v ∈ F, n₂ v = 0) ∧
            (currentSources ends₂ m₂ = A₂ ∧ ∀ v ∈ F, m₂ v = 0) :=
          ⟨fun h => ⟨⟨h.2.1, fun v hv => (h.2.2.2 v hv).1⟩, ⟨h.2.2.1, fun v hv => (h.2.2.2 v hv).2⟩⟩,
           fun ⟨h1, h2⟩ => ⟨hkS, h1.1, h2.1, fun v hv => ⟨h1.2 v hv, h2.2 v hv⟩⟩⟩
        rw [ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)]
        have hite_mul : ∀ {P Q : Prop} [Decidable P] [Decidable Q] (a b c d : ℝ),
            (if P ∧ Q then (a * c) * (b * d) else 0) =
            (a * b) * ((if P then c else 0) * (if Q then d else 0)) := by
          intro P Q _ _ a b c d
          by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ] <;> ring
        exact hite_mul _ _ _ _
      rw [hrew, tsum_mul_left]
      have hs1 : Summable fun n₂ : E₂ → ℕ =>
          ‖if currentSources ends₂ n₂ = A₁ ∧ (∀ v ∈ F, n₂ v = 0)
           then currentWeight J₂ n₂ else 0‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun n₂ => by
            split_ifs
            · exact le_rfl
            · simp only [norm_zero]; exact norm_nonneg (currentWeight J₂ n₂))
          (summable_currentWeight_norm J₂)
      have hs2 : Summable fun m₂ : E₂ → ℕ =>
          ‖if currentSources ends₂ m₂ = A₂ ∧ (∀ v ∈ F, m₂ v = 0)
           then currentWeight J₂ m₂ else 0‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun m₂ => by
            split_ifs
            · exact le_rfl
            · simp only [norm_zero]; exact norm_nonneg (currentWeight J₂ m₂))
          (summable_currentWeight_norm J₂)
      rw [← tsum_mul_tsum_of_summable_norm hs1 hs2]
      have hb1 := currentPartition_zero_finset_le ends₂ hJ₂ A₁ F
      have hb2 := currentPartition_zero_finset_le ends₂ hJ₂ A₂ F
      have hprod_cosh : ∏ _v ∈ F, Real.cosh h_val = Real.cosh h_val ^ F.card :=
        Finset.prod_const _
      dsimp only [J₂] at hb1 hb2
      rw [hprod_cosh] at hb1 hb2
      have hcosh_le : Real.cosh h_val ^ k ≤ Real.cosh h_val ^ F.card :=
        pow_le_pow_right₀ (one_le_cosh_local h_val) hkS
      have hb1' : (∑' n₂ : E₂ → ℕ, if currentSources ends₂ n₂ = A₁ ∧ (∀ v ∈ F, n₂ v = 0)
          then currentWeight J₂ n₂ else 0) ≤
          currentPartition ends₂ J₂ A₁ / Real.cosh h_val ^ k :=
        hb1.trans (div_le_div_of_nonneg_left (currentPartition_nonneg _ hJ₂ _)
          (pow_pos (Real.cosh_pos h_val) k) hcosh_le)
      have hb2' : (∑' m₂ : E₂ → ℕ, if currentSources ends₂ m₂ = A₂ ∧ (∀ v ∈ F, m₂ v = 0)
          then currentWeight J₂ m₂ else 0) ≤
          currentPartition ends₂ J₂ A₂ / Real.cosh h_val ^ k :=
        hb2.trans (div_le_div_of_nonneg_left (currentPartition_nonneg _ hJ₂ _)
          (pow_pos (Real.cosh_pos h_val) k) hcosh_le)
      have hmul := mul_le_mul hb1' hb2'
        (tsum_nonneg fun _ => by split_ifs <;> [exact currentWeight_nonneg hJ₂ _; exact le_rfl])
        (div_nonneg (currentPartition_nonneg _ hJ₂ _) (pow_pos (Real.cosh_pos h_val) k).le)
      have hmul2 := mul_le_mul_of_nonneg_left hmul
        (mul_nonneg (currentWeight_nonneg hJ₁ n₁) (currentWeight_nonneg hJ₁ m₁))
      refine hmul2.trans_eq ?_
      rw [two_mul, pow_add]
      ring
    · have hzero : ∀ q₂ : (E₂ → ℕ) × (E₂ → ℕ), g_dom (eSplit.symm ((n₁, m₁), q₂)) = 0 := by
        intro ⟨n₂, m₂⟩
        have hsub1 : Sum.elim n₁ n₂ ∘ Sum.inl = n₁ := funext (Sum.elim_inl _ _)
        have hsub2 : Sum.elim m₁ m₂ ∘ Sum.inl = m₁ := funext (Sum.elim_inl _ _)
        change (if k ≤ (S_sp (Sum.elim n₁ n₂ ∘ Sum.inl) (Sum.elim m₁ m₂ ∘ Sum.inl)).card ∧
            currentSources ends (Sum.elim n₁ n₂) = D₁ ∧
            currentSources ends (Sum.elim m₁ m₂) = D₂ ∧
            (∀ v ∈ S_sp (Sum.elim n₁ n₂ ∘ Sum.inl) (Sum.elim m₁ m₂ ∘ Sum.inl),
              n₂ v = 0 ∧ m₂ v = 0)
          then currentWeight J (Sum.elim n₁ n₂) * currentWeight J (Sum.elim m₁ m₂)
          else 0) = 0
        simp only [hsub1, hsub2, hkS, false_and, ↓reduceIte]
      simp_rw [hzero, tsum_zero]
      exact hnn_rhs
  have hs_sp_aux : ∀ X : Finset W, Summable fun n₁ : E₁ → ℕ =>
      ‖currentWeight J₁ n₁ * currentPartition ends₂ J₂ (symmDiff X (currentSources ends₁ n₁))‖ := by
    intro X
    have htot : ∀ n₁ : E₁ → ℕ,
        currentPartition ends₂ J₂ (symmDiff X (currentSources ends₁ n₁)) ≤
          ∏ _v : E₂, Real.exp h_val := by
      intro n₁
      rw [currentPartition_def, ← tsum_currentWeight_eq_prod_exp J₂]
      exact (Summable.of_norm_bounded (summable_currentWeight_norm J₂)
        fun m => by
          split_ifs
          · exact le_rfl
          · simp only [norm_zero]; exact norm_nonneg (currentWeight J₂ m)).tsum_le_tsum
        (fun m => by split_ifs <;> [exact le_rfl; exact currentWeight_nonneg hJ₂ m])
        (summable_currentWeight J₂)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n₁ => ?_)
      ((summable_currentWeight_norm J₁).mul_right (∏ _v : E₂, Real.exp h_val))
    rw [norm_mul, Real.norm_of_nonneg (currentPartition_nonneg _ hJ₂ _)]
    exact mul_le_mul_of_nonneg_left (htot n₁) (norm_nonneg _)
  have hs_sp1 := hs_sp_aux D₁
  have hs_sp2 := hs_sp_aux D₂
  have hs_rhs : Summable fun q₁ : (E₁ → ℕ) × (E₁ → ℕ) =>
      (currentWeight J₁ q₁.1 *
        currentPartition ends₂ J₂ (symmDiff D₁ (currentSources ends₁ q₁.1))) *
      (currentWeight J₁ q₁.2 *
        currentPartition ends₂ J₂ (symmDiff D₂ (currentSources ends₁ q₁.2))) /
      (Real.cosh h_val ^ (2 * k)) :=
    (summable_mul_of_summable_norm hs_sp1 hs_sp2).div_const _
  have hJ : ∀ e : E₁ ⊕ E₂, 0 ≤ J e := fun e => by
    cases e with
    | inl e₁ => exact hJ₁ e₁
    | inr e₂ => exact hJ₂ e₂
  have hs_fib : Summable fun q₁ : (E₁ → ℕ) × (E₁ → ℕ) =>
      ∑' q₂ : (E₂ → ℕ) × (E₂ → ℕ), g_dom (eSplit.symm (q₁, q₂)) :=
    Summable.of_nonneg_of_le
      (fun q₁ => tsum_nonneg fun q₂ => by
        dsimp only [g_dom]
        split_ifs
        · exact mul_nonneg (currentWeight_nonneg hJ _) (currentWeight_nonneg hJ _)
        · exact le_rfl)
      hfiber_le hs_rhs
  refine (hs_fib.tsum_le_tsum hfiber_le hs_rhs).trans_eq ?_
  rw [tsum_div_const, ← tsum_mul_tsum_of_summable_norm hs_sp1 hs_sp2,
    ← currentPartition_sum_split ends₁ ends₂ J₁ J₂ D₁,
    ← currentPartition_sum_split ends₁ ends₂ J₁ J₂ D₂]

private lemma finite_volume_tail_le {d : ℕ} {h_min : ℝ} (hh0 : 0 < h_min)
    {u : ℝ × ℝ} (hu1 : 0 ≤ u.1) (huh : h_min ≤ u.2)
    (V : Finset (ZLat d)) (h0V : (0 : ZLat d) ∈ V) (x : ZLat d) {k : ℕ} (_hk : 1 ≤ k) :
    let a₀ : ℝ := 2 * Real.log (Real.cosh h_min)
    (∑ C ∈ clustersInFinset V,
      if k ≤ C.verts.card then a_cluster d u.1 C x * q_graph V u C.verts else 0)
      ≤ Real.exp (-a₀ * (k : ℝ)) := by
  let _ : DecidableEq V := inferInstance
  let _ : DecidableEq (Option V) := inferInstance
  classical
  intro a₀
  have hu2_pos : 0 < u.2 := lt_of_lt_of_le hh0 huh
  by_cases hxV : x ∈ V
  · let x₀ : V := ⟨0, h0V⟩
    let x₁ : V := ⟨x, hxV⟩
    let A : Finset (Option V) := {some x₀, none}
    let B : Finset (Option V) := {some x₁, none}
    let D₂ : Finset (Option V) := symmDiff A B
    have hZ_pos : 0 < Z_tilde V (u.1 • nnAdj V) u.2 := Z_tilde_pos _ _ _
    have hZsq_pos : 0 < (Z_tilde V (u.1 • nnAdj V) u.2) ^ 2 := sq_pos_of_pos hZ_pos
    rw [← mul_le_mul_iff_right₀ hZsq_pos, Finset.mul_sum]
    -- Express LHS as tsum over clusters C with k ≤ C.verts.card
    have hLHS : ∑ C ∈ clustersInFinset V,
        Z_tilde V (u.1 • nnAdj V) u.2 ^ 2 *
          (if k ≤ C.verts.card then a_cluster d u.1 C x * q_graph V u C.verts else 0) =
        ∑' p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ),
          ∑ C ∈ clustersInFinset V,
            if k ≤ C.verts.card ∧ IsClusterCurrentPair V x₀ x₁ C p
            then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
            else 0 := by
      have hsumm_C : ∀ C : SpatialCluster d,
          Summable fun p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ) =>
            if k ≤ C.verts.card ∧ IsClusterCurrentPair V x₀ x₁ C p
            then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
            else 0 :=
        fun C => Summable.of_norm_bounded (summable_double_ghost_norm V u) fun _ => by
          split_ifs
          · exact le_rfl
          · simp only [norm_zero]; exact norm_nonneg _
      rw [Summable.tsum_finsetSum fun C _ => hsumm_C C]
      refine Finset.sum_congr rfl fun C hC => ?_
      have hCV : C.verts ⊆ V := (mem_clustersInFinset_iff V C).mp hC
      by_cases hkC : k ≤ C.verts.card
      · simp only [hkC, ↓reduceIte, true_and]
        by_cases h0x : (0 : ZLat d) ∈ C.verts ∧ x ∈ C.verts
        · rw [tsum_isClusterCurrentPair_eq V u x₀ x₁ rfl C hCV h0x.1 h0x.2]
          unfold q_graph
          dsimp only [x₁]
          field_simp [hZ_pos.ne']
        · have ha0 : a_cluster d u.1 C x = 0 := by
            unfold a_cluster; exact ite_eq_right_iff.mpr fun h => (h0x h).elim
          have hall0 : ∀ p, (if IsClusterCurrentPair V x₀ x₁ C p
              then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
              else 0) = 0 := by
            intro p
            have hnot : ¬ IsClusterCurrentPair V x₀ x₁ C p := fun h => h0x ⟨h.2.1, h.2.2.1⟩
            simp [hnot]
          simp [ha0, hall0]
      · simp [hkC]
    rw [hLHS]
    -- Bound pointwise by spatial reachable component S_sp of size ≥ k with zero ghost currents on S_sp
    let S_sp (n_sp m_sp : GhostSpEdge V → ℕ) : Finset V :=
      Finset.univ.filter (fun v : V => (spatialOpenGraph V n_sp m_sp).Reachable x₀ v)
    let g_dom : (GhostEdge V → ℕ) × (GhostEdge V → ℕ) → ℝ := fun p =>
      if k ≤ (S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl)).card ∧
         currentSources (ghostEnds V) p.1 = ∅ ∧
         currentSources (ghostEnds V) p.2 = D₂ ∧
         (∀ v ∈ S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl),
           p.1 (Sum.inr v) = 0 ∧ p.2 (Sum.inr v) = 0)
      then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
      else 0
    have hJ_nn : ∀ eg : GhostEdge V, 0 ≤ ghostCoupling V u eg := by
      intro eg; cases eg <;> [exact hu1; exact hu2_pos.le]
    have hpt_le : ∀ p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ),
        (∑ C ∈ clustersInFinset V,
          if k ≤ C.verts.card ∧ IsClusterCurrentPair V x₀ x₁ C p
          then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
          else 0) ≤
        g_dom p := by
      intro p
      by_cases hex : ∃ C ∈ clustersInFinset V, k ≤ C.verts.card ∧ IsClusterCurrentPair V x₀ x₁ C p
      · rcases hex with ⟨C₀, hC₀_mem, hkC₀, hC₀⟩
        rw [Finset.sum_eq_single C₀]
        · have hr := (isClusterCurrentPair_reachable_iff V x₀ x₁ rfl C₀ p hC₀).2
          have hS_eq : (S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl)).image Subtype.val = C₀.verts := by
            ext z
            simp only [S_sp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨v, hv, heq⟩ => heq ▸ (hr v).mp hv,
              fun hz => ⟨⟨z, hC₀.1 hz⟩, (hr ⟨z, hC₀.1 hz⟩).mpr hz, rfl⟩⟩
          have hcard_eq : (S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl)).card = C₀.verts.card := by
            rw [← hS_eq, Finset.card_image_of_injective _ Subtype.val_injective]
          have hgh0 : ∀ v ∈ S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl),
              p.1 (Sum.inr v) = 0 ∧ p.2 (Sum.inr v) = 0 := by
            intro v hv
            have hvC : v.1 ∈ C₀.verts := (hr v).mp (Finset.mem_filter.mp hv).2
            exact hC₀.2.2.2.2.2.2 v hvC
          have hdom_true : k ≤ (S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl)).card ∧
              currentSources (ghostEnds V) p.1 = ∅ ∧
              currentSources (ghostEnds V) p.2 = D₂ ∧
              (∀ v ∈ S_sp (p.1 ∘ Sum.inl) (p.2 ∘ Sum.inl),
                p.1 (Sum.inr v) = 0 ∧ p.2 (Sum.inr v) = 0) :=
            ⟨hcard_eq.symm ▸ hkC₀, hC₀.2.2.2.1, hC₀.2.2.2.2.1, hgh0⟩
          dsimp only [g_dom]
          rw [ite_eq_left_iff.mpr fun h => (h ⟨hkC₀, hC₀⟩).elim,
            ite_eq_left_iff.mpr fun h => (h hdom_true).elim]
        · intro C _ hne
          have hnot : ¬ (k ≤ C.verts.card ∧ IsClusterCurrentPair V x₀ x₁ C p) :=
            fun h => hne (isClusterCurrentPair_unique V x₀ x₁ rfl h.2 hC₀)
          simp [hnot]
        · intro hnotMem; exact (hnotMem hC₀_mem).elim
      · push Not at hex
        rw [Finset.sum_eq_zero fun C hC => by
          have hnot : ¬ (k ≤ C.verts.card ∧ IsClusterCurrentPair V x₀ x₁ C p) :=
            fun h => hex C hC h.1 h.2
          simp [hnot]]
        dsimp [g_dom]
        split_ifs
        · exact mul_nonneg (currentWeight_nonneg hJ_nn p.1) (currentWeight_nonneg hJ_nn p.2)
        · exact le_rfl
    have hs_lhs : Summable fun p : (GhostEdge V → ℕ) × (GhostEdge V → ℕ) =>
        ∑ C ∈ clustersInFinset V,
          if k ≤ C.verts.card ∧ IsClusterCurrentPair V x₀ x₁ C p
          then currentWeight (ghostCoupling V u) p.1 * currentWeight (ghostCoupling V u) p.2
          else 0 :=
      summable_sum fun C _ => Summable.of_norm_bounded (summable_double_ghost_norm V u) fun _ => by
        split_ifs
        · exact le_rfl
        · simp only [norm_zero]; exact norm_nonneg _
    have hs_gdom : Summable g_dom :=
      Summable.of_norm_bounded (summable_double_ghost_norm V u) fun _ => by
        dsimp only [g_dom]
        split_ifs
        · exact le_rfl
        · simp only [norm_zero]; exact norm_nonneg _
    refine (hs_lhs.tsum_le_tsum hpt_le hs_gdom).trans ?_
    have hconv_ite : ∀ (P : Prop) (d1 d2 : Decidable P) (a b : ℝ),
        @ite ℝ P d1 a b = @ite ℝ P d2 a b :=
      fun _ d1 d2 _ _ => by cases Subsingleton.elim d1 d2; rfl
    have hg_le : (∑' p, g_dom p) ≤
        (currentPartition (ghostEnds V) (ghostCoupling V u) ∅ *
         currentPartition (ghostEnds V) (ghostCoupling V u) D₂) /
        (Real.cosh u.2 ^ (2 * k)) := by
      refine (le_of_eq (tsum_congr fun p => ?_)).trans
        (doubleCurrent_sum_zero_subset_le (ghostSpEnds V) (ghostGhEnds V)
          (fun _ => hu1) hu2_pos.le S_sp ∅ D₂ k)
      exact hconv_ite _ _ _ _ _
    refine hg_le.trans ?_
    -- Bound Z_V^{D₂} ≤ Z_V^∅ because ⟨σ_{x₀} σ_{x₁}⟩_V ≤ 1
    have hZD_le : currentPartition (ghostEnds V) (ghostCoupling V u) D₂ ≤
        currentPartition (ghostEnds V) (ghostCoupling V u) ∅ := by
      have hexp_le1 : isingExpect 1 (u.1 • nnAdj V) (fun _ => u.2)
          (fun σ => isingSpinProd {x₀} σ * isingSpinProd {x₁} σ) ≤ 1 := by
        rw [isingExpect_eq_tsum, div_le_one (isingPartition_pos _ _ _),
          isingPartition_eq_tsum, tsum_fintype, tsum_fintype]
        refine Finset.sum_le_sum fun σ _ => ?_
        have hbw : 0 ≤ isingBoltzmannWeight 1 (u.1 • nnAdj V) (fun _ => u.2) σ :=
          (isingBoltzmannWeight_pos _ _ _ σ).le
        have hsp : isingSpinProd {x₀} σ * isingSpinProd {x₁} σ ≤ 1 := by
          rw [isingSpinProd_singleton, isingSpinProd_singleton]
          have habs : |isingSpin (σ x₀) * isingSpin (σ x₁)| = 1 := by
            rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
          exact (le_abs_self _).trans_eq habs
        nlinarith
      rw [isingExpect_pair_eq_ghost_div V u x₀ x₁,
        div_le_one (by rw [currentPartition_ghost_empty_eq_Z_tilde]; exact hZ_pos)] at hexp_le1
      exact hexp_le1
    rw [currentPartition_ghost_empty_eq_Z_tilde V u] at hZD_le ⊢
    have hcosh_mono : Real.cosh h_min ≤ Real.cosh u.2 := by
      rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
      have hp1 : 0 < Real.exp h_min := Real.exp_pos h_min
      have hp2 : 0 < Real.exp u.2 := Real.exp_pos u.2
      have hle : Real.exp h_min ≤ Real.exp u.2 := Real.exp_le_exp.mpr huh
      have h1 : 1 ≤ Real.exp h_min := Real.one_le_exp hh0.le
      have hid : (Real.exp u.2 + (Real.exp u.2)⁻¹) - (Real.exp h_min + (Real.exp h_min)⁻¹) =
          (Real.exp u.2 - Real.exp h_min) * (Real.exp h_min * Real.exp u.2 - 1) /
            (Real.exp h_min * Real.exp u.2) := by
        field_simp [hp1.ne', hp2.ne']; ring
      have hnn : 0 ≤ (Real.exp u.2 - Real.exp h_min) * (Real.exp h_min * Real.exp u.2 - 1) /
          (Real.exp h_min * Real.exp u.2) :=
        div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos hp1 hp2).le
      linarith
    have hexp_a0 : (Real.cosh h_min ^ (2 * k))⁻¹ = Real.exp (-a₀ * (k : ℝ)) := by
      dsimp [a₀]
      have hcp : 0 < Real.cosh h_min := Real.cosh_pos h_min
      rw [show -(2 * Real.log (Real.cosh h_min)) * (k : ℝ) =
          -(((2 * k : ℕ) : ℝ) * Real.log (Real.cosh h_min)) by push_cast; ring,
        Real.exp_neg, mul_comm ((2 * k : ℕ) : ℝ), Real.exp_mul, Real.exp_log hcp,
        Real.rpow_natCast]
    calc (Z_tilde V (u.1 • nnAdj V) u.2 * currentPartition (ghostEnds V) (ghostCoupling V u) D₂) /
            Real.cosh u.2 ^ (2 * k)
        ≤ (Z_tilde V (u.1 • nnAdj V) u.2 * Z_tilde V (u.1 • nnAdj V) u.2) /
            Real.cosh u.2 ^ (2 * k) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hZD_le hZ_pos.le)
            (pow_pos (Real.cosh_pos u.2) _).le
      _ ≤ Z_tilde V (u.1 • nnAdj V) u.2 ^ 2 / Real.cosh h_min ^ (2 * k) := by
          rw [← sq]
          exact div_le_div_of_nonneg_left hZsq_pos.le
            (pow_pos (Real.cosh_pos h_min) _)
            (pow_le_pow_left₀ (Real.cosh_pos h_min).le hcosh_mono _)
      _ = Z_tilde V (u.1 • nnAdj V) u.2 ^ 2 * Real.exp (-a₀ * (k : ℝ)) := by
          rw [div_eq_mul_inv, hexp_a0]
  · -- x ∉ box d n: every term on LHS is 0 ≤ exp(-a₀ * k)
    have h0_lhs : (∑ C ∈ clustersInFinset V,
        if k ≤ C.verts.card then a_cluster d u.1 C x * q_graph V u C.verts else 0) = 0 := by
      refine Finset.sum_eq_zero fun C hC => ?_
      have hCV : C.verts ⊆ V := (mem_clustersInFinset_iff V C).mp hC
      have hxnot : x ∉ C.verts := fun hxC => hxV (hCV hxC)
      have ha0 : a_cluster d u.1 C x = 0 := by
        unfold a_cluster; exact ite_eq_right_iff.mpr fun h => (hxnot h.2).elim
      simp [ha0]
    rw [h0_lhs]
    exact (Real.exp_pos _).le

private lemma tendsto_finset_sum_local {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {g : α → ℝ}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (nhds (g a))) :
    Tendsto (fun n : ℕ => ∑ a ∈ s, f a n) atTop (nhds (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma hasSum_w_cluster_and_tail {d : ℕ} (ext : ExternalIsingInputs d)
    {β_min β_max h_min h_max : ℝ}
    (hβ0 : 0 < β_min) (hβ : β_min ≤ β_max) (hh0 : 0 < h_min) (hh : h_min ≤ h_max)
    {u : ℝ × ℝ} (huβ : β_min ≤ u.1 ∧ u.1 ≤ β_max) (huh : h_min ≤ u.2 ∧ u.2 ≤ h_max)
    (x : ZLat d) :
    let a₀ : ℝ := 2 * Real.log (Real.cosh h_min)
    HasSum (fun C : SpatialCluster d => w_cluster d u C x) (G_inf d u x) ∧
    ∀ k : ℕ, 1 ≤ k →
      (∑' C : SpatialCluster d,
        if k ≤ C.verts.card then w_cluster d u C x else 0)
        ≤ Real.exp (-a₀ * (k : ℝ)) := by
  classical
  intro a₀
  have hu1_pos : 0 < u.1 := lt_of_lt_of_le hβ0 huβ.1
  have hu2_pos : 0 < u.2 := lt_of_lt_of_le hh0 huh.1
  have hu_nz : u ∈ nonzeroFieldDomain := ⟨hu1_pos, hu2_pos.ne'⟩
  rcases ext.lml_tendsto_G u hu_nz x with ⟨LG, hLG_tendsto⟩
  have hG_eq : G_inf d u x = LG := hLG_tendsto.limUnder_eq
  rw [hG_eq]
  have hq_tendsto : ∀ S : Finset (ZLat d),
      Tendsto (fun n : ℕ => q_graph (box d n) u S) atTop (nhds (q_inf d u S)) :=
    fun S => (tendsto_q_graph_and_translate ext hβ0 hβ hh0 hh S huβ huh).1
  have hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S :=
    fun S => (tendsto_q_graph_and_translate ext hβ0 hβ hh0 hh S huβ huh).2.1
  have hw_nn : ∀ C : SpatialCluster d, 0 ≤ w_cluster d u C x :=
    fun C => mul_nonneg (a_cluster_nonneg hu1_pos.le C x) (hq_pos C.verts).le
  have hfin_le_G : ∀ F : Finset (SpatialCluster d),
      ∑ C ∈ F, w_cluster d u C x ≤ LG := by
    intro F
    let F₀ := F.filter (fun C : SpatialCluster d => (0 : ZLat d) ∈ C.verts)
    have hsum_F₀ : ∑ C ∈ F, w_cluster d u C x = ∑ C ∈ F₀, w_cluster d u C x := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun C : SpatialCluster d => (0 : ZLat d) ∈ C.verts) F)]
      intro C hCF hnot
      have h0not : (0 : ZLat d) ∉ C.verts := fun h0 => hnot (Finset.mem_filter.mpr ⟨hCF, h0⟩)
      unfold w_cluster a_cluster
      rw [ite_eq_right_iff.mpr fun h => (h0not h.1).elim, zero_mul]
    rw [hsum_F₀]
    let N : ℕ := F₀.sup (fun C => C.verts.card)
    have hle_box : ∀ n : ℕ, N ≤ n →
        ∑ C ∈ F₀, a_cluster d u.1 C x * q_graph (box d n) u C.verts ≤ G_box d n u x := by
      intro n hn
      rw [G_box_eq_sum_clusters n u x]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun C _ _ => mul_nonneg (a_cluster_nonneg hu1_pos.le C x) (q_graph_pos _ _ _).le)
      intro C hC
      rw [mem_clustersInFinset_iff]
      have h0C : (0 : ZLat d) ∈ C.verts := (Finset.mem_filter.mp hC).2
      have hcard : C.verts.card ≤ n :=
        (Finset.le_sup (f := fun C' : SpatialCluster d => C'.verts.card) hC).trans hn
      exact cluster_verts_subset_box C h0C hcard
    have hlim_lhs : Tendsto
        (fun n : ℕ => ∑ C ∈ F₀, a_cluster d u.1 C x * q_graph (box d n) u C.verts)
        atTop (nhds (∑ C ∈ F₀, w_cluster d u C x)) :=
      tendsto_finset_sum_local F₀ fun C _ => (hq_tendsto C.verts).const_mul (a_cluster d u.1 C x)
    exact le_of_tendsto_of_tendsto hlim_lhs hLG_tendsto
      (Filter.eventually_atTop.mpr ⟨N, hle_box⟩)
  have hsumm_w : Summable (fun C : SpatialCluster d => w_cluster d u C x) :=
    summable_of_sum_le hw_nn hfin_le_G
  have htsum_le_G : (∑' C : SpatialCluster d, w_cluster d u C x) ≤ LG :=
    hsumm_w.tsum_le_of_sum_le hfin_le_G
  have htail_inf : ∀ k : ℕ, 1 ≤ k →
      (∑' C : SpatialCluster d,
        if k ≤ C.verts.card then w_cluster d u C x else 0)
        ≤ Real.exp (-a₀ * (k : ℝ)) := by
    intro k hk
    have hsumm_tk : Summable (fun C : SpatialCluster d =>
        if k ≤ C.verts.card then w_cluster d u C x else 0) :=
      Summable.of_nonneg_of_le (fun C => by split_ifs <;> [exact hw_nn C; exact le_rfl])
        (fun C => by split_ifs <;> [exact le_rfl; exact hw_nn C]) hsumm_w
    refine hsumm_tk.tsum_le_of_sum_le fun F => ?_
    let F₀ := F.filter (fun C : SpatialCluster d => (0 : ZLat d) ∈ C.verts)
    have hsum_F₀ : ∑ C ∈ F, (if k ≤ C.verts.card then w_cluster d u C x else 0) =
        ∑ C ∈ F₀, (if k ≤ C.verts.card then w_cluster d u C x else 0) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun C : SpatialCluster d => (0 : ZLat d) ∈ C.verts) F)]
      intro C hCF hnot
      have h0not : (0 : ZLat d) ∉ C.verts := fun h0 => hnot (Finset.mem_filter.mpr ⟨hCF, h0⟩)
      have hw0 : w_cluster d u C x = 0 := by
        unfold w_cluster a_cluster
        rw [ite_eq_right_iff.mpr fun h => (h0not h.1).elim, zero_mul]
      simp [hw0]
    rw [hsum_F₀]
    let N : ℕ := F₀.sup (fun C => C.verts.card)
    have hle_tail_n : ∀ n : ℕ, N ≤ n →
        ∑ C ∈ F₀, (if k ≤ C.verts.card
          then a_cluster d u.1 C x * q_graph (box d n) u C.verts else 0)
          ≤ Real.exp (-a₀ * (k : ℝ)) := by
      intro n hn
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun C _ _ => by
          split_ifs
          · exact mul_nonneg (a_cluster_nonneg hu1_pos.le C x) (q_graph_pos _ _ _).le
          · exact le_rfl)).trans (finite_volume_tail_le hh0 hu1_pos.le huh.1 (box d n) (zero_mem_box d n) x hk)
      intro C hC
      rw [mem_clustersInFinset_iff]
      have h0C : (0 : ZLat d) ∈ C.verts := (Finset.mem_filter.mp hC).2
      have hcard : C.verts.card ≤ n :=
        (Finset.le_sup (f := fun C' : SpatialCluster d => C'.verts.card) hC).trans hn
      exact cluster_verts_subset_box C h0C hcard
    have hlim_lhs : Tendsto
        (fun n : ℕ => ∑ C ∈ F₀, (if k ≤ C.verts.card
          then a_cluster d u.1 C x * q_graph (box d n) u C.verts else 0))
        atTop (nhds (∑ C ∈ F₀, if k ≤ C.verts.card then w_cluster d u C x else 0)) :=
      tendsto_finset_sum_local F₀ fun C _ => by
        by_cases hkC : k ≤ C.verts.card
        · simp only [hkC, ↓reduceIte]
          exact (hq_tendsto C.verts).const_mul (a_cluster d u.1 C x)
        · simp [hkC]
    exact le_of_tendsto hlim_lhs (Filter.eventually_atTop.mpr ⟨N, hle_tail_n⟩)
  have hG_le_tsum : LG ≤ ∑' C : SpatialCluster d, w_cluster d u C x := by
    have h_for_k : ∀ k : ℕ, 1 ≤ k →
        LG ≤ (∑' C : SpatialCluster d, w_cluster d u C x) + Real.exp (-a₀ * (k : ℝ)) := by
      intro k hk
      let F_k : Finset (SpatialCluster d) :=
        (clustersInFinset (box d k)).filter
          (fun C : SpatialCluster d => (0 : ZLat d) ∈ C.verts ∧ C.verts.card < k)
      have hle_n : ∀ n : ℕ, k ≤ n →
          G_box d n u x ≤
            (∑ C ∈ F_k, a_cluster d u.1 C x * q_graph (box d n) u C.verts) +
              Real.exp (-a₀ * (k : ℝ)) := by
        intro n _
        rw [G_box_eq_sum_clusters n u x]
        have hsplit : ∑ C ∈ clustersInFinset (box d n),
            a_cluster d u.1 C x * q_graph (box d n) u C.verts =
            (∑ C ∈ clustersInFinset (box d n),
              if (0 : ZLat d) ∈ C.verts ∧ C.verts.card < k
              then a_cluster d u.1 C x * q_graph (box d n) u C.verts else 0) +
            (∑ C ∈ clustersInFinset (box d n),
              if k ≤ C.verts.card
              then a_cluster d u.1 C x * q_graph (box d n) u C.verts else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun C _ => ?_
          by_cases hkC : C.verts.card < k
          · have hnot : ¬ k ≤ C.verts.card := not_le.mpr hkC
            by_cases h0C : (0 : ZLat d) ∈ C.verts
            · simp [h0C, hkC, hnot]
            · have ha0 : a_cluster d u.1 C x = 0 := by
                unfold a_cluster; exact ite_eq_right_iff.mpr fun h => (h0C h.1).elim
              simp [h0C, hkC, hnot, ha0]
          · have hge : k ≤ C.verts.card := not_lt.mp hkC
            simp [hkC, hge]
        rw [hsplit]
        refine add_le_add ?_ (finite_volume_tail_le hh0 hu1_pos.le huh.1 (box d n) (zero_mem_box d n) x hk)
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun C _ _ => mul_nonneg (a_cluster_nonneg hu1_pos.le C x) (q_graph_pos _ _ _).le)
        intro C hC
        rcases Finset.mem_filter.mp hC with ⟨_, h0C, hkC⟩
        exact Finset.mem_filter.mpr
          ⟨(mem_clustersInFinset_iff _ C).mpr (cluster_verts_subset_box C h0C hkC.le), h0C, hkC⟩
      have hlim_rhs : Tendsto
          (fun n : ℕ => (∑ C ∈ F_k, a_cluster d u.1 C x * q_graph (box d n) u C.verts) +
            Real.exp (-a₀ * (k : ℝ)))
          atTop (nhds ((∑ C ∈ F_k, w_cluster d u C x) + Real.exp (-a₀ * (k : ℝ)))) :=
        (tendsto_finset_sum_local F_k fun C _ =>
          (hq_tendsto C.verts).const_mul (a_cluster d u.1 C x)).add tendsto_const_nhds
      have h1 : LG ≤ (∑ C ∈ F_k, w_cluster d u C x) + Real.exp (-a₀ * (k : ℝ)) :=
        le_of_tendsto_of_tendsto hLG_tendsto hlim_rhs (Filter.eventually_atTop.mpr ⟨k, hle_n⟩)
      exact h1.trans (add_le_add (hsumm_w.sum_le_tsum F_k fun C _ => hw_nn C) le_rfl)
    have hcosh_gt1 : 1 < Real.cosh h_min := by
      rw [Real.cosh_eq, Real.exp_neg]
      have hexp : 1 < Real.exp h_min := Real.one_lt_exp_iff.mpr hh0
      have hp : 0 < Real.exp h_min := Real.exp_pos h_min
      have hsq : 0 < (Real.exp h_min - 1) ^ 2 := sq_pos_of_pos (by linarith)
      have hid : Real.exp h_min + (Real.exp h_min)⁻¹ - 2 =
          (Real.exp h_min - 1) ^ 2 / Real.exp h_min := by
        field_simp [hp.ne']; ring
      linarith [div_pos hsq hp]
    have ha0_pos : 0 < a₀ := mul_pos (by norm_num) (Real.log_pos hcosh_gt1)
    have htend_rhs : Tendsto
        (fun k : ℕ => (∑' C : SpatialCluster d, w_cluster d u C x) +
          Real.exp (-a₀ * ((k + 1 : ℕ) : ℝ)))
        atTop (nhds ((∑' C : SpatialCluster d, w_cluster d u C x) + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h1 : Tendsto (fun k : ℕ => -a₀ * ((k + 1 : ℕ) : ℝ)) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith [ha0_pos])
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact Real.tendsto_exp_atBot.comp h1
    have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs
      (Filter.eventually_atTop.mpr ⟨0, fun k _ => h_for_k (k + 1) (Nat.succ_pos k)⟩)
    linarith [hle0]
  exact ⟨le_antisymm htsum_le_G hG_le_tsum ▸ hsumm_w.hasSum, htail_inf⟩

/-! ### Stage 3: Derivative bounds and multiplicative cluster-weight comparison -/

private lemma hasDerivAt_sinh_local (t : ℝ) : HasDerivAt Real.sinh (Real.cosh t) t := by
  have hfun : Real.sinh = fun x : ℝ => (Real.exp x - Real.exp (-x)) / 2 :=
    funext Real.sinh_eq
  rw [hfun, Real.cosh_eq]
  have hneg : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  refine (((Real.hasDerivAt_exp t).sub hneg).div_const 2).congr_deriv ?_
  ring

private lemma hasDerivAt_cosh_local (t : ℝ) : HasDerivAt Real.cosh (Real.sinh t) t := by
  have hfun : Real.cosh = fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2 :=
    funext Real.cosh_eq
  rw [hfun, Real.sinh_eq]
  have hneg : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  refine (((Real.hasDerivAt_exp t).add hneg).div_const 2).congr_deriv ?_
  ring

private lemma sinh_pos_of_pos_local {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma cosh_gt_one_of_pos_local {t : ℝ} (ht : 0 < t) : 1 < Real.cosh t := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hexp : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have hp : 0 < Real.exp t := Real.exp_pos t
  have hsq : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hid : Real.exp t + (Real.exp t)⁻¹ - 2 = (Real.exp t - 1) ^ 2 / Real.exp t := by
    field_simp [hp.ne']; ring
  linarith [div_pos hsq hp]

private lemma sinh_mono_nonneg_local {a b : ℝ} (hab : a ≤ b) : Real.sinh a ≤ Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h2 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma cosh_mono_nonneg_local {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have hp1 : 0 < Real.exp a := Real.exp_pos a
  have hp2 : 0 < Real.exp b := Real.exp_pos b
  have hle : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have hid : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
      (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) / (Real.exp a * Real.exp b) := by
    field_simp [hp1.ne', hp2.ne']; ring
  have hnn : 0 ≤ (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
      (Real.exp a * Real.exp b) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos hp1 hp2).le
  linarith

private lemma mvt_interval_bound {f f' : ℝ → ℝ} {a b M : ℝ} (_hM : 0 ≤ M)
    (hdf : ∀ t ∈ Set.Icc (min a b) (max a b), HasDerivAt f (f' t) t)
    (hbdd : ∀ t ∈ Set.Icc (min a b) (max a b), |f' t| ≤ M) :
    |f a - f b| ≤ M * |a - b| := by
  by_cases hab : a = b
  · subst hab; simp
  · have hlt : min a b < max a b := min_lt_max.mpr hab
    obtain ⟨c, ⟨hc1, hc2⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht => (hdf t ht).continuousAt.continuousWithinAt)
      (fun t ht => hdf t ⟨ht.1.le, ht.2.le⟩)
    have hdiff_max_min : |f (max a b) - f (min a b)| = |f a - f b| := by
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h, abs_sub_comm]
      · rw [min_eq_right h, max_eq_left h]
    have harg_max_min : max a b - min a b = |a - b| := by
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    have hpos : 0 < max a b - min a b := sub_pos.mpr hlt
    have heq : f (max a b) - f (min a b) = f' c * (max a b - min a b) :=
      ((eq_div_iff hpos.ne').mp hc_eq).symm
    rw [← hdiff_max_min, heq, abs_mul, abs_of_pos hpos, harg_max_min]
    exact mul_le_mul_of_nonneg_right (hbdd c ⟨hc1.le, hc2.le⟩) (abs_nonneg _)

private lemma edgeParityWeight_le_exp_mul {β_min β_max : ℝ} (hβ0 : 0 < β_min)
    {β₁ β₂ : ℝ} (hβ₁ : β_min ≤ β₁ ∧ β₁ ≤ β_max) (hβ₂ : β_min ≤ β₂ ∧ β₂ ≤ β_max)
    (s : Fin 3) :
    let K_a : ℝ := max (Real.cosh β_max / Real.sinh β_min)
      (Real.sinh β_max / (Real.cosh β_min - 1))
    edgeParityWeight β₁ s ≤ Real.exp (K_a * |β₁ - β₂|) * edgeParityWeight β₂ s := by
  intro K_a
  have hsh_min : 0 < Real.sinh β_min := sinh_pos_of_pos_local hβ0
  have hch_min : 0 < Real.cosh β_min - 1 := sub_pos.mpr (cosh_gt_one_of_pos_local hβ0)
  have hKa_nn : 0 ≤ K_a := le_trans (div_nonneg (Real.cosh_pos _).le hsh_min.le) (le_max_left _ _)
  have hsub_Icc : ∀ t ∈ Set.Icc (min β₁ β₂) (max β₁ β₂), β_min ≤ t ∧ t ≤ β_max := fun t ht =>
    ⟨le_trans (le_min hβ₁.1 hβ₂.1) ht.1, le_trans ht.2 (max_le hβ₁.2 hβ₂.2)⟩
  fin_cases s
  · dsimp only [edgeParityWeight]
    rw [mul_one]
    exact Real.one_le_exp (mul_nonneg hKa_nn (abs_nonneg _))
  · dsimp only [edgeParityWeight]
    have hlog := mvt_interval_bound (f := fun t => Real.log (Real.sinh t))
      (f' := fun t => Real.cosh t / Real.sinh t) hKa_nn
      (fun t ht => by
        have ht_pos : 0 < t := lt_of_lt_of_le hβ0 (hsub_Icc t ht).1
        exact (hasDerivAt_sinh_local t).log (sinh_pos_of_pos_local ht_pos).ne')
      (fun t ht => by
        rcases hsub_Icc t ht with ⟨ht1, ht2⟩
        have hsh_t : 0 < Real.sinh t := sinh_pos_of_pos_local (lt_of_lt_of_le hβ0 ht1)
        rw [abs_of_pos (div_pos (Real.cosh_pos t) hsh_t)]
        have h1 : Real.cosh t / Real.sinh t ≤ Real.cosh β_max / Real.sinh β_min :=
          div_le_div₀ (Real.cosh_pos β_max).le
            (cosh_mono_nonneg_local (lt_of_lt_of_le hβ0 ht1).le ht2)
            hsh_min (sinh_mono_nonneg_local ht1)
        exact h1.trans (le_max_left _ _))
    have hle : Real.log (Real.sinh β₁) ≤ K_a * |β₁ - β₂| + Real.log (Real.sinh β₂) := by
      linarith [(le_abs_self (Real.log (Real.sinh β₁) - Real.log (Real.sinh β₂))).trans hlog]
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_add, Real.exp_log (sinh_pos_of_pos_local (lt_of_lt_of_le hβ0 hβ₁.1)),
      Real.exp_log (sinh_pos_of_pos_local (lt_of_lt_of_le hβ0 hβ₂.1))] at hexp
  · dsimp only [edgeParityWeight]
    have hlog := mvt_interval_bound (f := fun t => Real.log (Real.cosh t - 1))
      (f' := fun t => Real.sinh t / (Real.cosh t - 1)) hKa_nn
      (fun t ht => by
        have ht_pos : 0 < t := lt_of_lt_of_le hβ0 (hsub_Icc t ht).1
        have hch_t : 0 < Real.cosh t - 1 := sub_pos.mpr (cosh_gt_one_of_pos_local ht_pos)
        exact ((hasDerivAt_cosh_local t).sub_const 1).log hch_t.ne')
      (fun t ht => by
        rcases hsub_Icc t ht with ⟨ht1, ht2⟩
        have ht_pos : 0 < t := lt_of_lt_of_le hβ0 ht1
        have hch_t : 0 < Real.cosh t - 1 := sub_pos.mpr (cosh_gt_one_of_pos_local ht_pos)
        have hsh_t : 0 < Real.sinh t := sinh_pos_of_pos_local ht_pos
        rw [abs_of_pos (div_pos hsh_t hch_t)]
        have h1 : Real.sinh t / (Real.cosh t - 1) ≤ Real.sinh β_max / (Real.cosh β_min - 1) :=
          div_le_div₀ (sinh_pos_of_pos_local (lt_of_lt_of_le ht_pos ht2)).le
            (sinh_mono_nonneg_local ht2) hch_min
            (sub_le_sub_right (cosh_mono_nonneg_local hβ0.le ht1) 1)
        exact h1.trans (le_max_right _ _))
    have hle : Real.log (Real.cosh β₁ - 1) ≤ K_a * |β₁ - β₂| + Real.log (Real.cosh β₂ - 1) := by
      linarith [(le_abs_self (Real.log (Real.cosh β₁ - 1) - Real.log (Real.cosh β₂ - 1))).trans hlog]
    have hexp := Real.exp_le_exp.mpr hle
    rwa [Real.exp_add,
      Real.exp_log (sub_pos.mpr (cosh_gt_one_of_pos_local (lt_of_lt_of_le hβ0 hβ₁.1))),
      Real.exp_log (sub_pos.mpr (cosh_gt_one_of_pos_local (lt_of_lt_of_le hβ0 hβ₂.1)))] at hexp

private def stepVecLocal {d : ℕ} (z : ZLat d) (i : Fin d) (s : ℤ) : ZLat d :=
  fun j => if j = i then z j + s else z j

private lemma card_inc_edges_at_vertex_le_local {d : ℕ} (V : Finset (ZLat d)) (z : ZLat d) :
    ((spatialEdges V).filter (fun e => z ∈ e)).card ≤ 2 * d := by
  let neighSet : Finset (ZLat d) :=
    (Finset.univ : Finset (Fin d)).biUnion fun i =>
      {stepVecLocal z i 1, stepVecLocal z i (-1)}
  have hneigh_card : neighSet.card ≤ 2 * d := by
    calc neighSet.card
        ≤ ∑ i : Fin d, ({stepVecLocal z i 1, stepVecLocal z i (-1)} : Finset (ZLat d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun _ _ =>
          (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
      _ = 2 * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hsub : (spatialEdges V).filter (fun e => z ∈ e) ⊆ neighSet.image (fun w => s(z, w)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heV, hze⟩
    unfold spatialEdges at heV
    rcases Finset.mem_image.mp heV with ⟨⟨x, y⟩, hxy, rfl⟩
    have hnn : isNearestNeighbor x y := (Finset.mem_filter.mp hxy).2
    rw [Sym2.mem_iff] at hze
    obtain ⟨w, heq, hnn'⟩ : ∃ w : ZLat d, s(x, y) = s(z, w) ∧ isNearestNeighbor z w := by
      rcases hze with rfl | rfl
      · exact ⟨y, rfl, hnn⟩
      · exact ⟨x, Sym2.eq_swap, isNearestNeighbor_symm hnn⟩
    rw [heq]
    refine Finset.mem_image.mpr ⟨w, ?_, rfl⟩
    unfold isNearestNeighbor l1NormZ at hnn'
    simp only [Pi.sub_apply] at hnn'
    have hex : ∃ i : Fin d, (z i - w i).natAbs = 1 := by
      by_contra hnone
      push Not at hnone
      have hzero : ∃ i : Fin d, 0 < (z i - w i).natAbs := by
        by_contra hall
        push Not at hall
        have : ∑ i : Fin d, (z i - w i).natAbs = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      rcases hzero with ⟨i, hi⟩
      have hge2 : 2 ≤ (z i - w i).natAbs := by have := hnone i; omega
      have hle_sum := Finset.single_le_sum (f := fun j : Fin d => (z j - w j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rcases hex with ⟨i, hi⟩
    have hothers : ∀ j : Fin d, j ≠ i → w j = z j := by
      intro j hji
      have hsum2 : (z i - w i).natAbs + (z j - w j).natAbs ≤ ∑ k : Fin d, (z k - w k).natAbs := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun k : Fin d => (z k - w k).natAbs)
          (Finset.subset_univ ({i, j} : Finset (Fin d))) (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair hji.symm] at hle
      have hj0 : (z j - w j).natAbs = 0 := by omega
      have : z j - w j = 0 := Int.natAbs_eq_zero.mp hj0
      omega
    have hcases : w i = z i + 1 ∨ w i = z i - 1 := by
      rcases Int.natAbs_eq (z i - w i) with h | h <;> [right; left] <;> omega
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases hcases with hplus | hminus
    · rw [Finset.mem_insert]; left
      funext j
      by_cases hj : j = i
      · subst hj; simp [stepVecLocal, hplus]
      · simp [stepVecLocal, hj, hothers j hj]
    · rw [Finset.mem_insert, Finset.mem_singleton]; right
      funext j
      by_cases hj : j = i
      · subst hj; simp [stepVecLocal, hminus]; ring
      · simp [stepVecLocal, hj, hothers j hj]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hneigh_card)

private lemma card_incSpatialEdges_le {d : ℕ} (V S : Finset (ZLat d)) :
    (incSpatialEdges V S).card ≤ 2 * d * S.card := by
  have hsub : incSpatialEdges V S ⊆
      S.biUnion (fun z => (spatialEdges V).filter (fun e => z ∈ e)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heV, z, hzS, hze⟩
    exact Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨heV, hze⟩⟩
  calc (incSpatialEdges V S).card
      ≤ (S.biUnion (fun z => (spatialEdges V).filter (fun e => z ∈ e))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ z ∈ S, ((spatialEdges V).filter (fun e => z ∈ e)).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ S, 2 * d := Finset.sum_le_sum fun z _ => card_inc_edges_at_vertex_le_local V z
    _ = 2 * d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma cluster_edges_card_le {d : ℕ} (C : SpatialCluster d) :
    C.edges.card ≤ 2 * d * C.verts.card := by
  have hsub : C.edges ⊆ incSpatialEdges C.verts C.verts := by
    intro e he
    rcases C.edges_valid e he with ⟨x, y, rfl, hx, hy, hnn⟩
    have hne : x ≠ y := fun h => isNearestNeighbor_irrefl x (h ▸ hnn)
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x, y),
      Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩, hnn⟩, rfl⟩,
      x, hx, Sym2.mem_mk_left x y⟩
  exact (Finset.card_le_card hsub).trans (card_incSpatialEdges_le C.verts C.verts)

private lemma a_cluster_le_exp_mul {d : ℕ} {β_min β_max : ℝ} (hβ0 : 0 < β_min)
    {β₁ β₂ : ℝ} (hβ₁ : β_min ≤ β₁ ∧ β₁ ≤ β_max) (hβ₂ : β_min ≤ β₂ ∧ β₂ ≤ β_max)
    (C : SpatialCluster d) (x : ZLat d) :
    let K_a : ℝ := max (Real.cosh β_max / Real.sinh β_min)
      (Real.sinh β_max / (Real.cosh β_min - 1))
    a_cluster d β₁ C x ≤
      Real.exp (4 * (d : ℝ) * K_a * |β₁ - β₂| * (C.verts.card : ℝ)) * a_cluster d β₂ C x := by
  classical
  intro K_a
  have hsh_min : 0 < Real.sinh β_min := sinh_pos_of_pos_local hβ0
  have hKa_nn : 0 ≤ K_a := le_trans (div_nonneg (Real.cosh_pos _).le hsh_min.le) (le_max_left _ _)
  have hepw_nn : ∀ (β : ℝ), 0 ≤ β → ∀ s : Fin 3, 0 ≤ edgeParityWeight β s := by
    intro β hβ s; fin_cases s
    · simp [edgeParityWeight]
    · simp only [edgeParityWeight]
      by_cases h0 : β = 0
      · subst h0; simp [Real.sinh_eq]
      · exact (sinh_pos_of_pos_local (lt_of_le_of_ne hβ (Ne.symm h0))).le
    · simp only [edgeParityWeight]; linarith [one_le_cosh_local β]
  have hβ₁_nn : 0 ≤ β₁ := (lt_of_lt_of_le hβ0 hβ₁.1).le
  have hβ₂_nn : 0 ≤ β₂ := (lt_of_lt_of_le hβ0 hβ₂.1).le
  unfold a_cluster
  by_cases h0x : (0 : ZLat d) ∈ C.verts ∧ x ∈ C.verts
  · rw [ite_eq_left_iff.mpr fun h => (h h0x).elim, ite_eq_left_iff.mpr fun h => (h h0x).elim,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hcond : paritySources C n = ∅ ∧
        paritySources C m = (if x = 0 then ∅ else {0, x}) ∧
        (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0)
    · rw [ite_eq_left_iff.mpr fun h => (h hcond).elim,
          ite_eq_left_iff.mpr fun h => (h hcond).elim]
      have hprod_le : ∏ e : C.edges, edgeParityWeight β₁ (n e) * edgeParityWeight β₁ (m e) ≤
          ∏ e : C.edges,
            (Real.exp (2 * K_a * |β₁ - β₂|) *
              (edgeParityWeight β₂ (n e) * edgeParityWeight β₂ (m e))) := by
        refine Finset.prod_le_prod₀
          (fun e _ => mul_nonneg (hepw_nn β₁ hβ₁_nn (n e)) (hepw_nn β₁ hβ₁_nn (m e)))
          fun e _ => ?_
        have h1 := edgeParityWeight_le_exp_mul hβ0 hβ₁ hβ₂ (n e)
        have h2 := edgeParityWeight_le_exp_mul hβ0 hβ₁ hβ₂ (m e)
        have hm := mul_le_mul h1 h2 (hepw_nn β₁ hβ₁_nn (m e))
          (mul_nonneg (Real.exp_pos _).le (hepw_nn β₂ hβ₂_nn (n e)))
        refine hm.trans_eq ?_
        have hexp2 : Real.exp (K_a * |β₁ - β₂|) * Real.exp (K_a * |β₁ - β₂|) =
            Real.exp (2 * K_a * |β₁ - β₂|) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (Real.exp (K_a * |β₁ - β₂|) * edgeParityWeight β₂ (n e)) *
              (Real.exp (K_a * |β₁ - β₂|) * edgeParityWeight β₂ (m e))
            = (Real.exp (K_a * |β₁ - β₂|) * Real.exp (K_a * |β₁ - β₂|)) *
                (edgeParityWeight β₂ (n e) * edgeParityWeight β₂ (m e)) := by ring
          _ = Real.exp (2 * K_a * |β₁ - β₂|) *
                (edgeParityWeight β₂ (n e) * edgeParityWeight β₂ (m e)) := by rw [hexp2]
      refine hprod_le.trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        ← Real.exp_natCast_mul]
      apply mul_le_mul_of_nonneg_right _
        (Finset.prod_nonneg fun e _ =>
          mul_nonneg (hepw_nn β₂ hβ₂_nn (n e)) (hepw_nn β₂ hβ₂_nn (m e)))
      apply Real.exp_le_exp.mpr
      have hcard_e : (C.edges.card : ℝ) ≤ 2 * (d : ℝ) * (C.verts.card : ℝ) := by
        exact_mod_cast cluster_edges_card_le C
      have hnn_fac : 0 ≤ 2 * K_a * |β₁ - β₂| := by positivity
      calc (C.edges.card : ℝ) * (2 * K_a * |β₁ - β₂|)
          ≤ (2 * (d : ℝ) * (C.verts.card : ℝ)) * (2 * K_a * |β₁ - β₂|) :=
            mul_le_mul_of_nonneg_right hcard_e hnn_fac
        _ = 4 * (d : ℝ) * K_a * |β₁ - β₂| * (C.verts.card : ℝ) := by ring
    · rw [ite_eq_right_iff.mpr fun h => (hcond h).elim,
          ite_eq_right_iff.mpr fun h => (hcond h).elim, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h => (h0x h).elim,
        ite_eq_right_iff.mpr fun h => (h0x h).elim, mul_zero]

/-! #### 1D `β`-derivative and `h`-derivative bounds on `log (q_graph V (β, h) S)` -/

private lemma abs_isingExpect_spinProd_le_one {V' : Type*} [Fintype V']
    (J : Matrix V' V' ℝ) (h : V' → ℝ) (A : Finset V') :
    |isingExpect 1 J h (isingSpinProd A)| ≤ 1 := by
  let _ : Fintype (V' → Bool) := Fintype.ofFinite _
  rw [isingExpect_eq_tsum, abs_div, abs_of_pos (isingPartition_pos 1 J h),
    div_le_one (isingPartition_pos 1 J h), isingPartition_eq_tsum, tsum_fintype, tsum_fintype]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_pos (isingBoltzmannWeight_pos 1 J h ω)]
  have hsp : |isingSpinProd A ω| = 1 := by
    rw [isingSpinProd_def, Finset.abs_prod]
    exact Finset.prod_eq_one fun i _ => abs_isingSpin (ω i)
  rw [hsp, mul_one]

private lemma neg_isingHamiltonian_nnAdj_eq {d : ℕ} (W : Finset (ZLat d))
    (β h : ℝ) (ω : W → Bool) :
    -1 * isingHamiltonian (β • nnAdj W) (fun _ => h) ω =
      β * (∑ e ∈ spatialEdges W,
            isingSpinProd (Finset.univ.filter (fun x : W => x.1 ∈ e)) ω) +
      h * (∑ x : W, isingSpin (ω x)) := by
  rw [isingHamiltonian_def]
  let pairs : Finset (W × W) :=
    Finset.univ.filter (fun p : W × W => isNearestNeighbor p.1.1 p.2.1)
  have h1 : ∑ x : W, ∑ y : W, (β • nnAdj W) x y * isingSpin (ω x) * isingSpin (ω y) =
      ∑ p ∈ pairs, β * (isingSpin (ω p.1) * isingSpin (ω p.2)) := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]
    split_ifs <;> ring
  have hmap : ∀ p ∈ pairs, s(p.1.1, p.2.1) ∈ spatialEdges W := by
    intro p hp
    have hnn : isNearestNeighbor p.1.1 p.2.1 := (Finset.mem_filter.mp hp).2
    have hne : p.1.1 ≠ p.2.1 := fun h => isNearestNeighbor_irrefl p.1.1 (h ▸ hnn)
    exact Finset.mem_image.mpr ⟨(p.1.1, p.2.1),
      Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨p.1.2, p.2.2, hne⟩, hnn⟩, rfl⟩
  have hpair_sum : (1 / 2 : ℝ) * ∑ p ∈ pairs, β * (isingSpin (ω p.1) * isingSpin (ω p.2)) =
      β * ∑ e ∈ spatialEdges W,
        isingSpinProd (Finset.univ.filter (fun x : W => x.1 ∈ e)) ω := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_filter.mp hab with ⟨hoff, hnn⟩
    rcases Finset.mem_offDiag.mp hoff with ⟨haW, hbW, hab_ne⟩
    let pa : W := ⟨a, haW⟩
    let pb : W := ⟨b, hbW⟩
    have hpab : pa ≠ pb := fun h => hab_ne (congrArg Subtype.val h)
    have hfib : pairs.filter (fun p : W × W => s(p.1.1, p.2.1) = s(a, b)) =
        {(pa, pb), (pb, pa)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, pairs, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff, Subtype.ext_iff]
      exact ⟨And.right, fun h => h.elim
        (fun ⟨hx, hy⟩ => ⟨hx ▸ hy ▸ hnn, Or.inl ⟨hx, hy⟩⟩)
        (fun ⟨hx, hy⟩ => ⟨hx ▸ hy ▸ isNearestNeighbor_symm hnn, Or.inr ⟨hx, hy⟩⟩)⟩
    have hfilt : Finset.univ.filter (fun x : W => x.1 ∈ (s(a, b) : Sym2 (ZLat d))) =
        {pa, pb} := by
      ext ⟨x, hx⟩; simp [pa, pb, Sym2.mem_iff]
    rw [hfib, Finset.sum_pair (fun h => hpab (Prod.mk.inj h).1), hfilt,
      isingSpinProd_def, Finset.prod_pair hpab]
    ring
  have hfield : ∑ x : W, h * isingSpin (ω x) = h * ∑ x : W, isingSpin (ω x) :=
    (Finset.mul_sum _ _ _).symm
  rw [h1, ← hfield]
  linarith [hpair_sum]

private lemma hasDerivAt_log_Z_tilde_beta {d : ℕ} (W : Finset (ZLat d)) (β h : ℝ) :
    HasDerivAt (fun β' : ℝ => Real.log (Z_tilde W (β' • nnAdj W) h))
      (∑ e ∈ spatialEdges W, isingExpect 1 (β • nnAdj W) (fun _ => h)
        (isingSpinProd (Finset.univ.filter (fun x : W => x.1 ∈ e)))) β := by
  let _ : Fintype (W → Bool) := Fintype.ofFinite _
  let S_sp : (W → Bool) → ℝ := fun ω =>
    ∑ e ∈ spatialEdges W, isingSpinProd (Finset.univ.filter (fun x : W => x.1 ∈ e)) ω
  let S_gh : (W → Bool) → ℝ := fun ω => h * ∑ x : W, isingSpin (ω x)
  have hbw : ∀ (β' : ℝ) (ω : W → Bool),
      isingBoltzmannWeight 1 (β' • nnAdj W) (fun _ => h) ω =
        Real.exp (β' * S_sp ω + S_gh ω) := fun β' ω => by
    rw [isingBoltzmannWeight_def, neg_isingHamiltonian_nnAdj_eq]
  have hd_part : HasDerivAt (fun β' : ℝ => isingPartition 1 (β' • nnAdj W) (fun _ => h))
      (∑ ω : W → Bool, isingBoltzmannWeight 1 (β • nnAdj W) (fun _ => h) ω * S_sp ω) β := by
    have hfun : (fun β' : ℝ => isingPartition 1 (β' • nnAdj W) (fun _ => h)) =
        fun β' : ℝ => ∑ ω : W → Bool, Real.exp (β' * S_sp ω + S_gh ω) := by
      funext β'
      rw [isingPartition_eq_tsum, tsum_fintype]
      exact Finset.sum_congr rfl fun ω _ => hbw β' ω
    rw [hfun]
    refine (HasDerivAt.fun_sum fun ω _ =>
      (((hasDerivAt_id β).mul_const (S_sp ω)).add_const (S_gh ω)).exp).congr_deriv ?_
    refine Finset.sum_congr rfl fun ω _ => by rw [hbw β ω]; simp
  have hd_Z : HasDerivAt (fun β' : ℝ => Z_tilde W (β' • nnAdj W) h)
      ((2 : ℝ)⁻¹ ^ W.card *
        ∑ ω : W → Bool, isingBoltzmannWeight 1 (β • nnAdj W) (fun _ => h) ω * S_sp ω) β :=
    hd_part.const_mul _
  refine (hd_Z.log (Z_tilde_pos W (β • nnAdj W) h).ne').congr_deriv ?_
  unfold Z_tilde
  have h2ne : (2 : ℝ)⁻¹ ^ W.card ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_mul_left _ _ h2ne]
  have hsum_exp : ∑ e ∈ spatialEdges W, isingExpect 1 (β • nnAdj W) (fun _ => h)
      (isingSpinProd (Finset.univ.filter (fun x : W => x.1 ∈ e))) =
      (∑ ω : W → Bool, isingBoltzmannWeight 1 (β • nnAdj W) (fun _ => h) ω * S_sp ω) /
        isingPartition 1 (β • nnAdj W) (fun _ => h) := by
    simp_rw [isingExpect_eq_tsum, tsum_fintype]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
  exact hsum_exp.symm

private lemma hasDerivAt_log_Z_tilde_h {d : ℕ} (W : Finset (ZLat d)) (β h : ℝ) :
    HasDerivAt (fun h' : ℝ => Real.log (Z_tilde W (β • nnAdj W) h'))
      (∑ v : W, isingExpect 1 (β • nnAdj W) (fun _ => h) (isingSpinProd {v})) h := by
  let _ : Fintype (W → Bool) := Fintype.ofFinite _
  let S_sp : (W → Bool) → ℝ := fun ω =>
    β * ∑ e ∈ spatialEdges W, isingSpinProd (Finset.univ.filter (fun x : W => x.1 ∈ e)) ω
  let S_gh : (W → Bool) → ℝ := fun ω => ∑ x : W, isingSpin (ω x)
  have hbw : ∀ (h' : ℝ) (ω : W → Bool),
      isingBoltzmannWeight 1 (β • nnAdj W) (fun _ => h') ω =
        Real.exp (h' * S_gh ω + S_sp ω) := fun h' ω => by
    rw [isingBoltzmannWeight_def, neg_isingHamiltonian_nnAdj_eq]
    congr 1; dsimp [S_sp, S_gh]; ring
  have hd_part : HasDerivAt (fun h' : ℝ => isingPartition 1 (β • nnAdj W) (fun _ => h'))
      (∑ ω : W → Bool, isingBoltzmannWeight 1 (β • nnAdj W) (fun _ => h) ω * S_gh ω) h := by
    have hfun : (fun h' : ℝ => isingPartition 1 (β • nnAdj W) (fun _ => h')) =
        fun h' : ℝ => ∑ ω : W → Bool, Real.exp (h' * S_gh ω + S_sp ω) := by
      funext h'
      rw [isingPartition_eq_tsum, tsum_fintype]
      exact Finset.sum_congr rfl fun ω _ => hbw h' ω
    rw [hfun]
    refine (HasDerivAt.fun_sum fun ω _ =>
      (((hasDerivAt_id h).mul_const (S_gh ω)).add_const (S_sp ω)).exp).congr_deriv ?_
    refine Finset.sum_congr rfl fun ω _ => by rw [hbw h ω]; simp
  have hd_Z : HasDerivAt (fun h' : ℝ => Z_tilde W (β • nnAdj W) h')
      ((2 : ℝ)⁻¹ ^ W.card *
        ∑ ω : W → Bool, isingBoltzmannWeight 1 (β • nnAdj W) (fun _ => h) ω * S_gh ω) h :=
    hd_part.const_mul _
  refine (hd_Z.log (Z_tilde_pos W (β • nnAdj W) h).ne').congr_deriv ?_
  unfold Z_tilde
  have h2ne : (2 : ℝ)⁻¹ ^ W.card ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_mul_left _ _ h2ne]
  have hsum_exp : ∑ v : W, isingExpect 1 (β • nnAdj W) (fun _ => h) (isingSpinProd {v}) =
      (∑ ω : W → Bool, isingBoltzmannWeight 1 (β • nnAdj W) (fun _ => h) ω * S_gh ω) /
        isingPartition 1 (β • nnAdj W) (fun _ => h) := by
    simp_rw [isingExpect_eq_tsum, tsum_fintype, isingSpinProd_singleton]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
  exact hsum_exp.symm

private lemma edge_toFinset_card_two_local {d : ℕ} {V : Finset (ZLat d)} {e : Sym2 (ZLat d)}
    (he : e ∈ spatialEdges V) : e.toFinset.card = 2 := by
  rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
  have hne : a ≠ b := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hab).1).2.2
  have hto : (s(a, b) : Sym2 (ZLat d)).toFinset = {a, b} := by
    ext w; simp [Sym2.mem_toFinset]
  rw [hto, Finset.card_pair hne]

private lemma filter_edge_card_two_local {d : ℕ} {W : Finset (ZLat d)} {f : Sym2 (ZLat d)}
    (hf : f ∈ spatialEdges W) :
    (Finset.univ.filter (fun x : W => x.1 ∈ f)).card = 2 := by
  rcases Finset.mem_image.mp hf with ⟨⟨a, b⟩, hab, rfl⟩
  rcases Finset.mem_offDiag.mp (Finset.mem_filter.mp hab).1 with ⟨haW, hbW, hab_ne⟩
  have hset : Finset.univ.filter (fun x : W => x.1 ∈ (s(a, b) : Sym2 (ZLat d))) =
      {⟨a, haW⟩, ⟨b, hbW⟩} := by
    ext ⟨x, _⟩; simp [Sym2.mem_iff]
  rw [hset, Finset.card_pair (fun h => hab_ne (congrArg Subtype.val h))]

private lemma log_q_graph_diff_le {d : ℕ} (ext : ExternalIsingInputs d)
    {β_min β_max h_min h_max : ℝ}
    (hβ0 : 0 < β_min) (hβ : β_min ≤ β_max) (hh0 : 0 < h_min) (hh : h_min ≤ h_max)
    {V S : Finset (ZLat d)} (hSV : S ⊆ V)
    {u u₀ : ℝ × ℝ}
    (huβ : β_min ≤ u.1 ∧ u.1 ≤ β_max) (huh : h_min ≤ u.2 ∧ u.2 ≤ h_max)
    (hu₀β : β_min ≤ u₀.1 ∧ u₀.1 ≤ β_max) (hu₀h : h_min ≤ u₀.2 ∧ u₀.2 ≤ h_max) :
    let a : ℝ := Real.log (Real.cosh h_min)
    let M_exp : ℝ := ((1 + Real.exp (-a)) / (1 - Real.exp (-a))) ^ d
    let L_β : ℝ := 4 * (d : ℝ) + 16 * (d : ℝ) ^ 2 * β_max * M_exp
    let L_h : ℝ := 2 + 8 * (d : ℝ) * β_max * M_exp
    |Real.log (q_graph V u S) - Real.log (q_graph V u₀ S)| ≤
      (L_β + L_h) * paramDist u u₀ * (S.card : ℝ) := by
  intro a M_exp L_β L_h
  have ha_pos : 0 < a := Real.log_pos (cosh_gt_one_of_pos_local hh0)
  have hr_lt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hM_nn : 0 ≤ M_exp := pow_nonneg (div_nonneg (by positivity) (by linarith)) d
  have hβmax_pos : 0 < β_max := lt_of_lt_of_le hβ0 hβ
  have hLβ_nn : 0 ≤ L_β := by dsimp [L_β]; positivity
  have hLh_nn : 0 ≤ L_h := by dsimp [L_h]; positivity
  -- Partition spatialEdges V = incSpatialEdges V S ⊔ spatialEdges (V \ S)
  have hsp_disj : Disjoint (incSpatialEdges V S) (spatialEdges (V \ S)) := by
    refine Finset.disjoint_left.mpr fun e he_inc he_out => ?_
    rcases (Finset.mem_filter.mp he_inc).2 with ⟨z, hzS, hze⟩
    rcases Finset.mem_image.mp he_out with ⟨⟨a, b⟩, hab, he_eq⟩
    rcases Finset.mem_offDiag.mp (Finset.mem_filter.mp hab).1 with ⟨ha, hb, _⟩
    rw [← he_eq, Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact (Finset.mem_sdiff.mp ha).2 hzS
    · exact (Finset.mem_sdiff.mp hb).2 hzS
  have hsp_union : incSpatialEdges V S ∪ spatialEdges (V \ S) = spatialEdges V := by
    ext e
    simp only [Finset.mem_union, incSpatialEdges, Finset.mem_filter]
    constructor
    · rintro (⟨heV, _⟩ | he_out)
      · exact heV
      · rcases Finset.mem_image.mp he_out with ⟨⟨a, b⟩, hab, rfl⟩
        rcases Finset.mem_filter.mp hab with ⟨hoff, hnn⟩
        rcases Finset.mem_offDiag.mp hoff with ⟨ha, hb, hne⟩
        exact Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
            ⟨(Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp hb).1, hne⟩, hnn⟩, rfl⟩
    · intro heV
      by_cases hex : ∃ v ∈ S, v ∈ e
      · exact Or.inl ⟨heV, hex⟩
      · right
        push Not at hex
        rcases Finset.mem_image.mp heV with ⟨⟨a, b⟩, hab, rfl⟩
        rcases Finset.mem_filter.mp hab with ⟨hoff, hnn⟩
        rcases Finset.mem_offDiag.mp hoff with ⟨haV, hbV, hne⟩
        have haS : a ∉ S := fun ha => hex a ha (Sym2.mem_mk_left a b)
        have hbS : b ∉ S := fun hb => hex b hb (Sym2.mem_mk_right a b)
        exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr
            ⟨Finset.mem_sdiff.mpr ⟨haV, haS⟩, Finset.mem_sdiff.mpr ⟨hbV, hbS⟩, hne⟩, hnn⟩, rfl⟩
  have hlog_q_eq : ∀ w : ℝ × ℝ,
      Real.log (q_graph V w S) =
        2 * (Real.log (Z_tilde (V \ S) (w.1 • nnAdj (V \ S)) w.2) -
             Real.log (Z_tilde V (w.1 • nnAdj V) w.2)) := by
    intro w
    unfold q_graph
    rw [Real.log_pow, Real.log_div (Z_tilde_pos _ _ _).ne' (Z_tilde_pos _ _ _).ne']
    norm_num
  -- Bound the β-step from (u₀.1, u₀.2) to (u.1, u₀.2)
  have hβ_step : |Real.log (q_graph V (u.1, u₀.2) S) - Real.log (q_graph V u₀ S)| ≤
      L_β * (S.card : ℝ) * |u.1 - u₀.1| := by
    have hsub_β : ∀ β' ∈ Set.Icc (min u.1 u₀.1) (max u.1 u₀.1), β_min ≤ β' ∧ β' ≤ β_max :=
      fun β' h' => ⟨le_trans (le_min huβ.1 hu₀β.1) h'.1, le_trans h'.2 (max_le huβ.2 hu₀β.2)⟩
    refine mvt_interval_bound (f := fun β' => Real.log (q_graph V (β', u₀.2) S))
      (f' := fun β' => 2 * (
        (∑ f ∈ spatialEdges (V \ S), isingExpect 1 (β' • nnAdj (V \ S)) (fun _ => u₀.2)
          (isingSpinProd (Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f)))) -
        (∑ e ∈ spatialEdges V, isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
          (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e))))))
      (mul_nonneg hLβ_nn (Nat.cast_nonneg _))
      (fun β' _ => by
        have hfun : (fun t => Real.log (q_graph V (t, u₀.2) S)) =
            fun t => 2 * (Real.log (Z_tilde (V \ S) (t • nnAdj (V \ S)) u₀.2) -
                          Real.log (Z_tilde V (t • nnAdj V) u₀.2)) :=
          funext fun t => hlog_q_eq (t, u₀.2)
        rw [hfun]
        exact ((hasDerivAt_log_Z_tilde_beta (V \ S) β' u₀.2).sub
          (hasDerivAt_log_Z_tilde_beta V β' u₀.2)).const_mul 2)
      (fun β' hβ' => ?_)
    have hβ'_in : β_min ≤ β' ∧ β' ≤ β_max := hsub_β β' hβ'
    have hpart2b := (lemma_3_1_spin_interpolation ext hβ0 hβ hh0 hh V
      (u := (β', u₀.2)) hβ'_in hu₀h).2.2.1 S
    rw [← hsp_union, Finset.sum_union hsp_disj]
    have hsplit : (∑ f ∈ spatialEdges (V \ S),
        isingExpect 1 (β' • nnAdj (V \ S)) (fun _ => u₀.2)
          (isingSpinProd (Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f)))) -
      ((∑ e ∈ incSpatialEdges V S,
          isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
            (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)))) +
       (∑ f ∈ spatialEdges (V \ S),
          isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
            (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ f))))) =
      -(∑ e ∈ incSpatialEdges V S,
          isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
            (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)))) +
      ∑ f ∈ spatialEdges (V \ S),
        (isingExpect 1 (β' • nnAdj (V \ S)) (fun _ => u₀.2)
          (isingSpinProd (Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f))) -
         isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
          (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ f)))) := by
      have hsub_eq := Finset.sum_sub_distrib (s := spatialEdges (V \ S))
        (f := fun f => isingExpect 1 (β' • nnAdj (V \ S)) (fun _ => u₀.2)
          (isingSpinProd (Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f))))
        (g := fun f => isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
          (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ f))))
      linarith
    rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb_first : |-(∑ e ∈ incSpatialEdges V S,
        isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
          (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e))))| ≤
        2 * (d : ℝ) * (S.card : ℝ) := by
      rw [abs_neg]
      calc |∑ e ∈ incSpatialEdges V S, _|
          ≤ ∑ e ∈ incSpatialEdges V S, |isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
              (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e ∈ incSpatialEdges V S, (1 : ℝ) :=
            Finset.sum_le_sum fun e _ => abs_isingExpect_spinProd_le_one _ _ _
        _ = ((incSpatialEdges V S).card : ℝ) := by simp
        _ ≤ 2 * (d : ℝ) * (S.card : ℝ) := by exact_mod_cast card_incSpatialEdges_le V S
    have hb_second : |∑ f ∈ spatialEdges (V \ S),
        (isingExpect 1 (β' • nnAdj (V \ S)) (fun _ => u₀.2)
          (isingSpinProd (Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f))) -
         isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
          (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ f))))| ≤
        8 * (d : ℝ) ^ 2 * β_max * M_exp * (S.card : ℝ) := by
      calc |∑ f ∈ spatialEdges (V \ S), _|
          ≤ ∑ f ∈ spatialEdges (V \ S),
              |isingExpect 1 (β' • nnAdj (V \ S)) (fun _ => u₀.2)
                (isingSpinProd (Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f))) -
               isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
                (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ f)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ f ∈ spatialEdges (V \ S),
              (β_max * ∑ e ∈ incSpatialEdges V S, ∑ i ∈ e.toFinset,
                ∑ j ∈ Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f),
                  Real.exp (-a * (l1NormZ (i - j.1) : ℝ))) := by
            refine Finset.sum_le_sum fun f hf => ?_
            let Bf := Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f)
            have hBf_in_V : Bf.attach.image
                (fun x => (⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩ : V)) =
                Finset.univ.filter (fun x : V => x.1 ∈ f) := by
              ext ⟨z, hzV⟩
              simp only [Bf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
                Finset.mem_filter, Finset.mem_univ, Subtype.mk.injEq]
              constructor
              · rintro ⟨w, _, hwf, rfl⟩; exact hwf
              · intro hzf
                rcases Finset.mem_image.mp hf with ⟨⟨a, b⟩, hab, heq⟩
                rcases Finset.mem_offDiag.mp (Finset.mem_filter.mp hab).1 with ⟨ha, hb, _⟩
                have hzVS : z ∈ V \ S := by
                  rw [← heq, Sym2.mem_iff] at hzf
                  rcases hzf with rfl | rfl <;> assumption
                exact ⟨z, hzVS, hzf, rfl⟩
            rw [← hBf_in_V]
            exact hpart2b Bf (Or.inr (filter_edge_card_two_local hf))
        _ = β_max * ∑ e ∈ incSpatialEdges V S, ∑ i ∈ e.toFinset,
              ∑ f ∈ spatialEdges (V \ S),
                ∑ j ∈ Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f),
                  Real.exp (-a * (l1NormZ (i - j.1) : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
        _ ≤ β_max * ∑ e ∈ incSpatialEdges V S, ∑ _i ∈ e.toFinset,
              (2 * (d : ℝ) * M_exp) := by
            apply mul_le_mul_of_nonneg_left _ hβmax_pos.le
            refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun i _ => ?_
            have hswap : ∑ f ∈ spatialEdges (V \ S),
                ∑ j ∈ Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f),
                  Real.exp (-a * (l1NormZ (i - j.1) : ℝ)) =
                ∑ j : (V \ S : Finset (ZLat d)),
                  (((spatialEdges (V \ S)).filter (fun f => j.1 ∈ f)).card : ℝ) *
                    Real.exp (-a * (l1NormZ (i - j.1) : ℝ)) := by
              simp_rw [Finset.sum_filter]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            rw [hswap]
            calc ∑ j : (V \ S : Finset (ZLat d)),
                  (((spatialEdges (V \ S)).filter (fun f => j.1 ∈ f)).card : ℝ) *
                    Real.exp (-a * (l1NormZ (i - j.1) : ℝ))
                ≤ ∑ j : (V \ S : Finset (ZLat d)),
                    (2 * (d : ℝ)) * Real.exp (-a * (l1NormZ (i - j.1) : ℝ)) := by
                  refine Finset.sum_le_sum fun j _ =>
                    mul_le_mul_of_nonneg_right
                      (by exact_mod_cast card_inc_edges_at_vertex_le_local (V \ S) j.1)
                      (Real.exp_pos _).le
              _ = (2 * (d : ℝ)) * ∑ y ∈ V \ S, Real.exp (-a * (l1NormZ (i - y) : ℝ)) := by
                  rw [← Finset.mul_sum,
                    Finset.sum_coe_sort (V \ S) (fun y => Real.exp (-a * (l1NormZ (i - y) : ℝ)))]
              _ ≤ 2 * (d : ℝ) * M_exp :=
                  mul_le_mul_of_nonneg_left (sum_exp_neg_l1NormZ_le (V \ S) i ha_pos)
                    (by positivity)
        _ ≤ 8 * (d : ℝ) ^ 2 * β_max * M_exp * (S.card : ℝ) := by
            have he2 : ∀ e ∈ incSpatialEdges V S, (e.toFinset.card : ℝ) = 2 := fun e he => by
              exact_mod_cast edge_toFinset_card_two_local (Finset.mem_filter.mp he).1
            have hsum_e : ∑ e ∈ incSpatialEdges V S, ∑ _i ∈ e.toFinset, (2 * (d : ℝ) * M_exp) =
                ((incSpatialEdges V S).card : ℝ) * (4 * (d : ℝ) * M_exp) := by
              calc ∑ e ∈ incSpatialEdges V S, ∑ _i ∈ e.toFinset, (2 * (d : ℝ) * M_exp)
                  = ∑ e ∈ incSpatialEdges V S, (2 : ℝ) * (2 * (d : ℝ) * M_exp) := by
                    refine Finset.sum_congr rfl fun e he => ?_
                    rw [Finset.sum_const, nsmul_eq_mul, he2 e he]
                _ = ((incSpatialEdges V S).card : ℝ) * (4 * (d : ℝ) * M_exp) := by
                    rw [Finset.sum_const, nsmul_eq_mul]; ring
            rw [hsum_e]
            have hinc : ((incSpatialEdges V S).card : ℝ) ≤ 2 * (d : ℝ) * (S.card : ℝ) := by
              exact_mod_cast card_incSpatialEdges_le V S
            calc β_max * (((incSpatialEdges V S).card : ℝ) * (4 * (d : ℝ) * M_exp))
                ≤ β_max * ((2 * (d : ℝ) * (S.card : ℝ)) * (4 * (d : ℝ) * M_exp)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hinc (by positivity)) hβmax_pos.le
              _ = 8 * (d : ℝ) ^ 2 * β_max * M_exp * (S.card : ℝ) := by ring
    have htri := (abs_add_le _ _).trans (add_le_add hb_first hb_second)
    calc 2 * |-(∑ e ∈ incSpatialEdges V S,
          isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
            (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)))) +
        ∑ f ∈ spatialEdges (V \ S),
          (isingExpect 1 (β' • nnAdj (V \ S)) (fun _ => u₀.2)
            (isingSpinProd (Finset.univ.filter (fun x : (V \ S : Finset (ZLat d)) => x.1 ∈ f))) -
           isingExpect 1 (β' • nnAdj V) (fun _ => u₀.2)
            (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ f))))|
        ≤ 2 * (2 * (d : ℝ) * (S.card : ℝ) +
            8 * (d : ℝ) ^ 2 * β_max * M_exp * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left htri (by norm_num)
      _ = L_β * (S.card : ℝ) := by dsimp [L_β]; ring
  -- Bound the h-step from (u.1, u₀.2) to (u.1, u.2)
  have hh_step : |Real.log (q_graph V u S) - Real.log (q_graph V (u.1, u₀.2) S)| ≤
      L_h * (S.card : ℝ) * |u.2 - u₀.2| := by
    have hsub_h : ∀ h' ∈ Set.Icc (min u.2 u₀.2) (max u.2 u₀.2), h_min ≤ h' ∧ h' ≤ h_max :=
      fun h' hh' => ⟨le_trans (le_min huh.1 hu₀h.1) hh'.1, le_trans hh'.2 (max_le huh.2 hu₀h.2)⟩
    have hu_eq : u = (u.1, u.2) := Prod.ext rfl rfl
    rw [hu_eq]
    refine mvt_interval_bound (f := fun h' => Real.log (q_graph V (u.1, h') S))
      (f' := fun h' => 2 * (
        (∑ w : (V \ S : Finset (ZLat d)),
          isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => h') (isingSpinProd {w})) -
        (∑ v : V, isingExpect 1 (u.1 • nnAdj V) (fun _ => h') (isingSpinProd {v}))))
      (mul_nonneg hLh_nn (Nat.cast_nonneg _))
      (fun h' _ => by
        have hfun : (fun t => Real.log (q_graph V (u.1, t) S)) =
            fun t => 2 * (Real.log (Z_tilde (V \ S) (u.1 • nnAdj (V \ S)) t) -
                          Real.log (Z_tilde V (u.1 • nnAdj V) t)) :=
          funext fun t => hlog_q_eq (u.1, t)
        rw [hfun]
        exact ((hasDerivAt_log_Z_tilde_h (V \ S) u.1 h').sub
          (hasDerivAt_log_Z_tilde_h V u.1 h')).const_mul 2)
      (fun h' hh' => ?_)
    have hh'_in : h_min ≤ h' ∧ h' ≤ h_max := hsub_h h' hh'
    have hpart2b := (lemma_3_1_spin_interpolation ext hβ0 hβ hh0 hh V
      (u := (u.1, h')) huβ hh'_in).2.2.1 S
    have hV_split : ∑ v : V, isingExpect 1 (u.1 • nnAdj V) (fun _ => h') (isingSpinProd {v}) =
        (∑ z ∈ S.attach,
          isingExpect 1 (u.1 • nnAdj V) (fun _ => h')
            (isingSpinProd {⟨z.1, hSV z.2⟩})) +
        (∑ w : (V \ S : Finset (ZLat d)),
          isingExpect 1 (u.1 • nnAdj V) (fun _ => h')
            (isingSpinProd {⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩})) := by
      have h1 : ∑ v : V, isingExpect 1 (u.1 • nnAdj V) (fun _ => h') (isingSpinProd {v}) =
          (∑ v ∈ Finset.univ.filter (fun v : V => v.1 ∈ S),
            isingExpect 1 (u.1 • nnAdj V) (fun _ => h') (isingSpinProd {v})) +
          (∑ v ∈ Finset.univ.filter (fun v : V => v.1 ∉ S),
            isingExpect 1 (u.1 • nnAdj V) (fun _ => h') (isingSpinProd {v})) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V => v.1 ∈ S) _).symm
      rw [h1]
      congr 1
      · refine Finset.sum_bij (fun v hv => (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : {z // z ∈ S}))
          (fun _ _ => Finset.mem_attach _ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun p : {z // z ∈ S} => p.1) h))
          (fun z _ => ⟨⟨z.1, hSV z.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
          (fun _ _ => rfl)
      · refine Finset.sum_bij
          (fun v hv => (⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩⟩ :
            (V \ S : Finset (ZLat d))))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext (congrArg (fun p : (V \ S : Finset (ZLat d)) => p.1) h))
          (fun w _ => ⟨⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp w.2).2⟩, rfl⟩)
          (fun _ _ => rfl)
    rw [hV_split]
    have hsplit : (∑ w : (V \ S : Finset (ZLat d)),
        isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => h') (isingSpinProd {w})) -
      ((∑ z ∈ S.attach,
          isingExpect 1 (u.1 • nnAdj V) (fun _ => h') (isingSpinProd {⟨z.1, hSV z.2⟩})) +
       (∑ w : (V \ S : Finset (ZLat d)),
          isingExpect 1 (u.1 • nnAdj V) (fun _ => h')
            (isingSpinProd {⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩}))) =
      -(∑ z ∈ S.attach,
          isingExpect 1 (u.1 • nnAdj V) (fun _ => h') (isingSpinProd {⟨z.1, hSV z.2⟩})) +
      ∑ w : (V \ S : Finset (ZLat d)),
        (isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => h') (isingSpinProd {w}) -
         isingExpect 1 (u.1 • nnAdj V) (fun _ => h')
          (isingSpinProd {⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩})) := by
      have hsub_eq := Finset.sum_sub_distrib (s := (Finset.univ : Finset (V \ S : Finset (ZLat d))))
        (f := fun w => isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => h') (isingSpinProd {w}))
        (g := fun w => isingExpect 1 (u.1 • nnAdj V) (fun _ => h')
          (isingSpinProd {⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩}))
      linarith
    rw [hsplit, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hb_first : |-(∑ z ∈ S.attach,
        isingExpect 1 (u.1 • nnAdj V) (fun _ => h') (isingSpinProd {⟨z.1, hSV z.2⟩}))| ≤
        (S.card : ℝ) := by
      rw [abs_neg]
      calc |∑ z ∈ S.attach, _|
          ≤ ∑ z ∈ S.attach, |isingExpect 1 (u.1 • nnAdj V) (fun _ => h')
              (isingSpinProd {⟨z.1, hSV z.2⟩})| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z ∈ S.attach, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => abs_isingExpect_spinProd_le_one _ _ _
        _ = (S.card : ℝ) := by simp
    have hb_second : |∑ w : (V \ S : Finset (ZLat d)),
        (isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => h') (isingSpinProd {w}) -
         isingExpect 1 (u.1 • nnAdj V) (fun _ => h')
          (isingSpinProd {⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩}))| ≤
        4 * (d : ℝ) * β_max * M_exp * (S.card : ℝ) := by
      calc |∑ w : (V \ S : Finset (ZLat d)), _|
          ≤ ∑ w : (V \ S : Finset (ZLat d)),
              |isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => h') (isingSpinProd {w}) -
               isingExpect 1 (u.1 • nnAdj V) (fun _ => h')
                (isingSpinProd {⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩})| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ w : (V \ S : Finset (ZLat d)),
              (β_max * ∑ e ∈ incSpatialEdges V S, ∑ i ∈ e.toFinset,
                Real.exp (-a * (l1NormZ (i - w.1) : ℝ))) := by
            refine Finset.sum_le_sum fun w _ => ?_
            have hb := hpart2b {w} (Or.inl (Finset.card_singleton w))
            have himg : ({w} : Finset (V \ S : Finset (ZLat d))).attach.image
                (fun x => (⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩ : V)) =
                {⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩} := by
              ext v; simp [eq_comm]
            rw [himg] at hb
            simpa using hb
        _ = β_max * ∑ e ∈ incSpatialEdges V S, ∑ i ∈ e.toFinset,
              ∑ y ∈ V \ S, Real.exp (-a * (l1NormZ (i - y) : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_coe_sort (V \ S) (fun y => Real.exp (-a * (l1NormZ (i - y) : ℝ)))
        _ ≤ β_max * ∑ e ∈ incSpatialEdges V S, ∑ _i ∈ e.toFinset, M_exp := by
            apply mul_le_mul_of_nonneg_left _ hβmax_pos.le
            refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ =>
              sum_exp_neg_l1NormZ_le (V \ S) i ha_pos
        _ ≤ 4 * (d : ℝ) * β_max * M_exp * (S.card : ℝ) := by
            have he2 : ∀ e ∈ incSpatialEdges V S, (e.toFinset.card : ℝ) = 2 := fun e he => by
              exact_mod_cast edge_toFinset_card_two_local (Finset.mem_filter.mp he).1
            have hsum_e : ∑ e ∈ incSpatialEdges V S, ∑ _i ∈ e.toFinset, M_exp =
                ((incSpatialEdges V S).card : ℝ) * (2 * M_exp) := by
              calc ∑ e ∈ incSpatialEdges V S, ∑ _i ∈ e.toFinset, M_exp
                  = ∑ e ∈ incSpatialEdges V S, (2 : ℝ) * M_exp := by
                    refine Finset.sum_congr rfl fun e he => ?_
                    rw [Finset.sum_const, nsmul_eq_mul, he2 e he]
                _ = ((incSpatialEdges V S).card : ℝ) * (2 * M_exp) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
            rw [hsum_e]
            have hinc : ((incSpatialEdges V S).card : ℝ) ≤ 2 * (d : ℝ) * (S.card : ℝ) := by
              exact_mod_cast card_incSpatialEdges_le V S
            calc β_max * (((incSpatialEdges V S).card : ℝ) * (2 * M_exp))
                ≤ β_max * ((2 * (d : ℝ) * (S.card : ℝ)) * (2 * M_exp)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hinc (by positivity)) hβmax_pos.le
              _ = 4 * (d : ℝ) * β_max * M_exp * (S.card : ℝ) := by ring
    have htri := (abs_add_le _ _).trans (add_le_add hb_first hb_second)
    calc 2 * |-(∑ z ∈ S.attach,
          isingExpect 1 (u.1 • nnAdj V) (fun _ => h') (isingSpinProd {⟨z.1, hSV z.2⟩})) +
        ∑ w : (V \ S : Finset (ZLat d)),
          (isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => h') (isingSpinProd {w}) -
           isingExpect 1 (u.1 • nnAdj V) (fun _ => h')
            (isingSpinProd {⟨w.1, (Finset.mem_sdiff.mp w.2).1⟩}))|
        ≤ 2 * ((S.card : ℝ) + 4 * (d : ℝ) * β_max * M_exp * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_left htri (by norm_num)
      _ = L_h * (S.card : ℝ) := by dsimp [L_h]; ring
  -- Combine β-step and h-step with |u.1 - u₀.1| ≤ paramDist u u₀ and |u.2 - u₀.2| ≤ paramDist u u₀
  have hd1 : |u.1 - u₀.1| ≤ paramDist u u₀ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hd2 : |u.2 - u₀.2| ≤ paramDist u u₀ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hadd_eq : Real.log (q_graph V u S) - Real.log (q_graph V u₀ S) =
      (Real.log (q_graph V u S) - Real.log (q_graph V (u.1, u₀.2) S)) +
      (Real.log (q_graph V (u.1, u₀.2) S) - Real.log (q_graph V u₀ S)) := by ring
  rw [hadd_eq]
  calc |(Real.log (q_graph V u S) - Real.log (q_graph V (u.1, u₀.2) S)) +
        (Real.log (q_graph V (u.1, u₀.2) S) - Real.log (q_graph V u₀ S))|
      ≤ |Real.log (q_graph V u S) - Real.log (q_graph V (u.1, u₀.2) S)| +
        |Real.log (q_graph V (u.1, u₀.2) S) - Real.log (q_graph V u₀ S)| := abs_add_le _ _
    _ ≤ L_h * (S.card : ℝ) * |u.2 - u₀.2| + L_β * (S.card : ℝ) * |u.1 - u₀.1| :=
        add_le_add hh_step hβ_step
    _ ≤ L_h * (S.card : ℝ) * paramDist u u₀ + L_β * (S.card : ℝ) * paramDist u u₀ :=
        add_le_add
          (mul_le_mul_of_nonneg_left hd2 (mul_nonneg hLh_nn (Nat.cast_nonneg _)))
          (mul_le_mul_of_nonneg_left hd1 (mul_nonneg hLβ_nn (Nat.cast_nonneg _)))
    _ = (L_β + L_h) * paramDist u u₀ * (S.card : ℝ) := by ring

/-- **Lemma 3.2 (`oz:comp`, Cluster-weight comparison and uniform volume tail).** -/
theorem lemma_3_2_cluster_comparison {d : ℕ} (_hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {β_min β_max h_min h_max : ℝ}
    (hβ0 : 0 < β_min) (hβ : β_min ≤ β_max) (hh0 : 0 < h_min) (hh : h_min ≤ h_max) :
    let Q : Set (ℝ × ℝ) := {u | β_min ≤ u.1 ∧ u.1 ≤ β_max ∧ h_min ≤ u.2 ∧ u.2 ≤ h_max}
    let a₀ : ℝ := 2 * Real.log (Real.cosh h_min)
    ∃ L : ℝ, 0 ≤ L ∧
      -- (i) Existence and translation invariance of q_u(S), cluster sum, and uniform volume tail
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
      -- (ii) Multiplicative comparison of complete cluster weights across u, u₀ ∈ Q
      (∀ u ∈ Q, ∀ u₀ ∈ Q, ∀ x : ZLat d, ∀ C : SpatialCluster d,
        (0 : ZLat d) ∈ C.verts → x ∈ C.verts →
        Real.exp (-L * paramDist u u₀ * (C.verts.card : ℝ)) * w_cluster d u₀ C x
          ≤ w_cluster d u C x ∧
        w_cluster d u C x
          ≤ Real.exp (L * paramDist u u₀ * (C.verts.card : ℝ)) * w_cluster d u₀ C x) := by
  intro Q a₀
  let a : ℝ := Real.log (Real.cosh h_min)
  let M_exp : ℝ := ((1 + Real.exp (-a)) / (1 - Real.exp (-a))) ^ d
  let L_β : ℝ := 4 * (d : ℝ) + 16 * (d : ℝ) ^ 2 * β_max * M_exp
  let L_h : ℝ := 2 + 8 * (d : ℝ) * β_max * M_exp
  let K_a : ℝ := max (Real.cosh β_max / Real.sinh β_min)
    (Real.sinh β_max / (Real.cosh β_min - 1))
  let L : ℝ := 4 * (d : ℝ) * K_a + L_β + L_h
  have ha_pos : 0 < a := Real.log_pos (cosh_gt_one_of_pos_local hh0)
  have hr_lt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hM_nn : 0 ≤ M_exp := pow_nonneg (div_nonneg (by positivity) (by linarith)) d
  have hβmax_pos : 0 < β_max := lt_of_lt_of_le hβ0 hβ
  have hKa_nn : 0 ≤ K_a :=
    le_trans (div_nonneg (Real.cosh_pos _).le (sinh_pos_of_pos_local hβ0).le) (le_max_left _ _)
  have hL_nn : 0 ≤ L := by dsimp [L, L_β, L_h]; positivity
  have hupper : ∀ u ∈ Q, ∀ u₀ ∈ Q, ∀ x : ZLat d, ∀ C : SpatialCluster d,
      w_cluster d u C x ≤
        Real.exp (L * paramDist u u₀ * (C.verts.card : ℝ)) * w_cluster d u₀ C x := by
    intro u hu u₀ hu₀ x C
    have huβ : β_min ≤ u.1 ∧ u.1 ≤ β_max := ⟨hu.1, hu.2.1⟩
    have huh : h_min ≤ u.2 ∧ u.2 ≤ h_max := ⟨hu.2.2.1, hu.2.2.2⟩
    have hu₀β : β_min ≤ u₀.1 ∧ u₀.1 ≤ β_max := ⟨hu₀.1, hu₀.2.1⟩
    have hu₀h : h_min ≤ u₀.2 ∧ u₀.2 ≤ h_max := ⟨hu₀.2.2.1, hu₀.2.2.2⟩
    -- Compare q_inf d u C.verts and q_inf d u₀ C.verts via n → ∞
    let S := C.verts
    let N : ℕ := S.sup (fun z => Finset.univ.sup (fun i : Fin d => (z i).natAbs))
    have hq_box_le : ∀ n : ℕ, N ≤ n →
        q_graph (box d n) u S ≤
          Real.exp ((L_β + L_h) * paramDist u u₀ * (S.card : ℝ)) *
            q_graph (box d n) u₀ S := by
      intro n hn
      have hSV : S ⊆ box d n := by
        intro z hz; rw [mem_box_iff]; intro i
        exact le_trans (le_trans (Finset.le_sup (f := fun j : Fin d => (z j).natAbs)
            (Finset.mem_univ i))
          (Finset.le_sup (f := fun w : ZLat d => Finset.univ.sup (fun j : Fin d => (w j).natAbs))
            hz)) hn
      have hlog := log_q_graph_diff_le ext hβ0 hβ hh0 hh hSV huβ huh hu₀β hu₀h
      have hle : Real.log (q_graph (box d n) u S) ≤
          (L_β + L_h) * paramDist u u₀ * (S.card : ℝ) + Real.log (q_graph (box d n) u₀ S) := by
        linarith [(le_abs_self (Real.log (q_graph (box d n) u S) -
          Real.log (q_graph (box d n) u₀ S))).trans hlog]
      have hexp := Real.exp_le_exp.mpr hle
      rwa [Real.exp_add, Real.exp_log (q_graph_pos _ _ _), Real.exp_log (q_graph_pos _ _ _)] at hexp
    have hq_u := (tendsto_q_graph_and_translate ext hβ0 hβ hh0 hh S huβ huh).1
    have hq_u₀ := (tendsto_q_graph_and_translate ext hβ0 hβ hh0 hh S hu₀β hu₀h).1
    have hq_u₀_pos := (tendsto_q_graph_and_translate ext hβ0 hβ hh0 hh S hu₀β hu₀h).2.1
    have hq_inf_le : q_inf d u S ≤
        Real.exp ((L_β + L_h) * paramDist u u₀ * (S.card : ℝ)) * q_inf d u₀ S :=
      le_of_tendsto_of_tendsto hq_u (hq_u₀.const_mul _) (Filter.eventually_atTop.mpr ⟨N, hq_box_le⟩)
    -- Compare a_cluster d u.1 C x and a_cluster d u₀.1 C x
    have hd1 : |u.1 - u₀.1| ≤ paramDist u u₀ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have ha_le : a_cluster d u.1 C x ≤
        Real.exp (4 * (d : ℝ) * K_a * paramDist u u₀ * (S.card : ℝ)) *
          a_cluster d u₀.1 C x := by
      refine (a_cluster_le_exp_mul hβ0 huβ hu₀β C x).trans ?_
      apply mul_le_mul_of_nonneg_right _ (a_cluster_nonneg (lt_of_lt_of_le hβ0 hu₀β.1).le C x)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd1 (by positivity)) (Nat.cast_nonneg _)
    unfold w_cluster
    have hmul := mul_le_mul ha_le hq_inf_le (q_inf d u S |> fun _ =>
        (tendsto_q_graph_and_translate ext hβ0 hβ hh0 hh S huβ huh).2.1.le)
      (mul_nonneg (Real.exp_pos _).le (a_cluster_nonneg (lt_of_lt_of_le hβ0 hu₀β.1).le C x))
    refine hmul.trans_eq ?_
    have hexp_add :
        Real.exp (4 * (d : ℝ) * K_a * paramDist u u₀ * (S.card : ℝ)) *
        Real.exp ((L_β + L_h) * paramDist u u₀ * (S.card : ℝ)) =
        Real.exp (L * paramDist u u₀ * (S.card : ℝ)) := by
      rw [← Real.exp_add]; congr 1; dsimp [L]; ring
    calc (Real.exp (4 * (d : ℝ) * K_a * paramDist u u₀ * (S.card : ℝ)) * a_cluster d u₀.1 C x) *
          (Real.exp ((L_β + L_h) * paramDist u u₀ * (S.card : ℝ)) * q_inf d u₀ S)
        = (Real.exp (4 * (d : ℝ) * K_a * paramDist u u₀ * (S.card : ℝ)) *
           Real.exp ((L_β + L_h) * paramDist u u₀ * (S.card : ℝ))) *
          (a_cluster d u₀.1 C x * q_inf d u₀ S) := by ring
      _ = Real.exp (L * paramDist u u₀ * (S.card : ℝ)) * (a_cluster d u₀.1 C x * q_inf d u₀ S) := by
          rw [hexp_add]
  refine ⟨L, hL_nn, ?_, ?_, ?_⟩
  · intro S u hu
    exact tendsto_q_graph_and_translate ext hβ0 hβ hh0 hh S ⟨hu.1, hu.2.1⟩ ⟨hu.2.2.1, hu.2.2.2⟩
  · intro u hu x
    exact hasSum_w_cluster_and_tail ext hβ0 hβ hh0 hh ⟨hu.1, hu.2.1⟩ ⟨hu.2.2.1, hu.2.2.2⟩ x
  · intro u hu u₀ hu₀ x C _ _
    have h1 := hupper u hu u₀ hu₀ x C
    have h2 := hupper u₀ hu₀ u hu x C
    have hdist_symm : paramDist u₀ u = paramDist u u₀ := by
      unfold paramDist
      congr 1; ring
    rw [hdist_symm] at h2
    refine ⟨?_, h1⟩
    have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-L * paramDist u u₀ * (C.verts.card : ℝ))).le
    have hcancel : Real.exp (-L * paramDist u u₀ * (C.verts.card : ℝ)) *
        Real.exp (L * paramDist u u₀ * (C.verts.card : ℝ)) = 1 := by
      rw [← Real.exp_add]
      have : -L * paramDist u u₀ * (C.verts.card : ℝ) +
          L * paramDist u u₀ * (C.verts.card : ℝ) = 0 := by ring
      rw [this, Real.exp_zero]
    calc Real.exp (-L * paramDist u u₀ * (C.verts.card : ℝ)) * w_cluster d u₀ C x
        ≤ Real.exp (-L * paramDist u u₀ * (C.verts.card : ℝ)) *
            (Real.exp (L * paramDist u u₀ * (C.verts.card : ℝ)) * w_cluster d u C x) := hmul
      _ = (Real.exp (-L * paramDist u u₀ * (C.verts.card : ℝ)) *
            Real.exp (L * paramDist u u₀ * (C.verts.card : ℝ))) * w_cluster d u C x := by ring
      _ = w_cluster d u C x := by rw [hcancel, one_mul]

/-! ### Stage 4: Local Lipschitz continuity of `τ_u` and Hausdorff convergence of `W_u` -/

private def negField (u : ℝ × ℝ) : ℝ × ℝ := (u.1, -u.2)

private lemma negField_negField (u : ℝ × ℝ) : negField (negField u) = u := by
  ext <;> simp [negField]

private lemma paramDist_negField (u v : ℝ × ℝ) :
    paramDist (negField u) (negField v) = paramDist u v := by
  unfold paramDist negField
  congr 1; ring

private lemma isingBoltzmannWeight_negField {d : ℕ} (V : Finset (ZLat d))
    (β h : ℝ) (ω : V → Bool) :
    isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => -h) (flipConfig ω) =
      isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => h) ω := by
  simp only [isingBoltzmannWeight_def, isingHamiltonian_def, isingSpin_flipConfig]
  congr 1
  have h1 : (∑ i : V, ∑ j : V, (β • nnAdj V) i j * -isingSpin (ω i) * -isingSpin (ω j)) =
      ∑ i : V, ∑ j : V, (β • nnAdj V) i j * isingSpin (ω i) * isingSpin (ω j) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i : V, -h * -isingSpin (ω i)) = ∑ i : V, h * isingSpin (ω i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]

private lemma isingSpinCov_negField {d : ℕ} (V : Finset (ZLat d))
    (β h : ℝ) (x y : V) :
    isingSpinCov 1 (β • nnAdj V) (fun _ => -h) {x} {y} =
      isingSpinCov 1 (β • nnAdj V) (fun _ => h) {x} {y} := by
  let eFlip : (V → Bool) ≃ (V → Bool) :=
    ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
  have hpart : isingPartition 1 (β • nnAdj V) (fun _ => -h) =
      isingPartition 1 (β • nnAdj V) (fun _ => h) := by
    rw [isingPartition_eq_tsum, isingPartition_eq_tsum, ← eFlip.tsum_eq]
    exact tsum_congr fun ω => isingBoltzmannWeight_negField V β h ω
  have hsingle : ∀ v : V,
      isingExpect 1 (β • nnAdj V) (fun _ => -h) (isingSpinProd {v}) =
        -isingExpect 1 (β • nnAdj V) (fun _ => h) (isingSpinProd {v}) := by
    intro v
    rw [isingExpect_eq_tsum, isingExpect_eq_tsum, hpart, ← neg_div]
    congr 1
    rw [← eFlip.tsum_eq, ← tsum_neg]
    refine tsum_congr fun ω => ?_
    change isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => -h) (flipConfig ω) *
        isingSpinProd {v} (flipConfig ω) =
      -(isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => h) ω * isingSpinProd {v} ω)
    rw [isingBoltzmannWeight_negField V β h ω, isingSpinProd_singleton,
      isingSpinProd_singleton, isingSpin_flipConfig]
    ring
  have hpair : isingExpect 1 (β • nnAdj V) (fun _ => -h)
        (fun ω => isingSpinProd {x} ω * isingSpinProd {y} ω) =
      isingExpect 1 (β • nnAdj V) (fun _ => h)
        (fun ω => isingSpinProd {x} ω * isingSpinProd {y} ω) := by
    rw [isingExpect_eq_tsum, isingExpect_eq_tsum, hpart]
    congr 1
    rw [← eFlip.tsum_eq]
    refine tsum_congr fun ω => ?_
    change isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => -h) (flipConfig ω) *
        (isingSpinProd {x} (flipConfig ω) * isingSpinProd {y} (flipConfig ω)) =
      isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => h) ω *
        (isingSpinProd {x} ω * isingSpinProd {y} ω)
    simp only [isingBoltzmannWeight_negField V β h ω, isingSpinProd_singleton,
      isingSpin_flipConfig]
    ring
  rw [isingSpinCov_def, isingSpinCov_def, hpair, hsingle x, hsingle y]
  ring

private lemma G_box_negField {d : ℕ} (n : ℕ) (u : ℝ × ℝ) (x : ZLat d) :
    G_box d n (negField u) x = G_box d n u x := by
  unfold G_box negField
  dsimp only
  split_ifs with hx
  · exact isingSpinCov_negField (box d n) u.1 u.2 ⟨0, hx.1⟩ ⟨x, hx.2⟩
  · rfl

private lemma G_inf_negField {d : ℕ} (u : ℝ × ℝ) (x : ZLat d) :
    G_inf d (negField u) x = G_inf d u x := by
  unfold G_inf
  simp_rw [G_box_negField]

private lemma tau_negField {d : ℕ} (u : ℝ × ℝ) (x : RVec d) :
    tau d (negField u) x = tau d u x := by
  unfold tau
  simp_rw [G_inf_negField]

private lemma polarBody_negField {d : ℕ} (u : ℝ × ℝ) :
    polarBody d (negField u) = polarBody d u := by
  unfold polarBody
  simp_rw [tau_negField]

private lemma l2NormR_nonneg_local {d : ℕ} (x : RVec d) : 0 ≤ l2NormR x :=
  Real.sqrt_nonneg _

private lemma l2NormR_zero_local {d : ℕ} : l2NormR (0 : RVec d) = 0 := by
  unfold l2NormR; simp

private lemma l2NormR_neg_local {d : ℕ} (x : RVec d) : l2NormR (-x) = l2NormR x := by
  unfold l2NormR; simp

private lemma l2NormR_pos_of_ne_zero_local {d : ℕ} {x : RVec d} (hx : x ≠ 0) :
    0 < l2NormR x := by
  have hex : ∃ i : Fin d, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  rcases hex with ⟨i, hi⟩
  unfold l2NormR
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (f := fun j : Fin d => (x j) ^ 2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)))

private lemma l2NormR_le_l1NormR_local {d : ℕ} (x : RVec d) : l2NormR x ≤ l1NormR x := by
  unfold l2NormR l1NormR
  have h1 : ∑ i : Fin d, (x i) ^ 2 = ∑ i : Fin d, |x i| ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq_abs (x i)).symm
  have h2 : ∑ i : Fin d, |x i| ^ 2 ≤ (∑ i : Fin d, |x i|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg (x i)
  calc Real.sqrt (∑ i : Fin d, (x i) ^ 2)
      ≤ Real.sqrt ((∑ i : Fin d, |x i|) ^ 2) := Real.sqrt_le_sqrt (h1 ▸ h2)
    _ = ∑ i : Fin d, |x i| := Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg (x i))

private lemma l1NormR_le_sqrt_d_mul_l2NormR_local {d : ℕ} (x : RVec d) :
    l1NormR x ≤ Real.sqrt (d : ℝ) * l2NormR x := by
  unfold l1NormR l2NormR
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
  calc ∑ i : Fin d, |x i|
      = Real.sqrt ((∑ i : Fin d, |x i|) ^ 2) :=
        (Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg (x i))).symm
    _ ≤ Real.sqrt ((d : ℝ) * ∑ i : Fin d, (x i) ^ 2) := Real.sqrt_le_sqrt hcs

private lemma abs_intCast_eq_natAbs_local (k : ℤ) : |(k : ℝ)| = (k.natAbs : ℝ) := by
  cases k with
  | ofNat m =>
    change |(m : ℝ)| = (m : ℝ)
    exact abs_of_nonneg (Nat.cast_nonneg m)
  | negSucc m =>
    rw [Int.cast_negSucc, abs_neg, Int.natAbs_negSucc, Nat.cast_succ]
    exact abs_of_nonneg (by positivity)

private lemma floorVec_l1_bounds_local {d : ℕ} (n : ℕ) (x : RVec d) :
    (n : ℝ) * l1NormR x - (d : ℝ) ≤ (l1NormZ (floorVec n x) : ℝ) ∧
    (l1NormZ (floorVec n x) : ℝ) ≤ (n : ℝ) * l1NormR x + (d : ℝ) := by
  have hlhs : (l1NormZ (floorVec n x) : ℝ) = ∑ i : Fin d, |(⌊(n : ℝ) * x i⌋ : ℝ)| := by
    unfold l1NormZ floorVec
    push_cast
    exact Finset.sum_congr rfl fun i _ => (abs_intCast_eq_natAbs_local _).symm
  have hrhs : (n : ℝ) * l1NormR x = ∑ i : Fin d, |(n : ℝ) * x i| := by
    unfold l1NormR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [abs_mul, hn_abs]
  have hcoord : ∀ i : Fin d,
      |(|(⌊(n : ℝ) * x i⌋ : ℝ)| - |(n : ℝ) * x i|)| ≤ 1 := by
    intro i
    refine (abs_abs_sub_abs_le _ _).trans (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [Int.lt_floor_add_one ((n : ℝ) * x i)]
    · linarith [Int.floor_le ((n : ℝ) * x i)]
  rw [hlhs, hrhs]
  have hd_eq : (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) := by simp
  constructor
  · have hsum : ∑ i : Fin d, (|(n : ℝ) * x i| - 1) ≤ ∑ i : Fin d, |(⌊(n : ℝ) * x i⌋ : ℝ)| :=
      Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (hcoord i)).1]
    rw [Finset.sum_sub_distrib, ← hd_eq] at hsum
    exact hsum
  · have hsum : ∑ i : Fin d, |(⌊(n : ℝ) * x i⌋ : ℝ)| ≤ ∑ i : Fin d, (|(n : ℝ) * x i| + 1) :=
      Finset.sum_le_sum fun i _ => by linarith [(abs_le.mp (hcoord i)).2]
    rw [Finset.sum_add_distrib, ← hd_eq] at hsum
    exact hsum

private def signedBasisZ {d : ℕ} (i : Fin d) (b : Bool) : ZLat d :=
  fun j => if j = i then (if b then 1 else -1) else 0

private lemma isNearestNeighbor_zero_signedBasisZ {d : ℕ} (i : Fin d) (b : Bool) :
    isNearestNeighbor 0 (signedBasisZ i b) := by
  unfold isNearestNeighbor l1NormZ signedBasisZ
  rw [Finset.sum_eq_single i]
  · cases b <;> simp
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma signedBasisZ_ne_zero {d : ℕ} (i : Fin d) (b : Bool) :
    signedBasisZ i b ≠ 0 :=
  fun h => isNearestNeighbor_irrefl 0 (h ▸ isNearestNeighbor_zero_signedBasisZ i b)

private def singleEdgeCluster {d : ℕ} (i : Fin d) (b : Bool) : SpatialCluster d where
  verts := {0, signedBasisZ i b}
  edges := {s(0, signedBasisZ i b)}
  verts_nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  edges_valid := fun e he => by
    rw [Finset.mem_singleton] at he
    exact ⟨0, signedBasisZ i b, he, Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      isNearestNeighbor_zero_signedBasisZ i b⟩
  connected := fun x hx y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Finset.mem_singleton_self _)
    · exact Relation.ReflTransGen.single (by rw [Finset.mem_singleton]; exact Sym2.eq_swap)
    · exact Relation.ReflTransGen.refl

private lemma singleEdgeCluster_verts_card {d : ℕ} (i : Fin d) (b : Bool) :
    (singleEdgeCluster i b).verts.card = 2 :=
  Finset.card_pair (signedBasisZ_ne_zero i b).symm

private lemma sinh_le_a_cluster_singleEdge {d : ℕ} {β : ℝ} (hβ : 0 < β)
    (i : Fin d) (b : Bool) :
    Real.sinh β ≤ a_cluster d β (singleEdgeCluster i b) (signedBasisZ i b) := by
  classical
  let C := singleEdgeCluster i b
  let v := signedBasisZ i b
  have hv0 : v ≠ 0 := signedBasisZ_ne_zero i b
  have h0v : (0 : ZLat d) ∈ C.verts ∧ v ∈ C.verts :=
    ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hepw_nn : ∀ s : Fin 3, 0 ≤ edgeParityWeight β s := by
    intro s; fin_cases s
    · simp [edgeParityWeight]
    · exact (sinh_pos_of_pos_local hβ).le
    · simp only [edgeParityWeight]; linarith [one_le_cosh_local β]
  unfold a_cluster
  rw [ite_eq_left_iff.mpr fun h => (h h0v).elim]
  let n₀ : C.edges → Fin 3 := fun _ => 0
  let m₀ : C.edges → Fin 3 := fun _ => 1
  let e₀ : C.edges := ⟨s(0, v), Finset.mem_singleton_self _⟩
  have huniv_e : (Finset.univ : Finset C.edges) = {e₀} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp e.2)
  have hsrc_n : paritySources C n₀ = ∅ := by
    ext z
    simp only [paritySources, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _
    unfold hasOddDegree
    have hempty : Finset.univ.filter (fun e : C.edges => z ∈ e.1 ∧ n₀ e = 1) = ∅ := by
      ext e; simp [n₀]
    rw [hempty, Finset.card_empty]
    exact Nat.not_odd_zero
  have hsrc_m : paritySources C m₀ = (if v = 0 then ∅ else {0, v}) := by
    rw [ite_eq_right_iff.mpr fun h => (hv0 h).elim]
    ext z
    simp only [paritySources, Finset.mem_filter]
    change (z ∈ ({0, v} : Finset (ZLat d)) ∧ hasOddDegree C m₀ z) ↔ z ∈ ({0, v} : Finset (ZLat d))
    refine ⟨And.left, fun hz => ⟨hz, ?_⟩⟩
    unfold hasOddDegree
    have hfilt : Finset.univ.filter (fun e : C.edges => z ∈ e.1 ∧ m₀ e = 1) = {e₀} := by
      ext e
      rw [huniv_e]
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨And.left, fun he => ⟨he, ?_, rfl⟩⟩
      rw [he]
      change z ∈ (s(0, v) : Sym2 (ZLat d))
      rw [Sym2.mem_iff]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hz
    rw [hfilt, Finset.card_singleton]
    exact odd_one
  have hcond0 : paritySources C n₀ = ∅ ∧
      paritySources C m₀ = (if v = 0 then ∅ else {0, v}) ∧
      (∀ e : C.edges, n₀ e ≠ 0 ∨ m₀ e ≠ 0) :=
    ⟨hsrc_n, hsrc_m, fun _ => Or.inr (by decide)⟩
  have hterm_nn : ∀ (n m : C.edges → Fin 3),
      0 ≤ (if paritySources C n = ∅ ∧
              paritySources C m = (if v = 0 then ∅ else {0, v}) ∧
              (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0) then
            ∏ e : C.edges, edgeParityWeight β (n e) * edgeParityWeight β (m e)
           else 0) := by
    intro n m
    by_cases h : paritySources C n = ∅ ∧
        paritySources C m = (if v = 0 then ∅ else {0, v}) ∧
        (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0)
    · rw [ite_eq_left_iff.mpr fun hn => (hn h).elim]
      exact Finset.prod_nonneg fun e _ => mul_nonneg (hepw_nn (n e)) (hepw_nn (m e))
    · rw [ite_eq_right_iff.mpr fun hp => (h hp).elim]
  have hle1 : (if paritySources C n₀ = ∅ ∧
          paritySources C m₀ = (if v = 0 then ∅ else {0, v}) ∧
          (∀ e : C.edges, n₀ e ≠ 0 ∨ m₀ e ≠ 0) then
        ∏ e : C.edges, edgeParityWeight β (n₀ e) * edgeParityWeight β (m₀ e)
      else 0) ≤
      ∑ n : C.edges → Fin 3, ∑ m : C.edges → Fin 3,
        if paritySources C n = ∅ ∧
           paritySources C m = (if v = 0 then ∅ else {0, v}) ∧
           (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0) then
          ∏ e : C.edges, edgeParityWeight β (n e) * edgeParityWeight β (m e)
        else 0 := by
    refine (Finset.single_le_sum (fun m _ => hterm_nn n₀ m) (Finset.mem_univ m₀)).trans ?_
    exact Finset.single_le_sum
      (fun n _ => Finset.sum_nonneg fun m _ => hterm_nn n m)
      (Finset.mem_univ n₀)
  rw [ite_eq_left_iff.mpr fun h => (h hcond0).elim, huniv_e, Finset.prod_singleton] at hle1
  have hlhs_eq : edgeParityWeight β (n₀ e₀) * edgeParityWeight β (m₀ e₀) = Real.sinh β := by
    simp [n₀, m₀, edgeParityWeight]
  rw [hlhs_eq] at hle1
  exact hle1

private lemma pow_le_G_inf_of_signedBasis {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu : u ∈ nonzeroFieldDomain) {c' : ℝ} (hc' : 0 < c')
    (hbasis : ∀ (i : Fin d) (b : Bool), c' ≤ G_inf d u (signedBasisZ i b))
    (z : ZLat d) :
    c' ^ (l1NormZ z + 2) ≤ G_inf d u z := by
  have hind : ∀ (k : ℕ) (w : ZLat d), l1NormZ w = k → c' ^ (k + 2) ≤ G_inf d u w := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have hw0 : w = 0 := by
        funext i
        have hi : (w i).natAbs = 0 := by
          unfold l1NormZ at hw
          exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hw i
            (Finset.mem_univ i)
        exact Int.natAbs_eq_zero.mp hi
      subst hw0
      let i₀ : Fin d := ⟨0, by omega⟩
      have hsum0 : signedBasisZ i₀ true + signedBasisZ i₀ false = 0 := by
        funext j
        simp only [Pi.add_apply, Pi.zero_apply, signedBasisZ]
        by_cases hj : j = i₀ <;> simp [hj]
      have h1 := hbasis i₀ true
      have h2 := hbasis i₀ false
      have hG1_nn : 0 ≤ G_inf d u (signedBasisZ i₀ true) := le_trans hc'.le h1
      calc c' ^ (0 + 2)
          = c' * c' := by ring
        _ ≤ G_inf d u (signedBasisZ i₀ true) * G_inf d u (signedBasisZ i₀ false) :=
            mul_le_mul h1 h2 hc'.le hG1_nn
        _ ≤ G_inf d u (signedBasisZ i₀ true + signedBasisZ i₀ false) :=
            ext.ott_lem31_supermult u hu _ _
        _ = G_inf d u 0 := by rw [hsum0]
    | succ k ih =>
      intro w hw
      have hex : ∃ i : Fin d, w i ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : l1NormZ w = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [hall i]
        omega
      rcases hex with ⟨i, hi⟩
      let b : Bool := decide (0 < w i)
      let e : ZLat d := signedBasisZ i b
      let w' : ZLat d := w - e
      have hw_eq : w' + e = w := sub_add_cancel w e
      have hnorm_w' : l1NormZ w' = k := by
        have h1 := (Finset.add_sum_erase Finset.univ (fun j : Fin d => (w j).natAbs)
          (Finset.mem_univ i)).symm
        have h2 := (Finset.add_sum_erase Finset.univ (fun j : Fin d => (w' j).natAbs)
          (Finset.mem_univ i)).symm
        have herase : ∑ j ∈ Finset.univ.erase i, (w' j).natAbs =
            ∑ j ∈ Finset.univ.erase i, (w j).natAbs := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [w', e, signedBasisZ, hji]
        have hcoord : (w' i).natAbs + 1 = (w i).natAbs := by
          by_cases hpos : 0 < w i
          · have hb : b = true := decide_eq_true hpos
            have hwi : w' i = w i - 1 := by simp [w', e, signedBasisZ, hb]
            rw [hwi]; omega
          · have hb : b = false := decide_eq_false hpos
            have hneg : w i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi
            have hwi : w' i = w i + 1 := by simp [w', e, signedBasisZ, hb]
            rw [hwi]; omega
        unfold l1NormZ at hw ⊢
        omega
      have h1 := ih w' hnorm_w'
      have h2 := hbasis i b
      have hGw'_nn : 0 ≤ G_inf d u w' := le_trans (pow_pos hc' _).le h1
      calc c' ^ (k + 1 + 2)
          = c' ^ (k + 2) * c' := by ring
        _ ≤ G_inf d u w' * G_inf d u e := mul_le_mul h1 h2 hc'.le hGw'_nn
        _ ≤ G_inf d u (w' + e) := ext.ott_lem31_supermult u hu w' e
        _ = G_inf d u w := by rw [hw_eq]
  exact hind (l1NormZ z) z rfl

private lemma isNNCoupling_smul_nnAdj {d : ℕ} (V : Finset (ZLat d)) {β : ℝ} (hβ : 0 ≤ β) :
    IsNNCoupling V (β • nnAdj V) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y hnot => ?_⟩
  · simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]
    by_cases h : isNearestNeighbor x.1 y.1
    · have h' : isNearestNeighbor y.1 x.1 := isNearestNeighbor_symm h
      simp [h, h']
    · have h' : ¬ isNearestNeighbor y.1 x.1 := fun hyx => h (isNearestNeighbor_symm hyx)
      simp [h, h']
  · simp only [Matrix.smul_apply, nnAdj, smul_eq_mul]
    split_ifs <;> [exact mul_nonneg hβ zero_le_one; simp]
  · simp [Matrix.smul_apply, nnAdj, hnot]

private lemma lemma_3_3_posField {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ posFieldDomain) :
    ∃ (r C_lip : ℝ), 0 < r ∧ 0 ≤ C_lip ∧
      (∀ u ∈ nonzeroFieldDomain, ∀ v ∈ nonzeroFieldDomain,
        paramDist u u₀ < r → paramDist v u₀ < r →
        ∀ x y : RVec d,
          |tau d u x - tau d v y|
            ≤ C_lip * (paramDist u v * l2NormR x + l2NormR (x - y))) ∧
      (∀ u ∈ nonzeroFieldDomain, paramDist u u₀ < r →
        ∀ s ∈ unitSphere d, |tau d u s - tau d u₀ s| ≤ C_lip * paramDist u u₀) ∧
      Tendsto (fun u : ℝ × ℝ => Metric.hausdorffDist (polarBody d u) (polarBody d u₀))
        (nhds u₀) (nhds 0) := by
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos_real
  let r : ℝ := min u₀.1 u₀.2 / 2
  have hr_pos : 0 < r := half_pos (lt_min hu₀.1 hu₀.2)
  let β_min : ℝ := u₀.1 - r
  let β_max : ℝ := u₀.1 + r
  let h_min : ℝ := u₀.2 - r
  let h_max : ℝ := u₀.2 + r
  have hβ0 : 0 < β_min := by
    have : r ≤ u₀.1 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp [β_min]; linarith [hu₀.1]
  have hh0 : 0 < h_min := by
    have : r ≤ u₀.2 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp [h_min]; linarith [hu₀.2]
  have hβ_le : β_min ≤ β_max := by dsimp [β_min, β_max]; linarith
  have hh_le : h_min ≤ h_max := by dsimp [h_min, h_max]; linarith
  let Q : Set (ℝ × ℝ) := {u | β_min ≤ u.1 ∧ u.1 ≤ β_max ∧ h_min ≤ u.2 ∧ u.2 ≤ h_max}
  have hu₀_in_Q : u₀ ∈ Q := by
    dsimp [Q, β_min, β_max, h_min, h_max]; constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]
  have hball_sub_Q : ∀ u : ℝ × ℝ, paramDist u u₀ < r → u ∈ Q := by
    intro u hdist
    have hd1 : |u.1 - u₀.1| ≤ paramDist u u₀ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hd2 : |u.2 - u₀.2| ≤ paramDist u u₀ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    have h1 := abs_lt.mp (lt_of_le_of_lt hd1 hdist)
    have h2 := abs_lt.mp (lt_of_le_of_lt hd2 hdist)
    dsimp [Q, β_min, β_max, h_min, h_max]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hQ_sub_nz : ∀ u ∈ Q, u ∈ nonzeroFieldDomain := fun u hu =>
    ⟨lt_of_lt_of_le hβ0 hu.1, (lt_of_lt_of_le hh0 hu.2.2.1).ne'⟩
  have hQ_dist_u0 : ∀ u ∈ Q, paramDist u u₀ ≤ 2 * r := by
    intro u hu
    have h1 : |u.1 - u₀.1| ≤ r := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2.1]⟩
    have h2 : |u.2 - u₀.2| ≤ r := abs_le.mpr ⟨by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩
    have hsq1 : (u.1 - u₀.1) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq2 : (u.2 - u₀.2) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    unfold paramDist
    calc Real.sqrt ((u.1 - u₀.1) ^ 2 + (u.2 - u₀.2) ^ 2)
        ≤ Real.sqrt ((2 * r) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * r := Real.sqrt_sq (by linarith)
  -- Invoke Lemma 3.2 on Q
  let a : ℝ := Real.log (Real.cosh h_min)
  let a₀ : ℝ := 2 * a
  have ha_pos : 0 < a := Real.log_pos (cosh_gt_one_of_pos_local hh0)
  have ha0_pos : 0 < a₀ := mul_pos (by norm_num) ha_pos
  obtain ⟨L, hL_nn, hq_lim, hcluster_sum, hcluster_comp⟩ :=
    lemma_3_2_cluster_comparison hd ext hβ0 hβ_le hh0 hh_le
  -- Step 1: Uniform upper bound G_inf d u z ≤ exp(-a * l1NormZ z) on Q
  have hG_upper : ∀ u ∈ Q, ∀ z : ZLat d,
      G_inf d u z ≤ Real.exp (-a * (l1NormZ z : ℝ)) := by
    intro u hu z
    have hu_nz := hQ_sub_nz u hu
    rcases ext.lml_tendsto_G u hu_nz z with ⟨LG, hLG⟩
    have hG_eq : G_inf d u z = LG := hLG.limUnder_eq
    rw [hG_eq]
    let Nz : ℕ := Finset.univ.sup (fun i : Fin d => (z i).natAbs)
    have hbox_le : ∀ n : ℕ, Nz ≤ n → G_box d n u z ≤ Real.exp (-a * (l1NormZ z : ℝ)) := by
      intro n hn
      have h0n : (0 : ZLat d) ∈ box d n := zero_mem_box d n
      have hzn : z ∈ box d n := by
        rw [mem_box_iff]; intro i
        exact le_trans (Finset.le_sup (f := fun j : Fin d => (z j).natAbs) (Finset.mem_univ i)) hn
      unfold G_box
      simp only [h0n, hzn, and_self, ↓reduceDIte]
      have hnnC := isNNCoupling_smul_nnAdj (box d n) (lt_of_lt_of_le hβ0 hu.1).le
      have hott := ext.ott_lem32_finite (box d n) (u.1 • nnAdj (box d n)) hnnC u.2
        (lt_of_lt_of_le hh0 hu.2.2.1) ⟨0, h0n⟩ ⟨z, hzn⟩
      unfold G_graph at hott
      have hnorm_sub : l1NormZ ((0 : ZLat d) - z) = l1NormZ z := by
        unfold l1NormZ; simp
      rw [hnorm_sub] at hott
      have hcosh_le : Real.cosh h_min ≤ Real.cosh u.2 :=
        cosh_mono_nonneg_local hh0.le hu.2.2.1
      have hpow_le : Real.cosh h_min ^ l1NormZ z ≤ Real.cosh u.2 ^ l1NormZ z :=
        pow_le_pow_left₀ (Real.cosh_pos h_min).le hcosh_le _
      have hinv_le : (Real.cosh u.2 ^ l1NormZ z)⁻¹ ≤ (Real.cosh h_min ^ l1NormZ z)⁻¹ :=
        inv_anti₀ (pow_pos (Real.cosh_pos h_min) _) hpow_le
      have hexp_eq : (Real.cosh h_min ^ l1NormZ z)⁻¹ = Real.exp (-a * (l1NormZ z : ℝ)) := by
        dsimp [a]
        rw [show -Real.log (Real.cosh h_min) * (l1NormZ z : ℝ) =
            -(Real.log (Real.cosh h_min) * (l1NormZ z : ℝ)) by ring,
          Real.exp_neg, Real.exp_mul, Real.exp_log (Real.cosh_pos h_min), Real.rpow_natCast]
      exact hott.trans (hinv_le.trans_eq hexp_eq)
    exact le_of_tendsto hLG (Filter.eventually_atTop.mpr ⟨Nz, hbox_le⟩)
  -- Step 2: Uniform lower bound c'^(l1NormZ z + 2) ≤ G_inf d u z on Q
  have : Nonempty (Fin d × Bool) := ⟨(⟨0, by omega⟩, true)⟩
  let w_set : Finset ℝ :=
    (Finset.univ : Finset (Fin d × Bool)).image
      (fun p => w_cluster d u₀ (singleEdgeCluster p.1 p.2) (signedBasisZ p.1 p.2))
  have hw_set_ne : w_set.Nonempty := Finset.univ_nonempty.image _
  let w_min : ℝ := w_set.min' hw_set_ne
  have hw_min_pos : 0 < w_min := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨i, b⟩, _, rfl⟩
    have ha_pos' : 0 < a_cluster d u₀.1 (singleEdgeCluster i b) (signedBasisZ i b) :=
      lt_of_lt_of_le (sinh_pos_of_pos_local hu₀.1) (sinh_le_a_cluster_singleEdge hu₀.1 i b)
    have hq_pos' : 0 < q_inf d u₀ (singleEdgeCluster i b).verts :=
      (hq_lim (singleEdgeCluster i b).verts u₀ hu₀_in_Q).2.1
    exact mul_pos ha_pos' hq_pos'
  let c' : ℝ := min (1 / 2) (Real.exp (-4 * L * r) * w_min)
  have hc'_pos : 0 < c' := lt_min (by norm_num) (mul_pos (Real.exp_pos _) hw_min_pos)
  have hc'_le_half : c' ≤ 1 / 2 := min_le_left _ _
  have hG_basis : ∀ u ∈ Q, ∀ (i : Fin d) (b : Bool),
      c' ≤ G_inf d u (signedBasisZ i b) := by
    intro u hu i b
    let C := singleEdgeCluster i b
    let v := signedBasisZ i b
    have h0C : (0 : ZLat d) ∈ C.verts := Finset.mem_insert_self _ _
    have hvC : v ∈ C.verts := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hcomp_low := (hcluster_comp u hu u₀ hu₀_in_Q v C h0C hvC).1
    have hcardC : (C.verts.card : ℝ) = 2 := by
      exact_mod_cast singleEdgeCluster_verts_card i b
    rw [hcardC] at hcomp_low
    have hdist_le : paramDist u u₀ ≤ 2 * r := hQ_dist_u0 u hu
    have hexp_ge : Real.exp (-4 * L * r) ≤ Real.exp (-L * paramDist u u₀ * 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hL_nn, hdist_le]
    have hw0_ge : w_min ≤ w_cluster d u₀ C v :=
      Finset.min'_le w_set _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, b)))
    have hhas := (hcluster_sum u hu v).1
    have hw_nn : ∀ C' : SpatialCluster d, 0 ≤ w_cluster d u C' v := fun C' =>
      mul_nonneg (a_cluster_nonneg (lt_of_lt_of_le hβ0 hu.1).le C' v)
        (hq_lim C'.verts u hu).2.1.le
    have hw_le_G : w_cluster d u C v ≤ G_inf d u v := by
      rw [← hhas.tsum_eq]
      simpa using hhas.summable.sum_le_tsum ({C} : Finset (SpatialCluster d)) fun C' _ => hw_nn C'
    calc c' ≤ Real.exp (-4 * L * r) * w_min := min_le_right _ _
      _ ≤ Real.exp (-L * paramDist u u₀ * 2) * w_cluster d u₀ C v :=
          mul_le_mul hexp_ge hw0_ge hw_min_pos.le (Real.exp_pos _).le
      _ ≤ w_cluster d u C v := hcomp_low
      _ ≤ G_inf d u v := hw_le_G
  have hG_lower : ∀ u ∈ Q, ∀ z : ZLat d,
      c' ^ (l1NormZ z + 2) ≤ G_inf d u z :=
    fun u hu z => pow_le_G_inf_of_signedBasis hd ext (hQ_sub_nz u hu) hc'_pos (hG_basis u hu) z
  have hG_pos : ∀ u ∈ Q, ∀ z : ZLat d, 0 < G_inf d u z :=
    fun u hu z => lt_of_lt_of_le (pow_pos hc'_pos _) (hG_lower u hu z)
  -- Step 3: Uniform norm equivalence c_Q * l2NormR x ≤ tau d u x ≤ C_Q * l2NormR x on Q
  let c_Q : ℝ := a
  have hcQ_pos : 0 < c_Q := ha_pos
  have hlog_c'_neg : Real.log c' < 0 :=
    Real.log_neg hc'_pos (lt_of_le_of_lt hc'_le_half (by norm_num))
  let C_Q : ℝ := (-Real.log c') * Real.sqrt (d : ℝ)
  have hCQ_pos : 0 < C_Q := mul_pos (neg_pos.mpr hlog_c'_neg) hsqrt_d_pos
  have htau_tendsto : ∀ u ∈ Q, ∀ x : RVec d,
      Tendsto (fun n : ℕ => -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)))
        atTop (nhds (tau d u x)) := by
    intro u hu x
    rcases ext.ott_thm12_tau_exists u (hQ_sub_nz u hu) x with ⟨Lt, hLt⟩
    have heq : tau d u x = Lt := hLt.limUnder_eq
    rwa [heq]
  have hinv_tendsto : Tendsto (fun n : ℕ => (1 / (n : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htau_bounds : ∀ u ∈ Q, ∀ x : RVec d,
      c_Q * l2NormR x ≤ tau d u x ∧ tau d u x ≤ C_Q * l2NormR x := by
    intro u hu x
    constructor
    · -- Lower bound: c_Q * l2NormR x ≤ a * l1NormR x ≤ tau d u x
      have hseq_low : ∀ n : ℕ, 1 ≤ n →
          a * l1NormR x - a * (d : ℝ) * (1 / (n : ℝ)) ≤
            -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog_le : Real.log (G_inf d u (floorVec n x)) ≤
            -a * (l1NormZ (floorVec n x) : ℝ) := by
          have h1 := Real.log_le_log (hG_pos u hu (floorVec n x)) (hG_upper u hu (floorVec n x))
          rwa [Real.log_exp] at h1
        have hfl := (floorVec_l1_bounds_local n x).1
        have hmul1 : -(1 / (n : ℝ)) * (-a * (l1NormZ (floorVec n x) : ℝ)) ≤
            -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)) := by
          have hneg : -(1 / (n : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
          exact mul_le_mul_of_nonpos_left hlog_le hneg
        have hmul2 : a * l1NormR x - a * (d : ℝ) * (1 / (n : ℝ)) ≤
            -(1 / (n : ℝ)) * (-a * (l1NormZ (floorVec n x) : ℝ)) := by
          have halg : a * l1NormR x - a * (d : ℝ) * (1 / (n : ℝ)) =
              (a / (n : ℝ)) * ((n : ℝ) * l1NormR x - (d : ℝ)) := by
            field_simp [hn_pos.ne']
          have halg2 : -(1 / (n : ℝ)) * (-a * (l1NormZ (floorVec n x) : ℝ)) =
              (a / (n : ℝ)) * (l1NormZ (floorVec n x) : ℝ) := by ring
          rw [halg, halg2]
          exact mul_le_mul_of_nonneg_left hfl (div_nonneg ha_pos.le hn_pos.le)
        exact hmul2.trans hmul1
      have hlim_low : Tendsto
          (fun n : ℕ => a * l1NormR x - a * (d : ℝ) * (1 / (n : ℝ)))
          atTop (nhds (a * l1NormR x - a * (d : ℝ) * 0)) :=
        tendsto_const_nhds.sub (hinv_tendsto.const_mul _)
      have hle_l1 : a * l1NormR x ≤ tau d u x := by
        have h := le_of_tendsto_of_tendsto hlim_low (htau_tendsto u hu x)
          (Filter.eventually_atTop.mpr ⟨1, hseq_low⟩)
        linarith
      exact (mul_le_mul_of_nonneg_left (l2NormR_le_l1NormR_local x) ha_pos.le).trans hle_l1
    · -- Upper bound: tau d u x ≤ (-log c') * l1NormR x ≤ C_Q * l2NormR x
      let γ : ℝ := -Real.log c'
      have hγ_pos : 0 < γ := neg_pos.mpr hlog_c'_neg
      have hseq_up : ∀ n : ℕ, 1 ≤ n →
          -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)) ≤
            γ * l1NormR x + γ * ((d : ℝ) + 2) * (1 / (n : ℝ)) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog_ge : ((l1NormZ (floorVec n x) : ℝ) + 2) * Real.log c' ≤
            Real.log (G_inf d u (floorVec n x)) := by
          have h1 := Real.log_le_log (pow_pos hc'_pos _) (hG_lower u hu (floorVec n x))
          rw [Real.log_pow] at h1
          push_cast at h1
          exact h1
        have hfl := (floorVec_l1_bounds_local n x).2
        have hmul1 : -(1 / (n : ℝ)) * Real.log (G_inf d u (floorVec n x)) ≤
            -(1 / (n : ℝ)) * (((l1NormZ (floorVec n x) : ℝ) + 2) * Real.log c') :=
          mul_le_mul_of_nonpos_left hlog_ge (neg_nonpos.mpr (by positivity))
        have hmul2 : -(1 / (n : ℝ)) * (((l1NormZ (floorVec n x) : ℝ) + 2) * Real.log c') ≤
            γ * l1NormR x + γ * ((d : ℝ) + 2) * (1 / (n : ℝ)) := by
          have halg1 : -(1 / (n : ℝ)) * (((l1NormZ (floorVec n x) : ℝ) + 2) * Real.log c') =
              (γ / (n : ℝ)) * ((l1NormZ (floorVec n x) : ℝ) + 2) := by dsimp [γ]; ring
          have halg2 : γ * l1NormR x + γ * ((d : ℝ) + 2) * (1 / (n : ℝ)) =
              (γ / (n : ℝ)) * ((n : ℝ) * l1NormR x + (d : ℝ) + 2) := by
            field_simp [hn_pos.ne']; ring
          rw [halg1, halg2]
          exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hγ_pos.le hn_pos.le)
        exact hmul1.trans hmul2
      have hlim_up : Tendsto
          (fun n : ℕ => γ * l1NormR x + γ * ((d : ℝ) + 2) * (1 / (n : ℝ)))
          atTop (nhds (γ * l1NormR x + γ * ((d : ℝ) + 2) * 0)) :=
        tendsto_const_nhds.add (hinv_tendsto.const_mul _)
      have hle_l1 : tau d u x ≤ γ * l1NormR x := by
        have h := le_of_tendsto_of_tendsto (htau_tendsto u hu x) hlim_up
          (Filter.eventually_atTop.mpr ⟨1, hseq_up⟩)
        linarith
      calc tau d u x
          ≤ γ * l1NormR x := hle_l1
        _ ≤ γ * (Real.sqrt (d : ℝ) * l2NormR x) :=
            mul_le_mul_of_nonneg_left (l1NormR_le_sqrt_d_mul_l2NormR_local x) hγ_pos.le
        _ = C_Q * l2NormR x := by dsimp [C_Q, γ]; ring
  -- Step 4: Parameter Lipschitz bound |tau d u x - tau d v x| ≤ L * B * paramDist u v * l2NormR x
  let B : ℝ := 2 * C_Q / a₀
  have hB_pos : 0 < B := div_pos (mul_pos (by norm_num) hCQ_pos) ha0_pos
  have ha0_mul_B : a₀ * B = 2 * C_Q := by
    dsimp [B]; exact mul_div_cancel₀ _ ha0_pos.ne'
  have hparam_one_side : ∀ u ∈ Q, ∀ v ∈ Q, ∀ x : RVec d,
      tau d v x - tau d u x ≤ L * B * paramDist u v * l2NormR x := by
    intro u hu v hv x
    by_cases hx0 : x = 0
    · subst hx0
      have hu0 : tau d u 0 = 0 := ((ext.ott_thm12_tau_norm u (hQ_sub_nz u hu)).2.1 0).mpr rfl
      have hv0 : tau d v 0 = 0 := ((ext.ott_thm12_tau_norm v (hQ_sub_nz v hv)).2.1 0).mpr rfl
      rw [hu0, hv0, l2NormR_zero_local]
      simp
    · have hx_pos : 0 < l2NormR x := l2NormR_pos_of_ne_zero_local hx0
      have hdist_nn : 0 ≤ paramDist u v := Real.sqrt_nonneg _
      -- Since tau d v x ≤ C_Q * |x| < 2 * C_Q * |x|, eventually -(1/m) log G_inf d v (floorVec m x) < 2 * C_Q * |x|
      have htau_lt : tau d v x < 2 * C_Q * l2NormR x := by
        have h1 := (htau_bounds v hv x).2
        have h2 : 0 < C_Q * l2NormR x := mul_pos hCQ_pos hx_pos
        linarith
      have hev_v : ∀ᶠ m : ℕ in atTop,
          -(1 / (m : ℝ)) * Real.log (G_inf d v (floorVec m x)) < 2 * C_Q * l2NormR x :=
        (htau_tendsto v hv x).eventually (gt_mem_nhds htau_lt)
      rcases Filter.eventually_atTop.mp hev_v with ⟨M₀, hM₀⟩
      let M₁ : ℕ := max 1 M₀
      have hseq_bound : ∀ m : ℕ, M₁ ≤ m →
          -(1 / (m : ℝ)) * (Real.log 2 + L * paramDist u v) -
            L * B * paramDist u v * l2NormR x +
            (-(1 / (m : ℝ)) * Real.log (G_inf d v (floorVec m x))) ≤
          -(1 / (m : ℝ)) * Real.log (G_inf d u (floorVec m x)) := by
        intro m hm
        have hm1 : 1 ≤ m := le_trans (le_max_left 1 M₀) hm
        have hm0 : M₀ ≤ m := le_trans (le_max_right 1 M₀) hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        let z_m : ZLat d := floorVec m x
        let t_m : ℝ := B * (m : ℝ) * l2NormR x
        have htm_pos : 0 < t_m := mul_pos (mul_pos hB_pos hm_pos) hx_pos
        let k_m : ℕ := Nat.ceil t_m
        have hkm_ge1 : 1 ≤ k_m := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr htm_pos).ne'
        have hkm_low : t_m ≤ (k_m : ℝ) := Nat.le_ceil t_m
        have hkm_up : (k_m : ℝ) ≤ t_m + 1 := (Nat.ceil_lt_add_one htm_pos.le).le
        -- Split G_inf d u z_m at k_m
        have hhas_u := (hcluster_sum u hu z_m).1
        have htail_u := (hcluster_sum u hu z_m).2 k_m hkm_ge1
        have hhas_v := (hcluster_sum v hv z_m).1
        have hw_u_nn : ∀ C : SpatialCluster d, 0 ≤ w_cluster d u C z_m := fun C =>
          mul_nonneg (a_cluster_nonneg (lt_of_lt_of_le hβ0 hu.1).le C z_m)
            (hq_lim C.verts u hu).2.1.le
        have hw_v_nn : ∀ C : SpatialCluster d, 0 ≤ w_cluster d v C z_m := fun C =>
          mul_nonneg (a_cluster_nonneg (lt_of_lt_of_le hβ0 hv.1).le C z_m)
            (hq_lim C.verts v hv).2.1.le
        let f_lt : SpatialCluster d → ℝ := fun C =>
          if C.verts.card < k_m then w_cluster d u C z_m else 0
        let f_ge : SpatialCluster d → ℝ := fun C =>
          if k_m ≤ C.verts.card then w_cluster d u C z_m else 0
        have hs_lt : Summable f_lt :=
          Summable.of_nonneg_of_le
            (fun C => by dsimp [f_lt]; split_ifs <;> [exact hw_u_nn C; exact le_rfl])
            (fun C => by dsimp [f_lt]; split_ifs <;> [exact le_rfl; exact hw_u_nn C])
            hhas_u.summable
        have hs_ge : Summable f_ge :=
          Summable.of_nonneg_of_le
            (fun C => by dsimp [f_ge]; split_ifs <;> [exact hw_u_nn C; exact le_rfl])
            (fun C => by dsimp [f_ge]; split_ifs <;> [exact le_rfl; exact hw_u_nn C])
            hhas_u.summable
        have hG_split : G_inf d u z_m = (∑' C, f_lt C) + (∑' C, f_ge C) := by
          rw [← hhas_u.tsum_eq, ← hs_lt.tsum_add hs_ge]
          refine tsum_congr fun C => ?_
          dsimp [f_lt, f_ge]
          by_cases hlt : C.verts.card < k_m
          · have hnge : ¬ k_m ≤ C.verts.card := not_le.mpr hlt
            simp [hlt, hnge]
          · have hge : k_m ≤ C.verts.card := not_lt.mp hlt
            simp [hlt, hge]
        have hlt_bound : (∑' C, f_lt C) ≤
            Real.exp (L * paramDist u v * (t_m + 1)) * G_inf d v z_m := by
          rw [← hhas_v.tsum_eq, ← tsum_mul_left]
          refine hs_lt.tsum_le_tsum (fun C => ?_) (hhas_v.summable.mul_left _)
          dsimp [f_lt]
          by_cases hlt : C.verts.card < k_m
          · rw [ite_eq_left_iff.mpr fun h => (h hlt).elim]
            by_cases h0z : (0 : ZLat d) ∈ C.verts ∧ z_m ∈ C.verts
            · have hc := (hcluster_comp u hu v hv z_m C h0z.1 h0z.2).2
              refine hc.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hw_v_nn C))
              have hcard_le : (C.verts.card : ℝ) ≤ t_m + 1 := by
                have h1 : (C.verts.card : ℝ) ≤ (k_m : ℝ) := by exact_mod_cast hlt.le
                exact h1.trans hkm_up
              exact mul_le_mul_of_nonneg_left hcard_le (mul_nonneg hL_nn hdist_nn)
            · have hw0 : w_cluster d u C z_m = 0 := by
                unfold w_cluster a_cluster
                rw [ite_eq_right_iff.mpr fun h => (h0z h).elim, zero_mul]
              rw [hw0]
              exact mul_nonneg (Real.exp_pos _).le (hw_v_nn C)
          · rw [ite_eq_right_iff.mpr fun h => (hlt h).elim]
            exact mul_nonneg (Real.exp_pos _).le (hw_v_nn C)
        have hge_bound : (∑' C, f_ge C) ≤ Real.exp (-2 * C_Q * (m : ℝ) * l2NormR x) := by
          refine htail_u.trans (Real.exp_le_exp.mpr ?_)
          have h1 : a₀ * t_m ≤ a₀ * (k_m : ℝ) := mul_le_mul_of_nonneg_left hkm_low ha0_pos.le
          have h2 : a₀ * t_m = 2 * C_Q * (m : ℝ) * l2NormR x := by
            dsimp [t_m]
            calc a₀ * (B * (m : ℝ) * l2NormR x) = (a₀ * B) * (m : ℝ) * l2NormR x := by ring
              _ = 2 * C_Q * (m : ℝ) * l2NormR x := by rw [ha0_mul_B]
          linarith
        -- Compare tail term with G_inf d v z_m using hM₀ m hm0
        have hexp_le_Gv : Real.exp (-2 * C_Q * (m : ℝ) * l2NormR x) ≤ G_inf d v z_m := by
          have hv_lt := hM₀ m hm0
          change -(1 / (m : ℝ)) * Real.log (G_inf d v z_m) < 2 * C_Q * l2NormR x at hv_lt
          have hmul := mul_lt_mul_of_pos_left hv_lt hm_pos
          have hsimp : (m : ℝ) * (-(1 / (m : ℝ)) * Real.log (G_inf d v z_m)) =
              -Real.log (G_inf d v z_m) := by
            field_simp [hm_pos.ne']
          rw [hsimp] at hmul
          have hle_log : -2 * C_Q * (m : ℝ) * l2NormR x ≤ Real.log (G_inf d v z_m) := by
            linarith
          have hexp := Real.exp_le_exp.mpr hle_log
          rwa [Real.exp_log (hG_pos v hv z_m)] at hexp
        have hone_le_exp : 1 ≤ Real.exp (L * paramDist u v * (t_m + 1)) :=
          Real.one_le_exp (by positivity)
        have hGu_le : G_inf d u z_m ≤
            2 * Real.exp (L * paramDist u v * (t_m + 1)) * G_inf d v z_m := by
          have hge_bound2 : (∑' C, f_ge C) ≤
              Real.exp (L * paramDist u v * (t_m + 1)) * G_inf d v z_m := by
            calc (∑' C, f_ge C)
                ≤ G_inf d v z_m := hge_bound.trans hexp_le_Gv
              _ = 1 * G_inf d v z_m := (one_mul _).symm
              _ ≤ Real.exp (L * paramDist u v * (t_m + 1)) * G_inf d v z_m :=
                  mul_le_mul_of_nonneg_right hone_le_exp (hG_pos v hv z_m).le
          rw [hG_split]
          linarith [hlt_bound, hge_bound2]
        have hlog_Gu : Real.log (G_inf d u z_m) ≤
            Real.log 2 + L * paramDist u v * (t_m + 1) + Real.log (G_inf d v z_m) := by
          have h1 := Real.log_le_log (hG_pos u hu z_m) hGu_le
          rwa [Real.log_mul (mul_pos (by norm_num) (Real.exp_pos _)).ne' (hG_pos v hv z_m).ne',
            Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
        have hmul_neg :=
          mul_le_mul_of_nonpos_left hlog_Gu (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ)))
        have halg : -(1 / (m : ℝ)) *
            (Real.log 2 + L * paramDist u v * (t_m + 1) + Real.log (G_inf d v z_m)) =
            -(1 / (m : ℝ)) * (Real.log 2 + L * paramDist u v) -
              L * B * paramDist u v * l2NormR x +
              (-(1 / (m : ℝ)) * Real.log (G_inf d v z_m)) := by
          dsimp [t_m]
          field_simp [hm_pos.ne']
          ring
        rw [halg] at hmul_neg
        exact hmul_neg
      have hlim_lhs : Tendsto
          (fun m : ℕ => -(1 / (m : ℝ)) * (Real.log 2 + L * paramDist u v) -
            L * B * paramDist u v * l2NormR x +
            (-(1 / (m : ℝ)) * Real.log (G_inf d v (floorVec m x))))
          atTop (nhds (-(0 : ℝ) * (Real.log 2 + L * paramDist u v) -
            L * B * paramDist u v * l2NormR x + tau d v x)) :=
        ((hinv_tendsto.neg.mul_const _).sub tendsto_const_nhds).add (htau_tendsto v hv x)
      have hle_lim := le_of_tendsto_of_tendsto hlim_lhs (htau_tendsto u hu x)
        (Filter.eventually_atTop.mpr ⟨M₁, hseq_bound⟩)
      linarith
  have hparam_abs : ∀ u ∈ Q, ∀ v ∈ Q, ∀ x : RVec d,
      |tau d u x - tau d v x| ≤ L * B * paramDist u v * l2NormR x := by
    intro u hu v hv x
    have h1 := hparam_one_side v hv u hu x
    have hsymm : paramDist v u = paramDist u v := by unfold paramDist; congr 1; ring
    rw [hsymm] at h1
    have h2 := hparam_one_side u hu v hv x
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  -- Step 5: Spatial Lipschitz bound |tau d v x - tau d v y| ≤ C_Q * l2NormR (x - y)
  have hspace_abs : ∀ v ∈ Q, ∀ x y : RVec d,
      |tau d v x - tau d v y| ≤ C_Q * l2NormR (x - y) := by
    intro v hv x y
    rcases ext.ott_thm12_tau_norm v (hQ_sub_nz v hv) with ⟨_, _, hhom, htri⟩
    have h1 : tau d v x - tau d v y ≤ C_Q * l2NormR (x - y) := by
      have hxy : x = (x - y) + y := (sub_add_cancel x y).symm
      have ht : tau d v x ≤ tau d v (x - y) + tau d v y := by
        conv_lhs => rw [hxy]
        exact htri (x - y) y
      linarith [(htau_bounds v hv (x - y)).2]
    have h2 : tau d v y - tau d v x ≤ C_Q * l2NormR (x - y) := by
      have hyx : y = (y - x) + x := (sub_add_cancel y x).symm
      have ht : tau d v y ≤ tau d v (y - x) + tau d v x := by
        conv_lhs => rw [hyx]
        exact htri (y - x) x
      have hneg_eq : y - x = (-1 : ℝ) • (x - y) := by
        funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsym_tau : tau d v (y - x) = tau d v (x - y) := by
        rw [hneg_eq, hhom (-1) (x - y), abs_neg, abs_one, one_mul]
      rw [hsym_tau] at ht
      linarith [(htau_bounds v hv (x - y)).2]
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  -- Step 6: Joint Lipschitz constant C_lip = max (L * B) C_Q
  let C_lip : ℝ := max (L * B) C_Q
  have hClip_nn : 0 ≤ C_lip := le_trans hCQ_pos.le (le_max_right _ _)
  have hjoint_Q : ∀ u ∈ Q, ∀ v ∈ Q, ∀ x y : RVec d,
      |tau d u x - tau d v y| ≤
        C_lip * (paramDist u v * l2NormR x + l2NormR (x - y)) := by
    intro u hu v hv x y
    have hdist_nn : 0 ≤ paramDist u v := Real.sqrt_nonneg _
    have h1 : |tau d u x - tau d v x| ≤ C_lip * (paramDist u v * l2NormR x) := by
      refine (hparam_abs u hu v hv x).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg hdist_nn (l2NormR_nonneg_local x))
    have h2 : |tau d v x - tau d v y| ≤ C_lip * l2NormR (x - y) :=
      (hspace_abs v hv x y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (l2NormR_nonneg_local (x - y)))
    have hsplit : tau d u x - tau d v y =
        (tau d u x - tau d v x) + (tau d v x - tau d v y) := by ring
    rw [hsplit, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  -- Step 7: Hausdorff convergence of polarBody d u → polarBody d u₀ as u → u₀
  have hpolar_norm : ∀ w ∈ Q, ∀ ξ ∈ polarBody d w, ‖ξ‖ ≤ C_Q := by
    intro w hw ξ hξ
    refine (pi_norm_le_iff_of_nonneg hCQ_pos.le).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    let e_i : RVec d := fun j => if j = i then 1 else 0
    have he_norm : l2NormR e_i = 1 := by
      unfold l2NormR
      have hsum : ∑ j : Fin d, (e_i j) ^ 2 = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [e_i]
        · intro j _ hji; simp [e_i, hji]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hsum, Real.sqrt_one]
    have hdot_pos : dotR ξ e_i = ξ i := by
      unfold dotR
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro j _ hji; simp [e_i, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hdot_neg : dotR ξ (-e_i) = -(ξ i) := by
      unfold dotR
      rw [Finset.sum_eq_single i]
      · simp [e_i]
      · intro j _ hji; simp [e_i, hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hpos_i : ξ i ≤ C_Q := by
      have h1 := hξ e_i
      have h2 := (htau_bounds w hw e_i).2
      rw [hdot_pos] at h1
      rw [he_norm, mul_one] at h2
      exact h1.trans h2
    have hneg_i : -(ξ i) ≤ C_Q := by
      have h1 := hξ (-e_i)
      have h2 := (htau_bounds w hw (-e_i)).2
      rw [hdot_neg] at h1
      rw [l2NormR_neg_local, he_norm, mul_one] at h2
      exact h1.trans h2
    exact abs_le.mpr ⟨by linarith, hpos_i⟩
  have hhaus_bound : ∀ u ∈ Q,
      Metric.hausdorffDist (polarBody d u) (polarBody d u₀) ≤
        (C_Q * C_lip / c_Q) * paramDist u u₀ := by
    intro u hu
    have hdist_nn : 0 ≤ paramDist u u₀ := Real.sqrt_nonneg _
    let δ : ℝ := C_lip * paramDist u u₀ / c_Q
    have hδ_nn : 0 ≤ δ := div_nonneg (mul_nonneg hClip_nn hdist_nn) hcQ_pos.le
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hrhs_eq : (C_Q * C_lip / c_Q) * paramDist u u₀ = C_Q * δ := by
      dsimp [δ]; ring
    rw [hrhs_eq]
    refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg hCQ_pos.le hδ_nn) ?_ ?_
    · -- Every ξ ∈ polarBody d u is within C_Q * δ of (1 + δ)⁻¹ • ξ ∈ polarBody d u₀
      intro ξ hξ
      refine ⟨(1 + δ)⁻¹ • ξ, ?_, ?_⟩
      · intro x
        have hdot : dotR ((1 + δ)⁻¹ • ξ) x = (1 + δ)⁻¹ * dotR ξ x := by
          unfold dotR
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
        rw [hdot]
        have hdiff := hjoint_Q u hu u₀ hu₀_in_Q x x
        rw [sub_self, l2NormR_zero_local, add_zero, ← mul_assoc] at hdiff
        have htau_le : tau d u x ≤ (1 + δ) * tau d u₀ x := by
          have h1 : tau d u x ≤ tau d u₀ x + C_lip * paramDist u u₀ * l2NormR x := by
            linarith [(le_abs_self (tau d u x - tau d u₀ x)).trans hdiff]
          have h2 : C_lip * paramDist u u₀ * l2NormR x = δ * (c_Q * l2NormR x) := by
            dsimp [δ]; field_simp [hcQ_pos.ne']
          have h3 : δ * (c_Q * l2NormR x) ≤ δ * tau d u₀ x :=
            mul_le_mul_of_nonneg_left (htau_bounds u₀ hu₀_in_Q x).1 hδ_nn
          linarith
        calc (1 + δ)⁻¹ * dotR ξ x
            ≤ (1 + δ)⁻¹ * tau d u x := mul_le_mul_of_nonneg_left (hξ x) (inv_nonneg.mpr h1δ_pos.le)
          _ ≤ (1 + δ)⁻¹ * ((1 + δ) * tau d u₀ x) :=
              mul_le_mul_of_nonneg_left htau_le (inv_nonneg.mpr h1δ_pos.le)
          _ = tau d u₀ x := inv_mul_cancel_left₀ h1δ_pos.ne' _
      · have hsub_eq : ξ - (1 + δ)⁻¹ • ξ = (δ / (1 + δ)) • ξ := by
          funext i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [h1δ_pos.ne']
          ring
        rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hδ_nn h1δ_pos.le)]
        have hdiv_le : δ / (1 + δ) ≤ δ :=
          div_le_self hδ_nn (by linarith)
        calc (δ / (1 + δ)) * ‖ξ‖
            ≤ δ * C_Q := mul_le_mul hdiv_le (hpolar_norm u hu ξ hξ) (norm_nonneg ξ) hδ_nn
          _ = C_Q * δ := mul_comm _ _
    · -- Symmetrically, every η ∈ polarBody d u₀ is within C_Q * δ of (1 + δ)⁻¹ • η ∈ polarBody d u
      intro η hη
      refine ⟨(1 + δ)⁻¹ • η, ?_, ?_⟩
      · intro x
        have hdot : dotR ((1 + δ)⁻¹ • η) x = (1 + δ)⁻¹ * dotR η x := by
          unfold dotR
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply]; ring
        rw [hdot]
        have hdiff := hjoint_Q u₀ hu₀_in_Q u hu x x
        have hsymm : paramDist u₀ u = paramDist u u₀ := by unfold paramDist; congr 1; ring
        rw [sub_self, l2NormR_zero_local, add_zero, hsymm, ← mul_assoc] at hdiff
        have htau_le : tau d u₀ x ≤ (1 + δ) * tau d u x := by
          have h1 : tau d u₀ x ≤ tau d u x + C_lip * paramDist u u₀ * l2NormR x := by
            linarith [(le_abs_self (tau d u₀ x - tau d u x)).trans hdiff]
          have h2 : C_lip * paramDist u u₀ * l2NormR x = δ * (c_Q * l2NormR x) := by
            dsimp [δ]; field_simp [hcQ_pos.ne']
          have h3 : δ * (c_Q * l2NormR x) ≤ δ * tau d u x :=
            mul_le_mul_of_nonneg_left (htau_bounds u hu x).1 hδ_nn
          linarith
        calc (1 + δ)⁻¹ * dotR η x
            ≤ (1 + δ)⁻¹ * tau d u₀ x := mul_le_mul_of_nonneg_left (hη x) (inv_nonneg.mpr h1δ_pos.le)
          _ ≤ (1 + δ)⁻¹ * ((1 + δ) * tau d u x) :=
              mul_le_mul_of_nonneg_left htau_le (inv_nonneg.mpr h1δ_pos.le)
          _ = tau d u x := inv_mul_cancel_left₀ h1δ_pos.ne' _
      · have hsub_eq : η - (1 + δ)⁻¹ • η = (δ / (1 + δ)) • η := by
          funext i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [h1δ_pos.ne']
          ring
        rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hδ_nn h1δ_pos.le)]
        have hdiv_le : δ / (1 + δ) ≤ δ :=
          div_le_self hδ_nn (by linarith)
        calc (δ / (1 + δ)) * ‖η‖
            ≤ δ * C_Q := mul_le_mul hdiv_le (hpolar_norm u₀ hu₀_in_Q η hη) (norm_nonneg η) hδ_nn
          _ = C_Q * δ := mul_comm _ _
  have hcont_dist : Continuous (fun u : ℝ × ℝ => paramDist u u₀) := by
    unfold paramDist
    exact Real.continuous_sqrt.comp
      (((continuous_fst.sub continuous_const).pow 2).add
       ((continuous_snd.sub continuous_const).pow 2))
  have htend_dist : Tendsto (fun u : ℝ × ℝ => paramDist u u₀) (nhds u₀) (nhds 0) := by
    have h0 : paramDist u₀ u₀ = 0 := by unfold paramDist; simp
    simpa [h0] using hcont_dist.tendsto u₀
  have hev_in_Q : ∀ᶠ u : ℝ × ℝ in nhds u₀, u ∈ Q :=
    (htend_dist.eventually (gt_mem_nhds hr_pos)).mono fun u hu => hball_sub_Q u hu
  have htend_haus : Tendsto
      (fun u : ℝ × ℝ => Metric.hausdorffDist (polarBody d u) (polarBody d u₀))
      (nhds u₀) (nhds 0) := by
    have htend_upper : Tendsto
        (fun u : ℝ × ℝ => (C_Q * C_lip / c_Q) * paramDist u u₀)
        (nhds u₀) (nhds 0) := by
      simpa using htend_dist.const_mul (C_Q * C_lip / c_Q)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds htend_upper
      (Filter.Eventually.of_forall fun _ => Metric.hausdorffDist_nonneg)
      (hev_in_Q.mono fun u hu => hhaus_bound u hu)
  refine ⟨r, C_lip, hr_pos, hClip_nn, ?_, ?_, htend_haus⟩
  · intro u _ v _ hu_lt hv_lt x y
    exact hjoint_Q u (hball_sub_Q u hu_lt) v (hball_sub_Q v hv_lt) x y
  · intro u _ hu_lt s hs
    have hs_norm : l2NormR s = 1 := by
      unfold l2NormR
      rw [hs, Real.sqrt_one]
    have h := hjoint_Q u (hball_sub_Q u hu_lt) u₀ hu₀_in_Q s s
    rw [hs_norm, mul_one, sub_self, l2NormR_zero_local, add_zero] at h
    exact h

/-- **Lemma 3.3 (`oz:cont`, Local Lipschitz continuity of `(u, x) ↦ τ_u(x)` and Hausdorff
convergence of `W_u`).** -/
theorem lemma_3_3_tau_locally_lipschitz {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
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
        (nhds u₀) (nhds 0) := by
  rcases lt_or_gt_of_ne hu₀.2 with hh_neg | hh_pos
  · -- Negative external field u₀.2 < 0: reduce to negField u₀ ∈ posFieldDomain via spin-flip symmetry
    have hu₀_neg_pos : negField u₀ ∈ posFieldDomain := ⟨hu₀.1, neg_pos.mpr hh_neg⟩
    obtain ⟨r, C_lip, hr_pos, hClip_nn, hjoint, hsphere, hhaus⟩ :=
      lemma_3_3_posField hd ext hu₀_neg_pos
    have hnz_neg : ∀ w : ℝ × ℝ, w ∈ nonzeroFieldDomain → negField w ∈ nonzeroFieldDomain :=
      fun w hw => ⟨hw.1, neg_ne_zero.mpr hw.2⟩
    refine ⟨r, C_lip, hr_pos, hClip_nn, ?_, ?_, ?_⟩
    · intro u hu v hv hu_r hv_r x y
      have h := hjoint (negField u) (hnz_neg u hu) (negField v) (hnz_neg v hv)
        (by rwa [paramDist_negField]) (by rwa [paramDist_negField]) x y
      simpa only [tau_negField, paramDist_negField] using h
    · intro u hu hu_r s hs
      have h := hsphere (negField u) (hnz_neg u hu) (by rwa [paramDist_negField]) s hs
      simpa only [tau_negField, paramDist_negField] using h
    · have hcont_neg : Continuous negField :=
        continuous_fst.prodMk continuous_snd.neg
      have hcomp := hhaus.comp (hcont_neg.tendsto u₀)
      simpa only [Function.comp_def, polarBody_negField] using hcomp
  · -- Positive external field u₀.2 > 0
    exact lemma_3_3_posField hd ext ⟨hu₀.1, hh_pos⟩

end IsingAnalyticMass
