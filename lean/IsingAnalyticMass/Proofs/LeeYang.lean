-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Lemma 2.2 (`lee:zeros`): Complex-Coupling Lee–Yang Theorem via Asano Contraction

For any finite simple graph `G` with maximum degree at most `2 * d`, any `0 < r < 1`, and
complex edge fugacities `A_e` with `‖A_e‖ < 1` and `|Im A_e| ≤ (1/4)(1 - ‖A_e‖²)(1 - r²)`,
the multiaffine partition polynomial `P(z) = ∑_{X ⊆ V} (∏_{e ∈ ∂X} A_e)(∏_{x ∈ X} z_x)`
is nonzero whenever `‖z_x‖ < r^{2d}` for all vertices `x`.

We prove this cleanly by edge-by-edge Asano contraction on `E : Finset (Sym2 V)`.
-/

namespace IsingAnalyticMass

open Complex ProbabilityTheory
open scoped BigOperators

/-! ### Part 1: One-edge zero-free lemma and Asano contraction -/

private lemma one_edge_ne_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {A z₁ z₂ : ℂ} (hA1 : ‖A‖ < 1)
    (hAim : |A.im| ≤ (1 / 4 : ℝ) * (1 - ‖A‖ ^ 2) * (1 - r ^ 2))
    (hz₁ : ‖z₁‖ < r) (hz₂ : ‖z₂‖ < r) :
    1 + A * (z₁ + z₂) + z₁ * z₂ ≠ 0 := by
  have h1Az₁_ne : 1 + A * z₁ ≠ 0 := by
    intro h
    have h1 : ‖A * z₁‖ = 1 := by
      have : A * z₁ = -1 := eq_neg_of_add_eq_zero_right h
      rw [this, norm_neg, norm_one]
    have h2 : ‖A * z₁‖ < 1 := by
      rw [norm_mul]
      have hz₁1 : ‖z₁‖ < 1 := lt_trans hz₁ hr1
      nlinarith [norm_nonneg A, norm_nonneg z₁]
    linarith
  have hnorm_ge : ‖A + z₁‖ ≤ ‖1 + A * z₁‖ := by
    have hdiff : ‖1 + A * z₁‖ ^ 2 - ‖A + z₁‖ ^ 2 =
        (1 - ‖A‖ ^ 2) * (1 - ‖z₁‖ ^ 2) - 4 * A.im * z₁.im := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.one_re, Complex.one_im]
      ring
    have hz₁_im : |z₁.im| ≤ 1 := by
      have h1 : |z₁.im| ≤ ‖z₁‖ := Complex.abs_im_le_norm z₁
      linarith
    have h4im : 4 * A.im * z₁.im ≤ 4 * |A.im| := by
      have h1 : A.im * z₁.im ≤ |A.im| * |z₁.im| := by
        calc A.im * z₁.im ≤ |A.im * z₁.im| := le_abs_self _
          _ = |A.im| * |z₁.im| := abs_mul _ _
      nlinarith [abs_nonneg A.im]
    have h1A_pos : 0 < 1 - ‖A‖ ^ 2 := by nlinarith [norm_nonneg A]
    have h1z_ge : 1 - r ^ 2 ≤ 1 - ‖z₁‖ ^ 2 := by nlinarith [norm_nonneg z₁]
    have hprod : (1 - ‖A‖ ^ 2) * (1 - r ^ 2) ≤ (1 - ‖A‖ ^ 2) * (1 - ‖z₁‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h1z_ge h1A_pos.le
    have hsq : ‖A + z₁‖ ^ 2 ≤ ‖1 + A * z₁‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (A + z₁), norm_nonneg (1 + A * z₁)]
  intro h0
  have heq : (A + z₁) * z₂ = -(1 + A * z₁) := by linear_combination h0
  have hnorm_eq : ‖A + z₁‖ * ‖z₂‖ = ‖1 + A * z₁‖ := by
    rw [← norm_mul, heq, norm_neg]
  have h1Az₁_pos : 0 < ‖1 + A * z₁‖ := norm_pos_iff.mpr h1Az₁_ne
  have hAz₁_pos : 0 < ‖A + z₁‖ := by
    by_contra h
    push_neg at h
    have hz : ‖A + z₁‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [hz, zero_mul] at hnorm_eq
    linarith
  have hz₂_ge : 1 ≤ ‖z₂‖ := by nlinarith
  linarith

private lemma asano_contract_2 {c₀ c₁ c₂ c₁₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : ∀ z₁ z₂ : ℂ, ‖z₁‖ < r₁ → ‖z₂‖ < r₂ →
      c₀ + c₁ * z₁ + c₂ * z₂ + c₁₂ * z₁ * z₂ ≠ 0) :
    ∀ z : ℂ, ‖z‖ < r₁ * r₂ → c₀ + c₁₂ * z ≠ 0 := by
  have hc₀ : c₀ ≠ 0 := by
    have h0 := h 0 0 (by simpa using hr₁) (by simpa using hr₂)
    simpa using h0
  intro z hz
  by_cases hc₁₂ : c₁₂ = 0
  · simp [hc₁₂, hc₀]
  by_cases hz0 : z = 0
  · simp [hz0, hc₀]
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hprod_pos : 0 < r₁ * r₂ := mul_pos hr₁ hr₂
  set t : ℝ := Real.sqrt (‖z‖ / (r₁ * r₂))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hznorm_pos hprod_pos)
  have ht_lt : t < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (div_nonneg hznorm_pos.le hprod_pos.le) ((div_lt_one hprod_pos).mpr hz)
  set ρ₁ : ℝ := t * r₁
  set ρ₂ : ℝ := t * r₂
  have hρ₁_pos : 0 < ρ₁ := mul_pos ht_pos hr₁
  have hρ₂_pos : 0 < ρ₂ := mul_pos ht_pos hr₂
  have hρ₁_lt : ρ₁ < r₁ := by nlinarith
  have hρ₂_lt : ρ₂ < r₂ := by nlinarith
  have hρ_prod : ρ₁ * ρ₂ = ‖z‖ := by
    have ht_sq : t ^ 2 = ‖z‖ / (r₁ * r₂) :=
      Real.sq_sqrt (div_nonneg hznorm_pos.le hprod_pos.le)
    calc ρ₁ * ρ₂ = t ^ 2 * (r₁ * r₂) := by dsimp [ρ₁, ρ₂]; ring
      _ = (‖z‖ / (r₁ * r₂)) * (r₁ * r₂) := by rw [ht_sq]
      _ = ‖z‖ := div_mul_cancel₀ _ hprod_pos.ne'
  set a : ℂ := c₁₂ * (ρ₁ : ℂ) * (ρ₂ : ℂ)
  set b : ℂ := c₁ * (ρ₁ : ℂ) + c₂ * (ρ₂ : ℂ)
  have ha_ne : a ≠ 0 := by
    dsimp [a]
    exact mul_ne_zero (mul_ne_zero hc₁₂ (Complex.ofReal_ne_zero.mpr hρ₁_pos.ne'))
      (Complex.ofReal_ne_zero.mpr hρ₂_pos.ne')
  have hQ_ne : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a * ζ ^ 2 + b * ζ + c₀ ≠ 0 := by
    intro ζ hζ
    have h1 : ‖(ρ₁ : ℂ) * ζ‖ < r₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₁_pos]
      nlinarith
    have h2 : ‖(ρ₂ : ℂ) * ζ‖ < r₂ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₂_pos]
      nlinarith
    have hne := h ((ρ₁ : ℂ) * ζ) ((ρ₂ : ℂ) * ζ) h1 h2
    have heq : a * ζ ^ 2 + b * ζ + c₀ =
        c₀ + c₁ * ((ρ₁ : ℂ) * ζ) + c₂ * ((ρ₂ : ℂ) * ζ) + c₁₂ * ((ρ₁ : ℂ) * ζ) * ((ρ₂ : ℂ) * ζ) := by
      dsimp [a, b]; ring
    rw [heq]
    exact hne
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c₀) (by norm_num : 0 < 2)
  set α : ℂ := (-b + δ) / (2 * a)
  set β : ℂ := (-b - δ) / (2 * a)
  have h2a_ne : (2 : ℂ) * a ≠ 0 := mul_ne_zero (by norm_num) ha_ne
  have hα_root : a * α ^ 2 + b * α + c₀ = 0 := by
    dsimp [α]; field_simp [h2a_ne]; linear_combination hδ
  have hβ_root : a * β ^ 2 + b * β + c₀ = 0 := by
    dsimp [β]; field_simp [h2a_ne]; linear_combination hδ
  have hα_gt : 1 < ‖α‖ := by
    by_contra hle; push_neg at hle; exact hQ_ne α hle hα_root
  have hβ_gt : 1 < ‖β‖ := by
    by_contra hle; push_neg at hle; exact hQ_ne β hle hβ_root
  have hvieta : α * β = c₀ / a := by
    dsimp [α, β]; field_simp [h2a_ne]; linear_combination -hδ
  have hprod_gt : 1 < ‖c₀ / a‖ := by
    rw [← hvieta, norm_mul]
    nlinarith
  have ha_norm : ‖a‖ = ‖c₁₂ * z‖ := by
    dsimp [a]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ₁_pos, abs_of_pos hρ₂_pos,
      mul_assoc, hρ_prod, norm_mul]
  rw [norm_div, ha_norm, one_lt_div (norm_pos_iff.mpr (mul_ne_zero hc₁₂ hz0))] at hprod_gt
  intro hsum0
  have heq : c₁₂ * z = -c₀ := eq_neg_of_add_eq_zero_right hsum0
  have hne : ‖c₁₂ * z‖ = ‖c₀‖ := by rw [heq, norm_neg]
  linarith

/-! ### Part 2: Edge-by-edge Asano contraction on finite edge sets -/

private def edgePoly {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (A : Sym2 V → ℂ) (z : V → ℂ) : ℂ :=
  ∑ X ∈ (Finset.univ : Finset V).powerset,
    (∏ e ∈ E.filter (fun e => (e.toFinset ∩ X).card = 1), A e) * (∏ x ∈ X, z x)

private def edgeDeg {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (x : V) : ℕ :=
  (E.filter (fun e => x ∈ e)).card

private lemma edgePoly_empty {V : Type*} [Fintype V] [DecidableEq V]
    (A : Sym2 V → ℂ) (z : V → ℂ) :
    edgePoly (∅ : Finset (Sym2 V)) A z = ∏ x : V, (1 + z x) := by
  unfold edgePoly
  simp only [Finset.filter_empty, Finset.prod_empty, one_mul]
  rw [Finset.prod_one_add]

private lemma edgePoly_split_two {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (A : Sym2 V → ℂ) (z : V → ℂ) {u v : V} (huv : u ≠ v) :
    let base : Finset V := Finset.univ.erase u |>.erase v
    let coeff (bu bv : Bool) : ℂ :=
      ∑ Y ∈ base.powerset,
        let X := (if bu then insert u else id) ((if bv then insert v else id) Y)
        (∏ e ∈ E.filter (fun e => (e.toFinset ∩ X).card = 1), A e) * (∏ x ∈ Y, z x)
    ∀ w_u w_v : ℂ,
      edgePoly E A (Function.update (Function.update z u w_u) v w_v) =
        coeff false false + coeff true false * w_u + coeff false true * w_v +
          coeff true true * w_u * w_v := by
  intro base coeff w_u w_v
  unfold edgePoly
  let f : Finset V → ℂ := fun X =>
    (∏ e ∈ E.filter (fun e => (e.toFinset ∩ X).card = 1), A e) *
      (∏ x ∈ X, Function.update (Function.update z u w_u) v w_v x)
  have hsplit_u : ∑ X ∈ (Finset.univ : Finset V).powerset, f X =
      (∑ X ∈ (Finset.univ.erase u).powerset, f X) +
      (∑ X ∈ (Finset.univ.erase u).powerset, f (insert u X)) := by
    have h1 : (Finset.univ : Finset V) = insert u (Finset.univ.erase u) :=
      (Finset.insert_erase (Finset.mem_univ u)).symm
    conv_lhs => rw [h1, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun X hX hX' => by
        rw [Finset.mem_image] at hX'
        rcases hX' with ⟨Y, _, rfl⟩
        have := Finset.mem_powerset.mp hX (Finset.mem_insert_self u Y)
        exact Finset.notMem_erase u _ this)]
    rw [Finset.sum_image (fun Y₁ hY₁ Y₂ hY₂ h => by
      have h1' : u ∉ Y₁ := fun hu => Finset.notMem_erase u _ (Finset.mem_powerset.mp hY₁ hu)
      have h2' : u ∉ Y₂ := fun hu => Finset.notMem_erase u _ (Finset.mem_powerset.mp hY₂ hu)
      have := congrArg (fun S => S.erase u) h
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this)]
  have hsplit_v : ∀ g : Finset V → ℂ,
      ∑ X ∈ (Finset.univ.erase u).powerset, g X =
        (∑ Y ∈ base.powerset, g Y) + (∑ Y ∈ base.powerset, g (insert v Y)) := by
    intro g
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    have h1 : Finset.univ.erase u = insert v base := (Finset.insert_erase hv_mem).symm
    conv_lhs => rw [h1, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun X hX hX' => by
        rw [Finset.mem_image] at hX'
        rcases hX' with ⟨Y, _, rfl⟩
        have := Finset.mem_powerset.mp hX (Finset.mem_insert_self v Y)
        exact Finset.notMem_erase v _ this)]
    rw [Finset.sum_image (fun Y₁ hY₁ Y₂ hY₂ h => by
      have h1' : v ∉ Y₁ := fun hv => Finset.notMem_erase v _ (Finset.mem_powerset.mp hY₁ hv)
      have h2' : v ∉ Y₂ := fun hv => Finset.notMem_erase v _ (Finset.mem_powerset.mp hY₂ hv)
      have := congrArg (fun S => S.erase v) h
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this)]
  change ∑ X ∈ (Finset.univ : Finset V).powerset, f X = _
  rw [hsplit_u, hsplit_v f, hsplit_v (fun X => f (insert u X))]
  have hY_prod : ∀ Y ∈ base.powerset,
      ∏ x ∈ Y, Function.update (Function.update z u w_u) v w_v x = ∏ x ∈ Y, z x := by
    intro Y hY
    refine Finset.prod_congr rfl fun x hx => ?_
    have hxb := Finset.mem_powerset.mp hY hx
    have hxv : x ≠ v := (Finset.mem_erase.mp hxb).1
    have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hxb).2).1
    simp [Function.update_of_ne hxv, Function.update_of_ne hxu]
  have hY_not_u : ∀ Y ∈ base.powerset, u ∉ Y := fun Y hY hu =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hY hu)).2).1 rfl
  have hY_not_v : ∀ Y ∈ base.powerset, v ∉ Y := fun Y hY hv =>
    (Finset.mem_erase.mp (Finset.mem_powerset.mp hY hv)).1 rfl
  have hff : ∑ Y ∈ base.powerset, f Y = coeff false false := by
    refine Finset.sum_congr rfl fun Y hY => ?_
    simp [f, coeff, hY_prod Y hY]
  have htf : ∑ Y ∈ base.powerset, f (insert u Y) = coeff true false * w_u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp [f, coeff]
    rw [Finset.prod_insert (hY_not_u Y hY), Function.update_of_ne huv,
      Function.update_self, hY_prod Y hY]
    ring
  have hft : ∑ Y ∈ base.powerset, f (insert v Y) = coeff false true * w_v := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp [f, coeff]
    rw [Finset.prod_insert (hY_not_v Y hY), Function.update_self, hY_prod Y hY]
    ring
  have htt : ∑ Y ∈ base.powerset, f (insert u (insert v Y)) = coeff true true * w_u * w_v := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp [f, coeff]
    have hu_not_iv : u ∉ insert v Y := by
      simp [huv, hY_not_u Y hY]
    rw [Finset.prod_insert hu_not_iv, Finset.prod_insert (hY_not_v Y hY),
      Function.update_of_ne huv, Function.update_self, Function.update_self, hY_prod Y hY]
    ring
  rw [hff, htf, hft, htt]
  ring

private lemma card_inter_edge_pair {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v)
    (X : Finset V) :
    ((s(u, v) : Sym2 V).toFinset ∩ X).card = 1 ↔ (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X) := by
  have hto : (s(u, v) : Sym2 V).toFinset = {u, v} := by
    ext x; simp [Sym2.mem_toFinset]
  rw [hto]
  by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
  · have h : ({u, v} : Finset V) ∩ X = {u, v} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun hx => ⟨hx, by rcases hx with rfl | rfl <;> assumption⟩⟩
    rw [h, Finset.card_pair huv]
    simp [hu, hv]
  · have h : ({u, v} : Finset V) ∩ X = {u} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact absurd hx hv
      · rintro rfl; exact ⟨Or.inl rfl, hu⟩
    rw [h, Finset.card_singleton]
    simp [hu, hv]
  · have h : ({u, v} : Finset V) ∩ X = {v} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · exact absurd hx hu
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hv⟩
    rw [h, Finset.card_singleton]
    simp [hu, hv]
  · have h : ({u, v} : Finset V) ∩ X = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [h, Finset.card_empty]
    simp [hu, hv]

private lemma edgePoly_ne_zero_of_edge_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (A : Sym2 V → ℂ) :
    ∀ (E : Finset (Sym2 V)),
      (∀ e ∈ E, ¬ e.IsDiag) →
      (∀ e ∈ E, ‖A e‖ < 1) →
      (∀ e ∈ E, |(A e).im| ≤ (1 / 4 : ℝ) * (1 - ‖A e‖ ^ 2) * (1 - r ^ 2)) →
      ∀ (z : V → ℂ), (∀ x : V, ‖z x‖ < r ^ edgeDeg E x) →
        edgePoly E A z ≠ 0 := by
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro _ _ _ z hz
    rw [edgePoly_empty]
    refine Finset.prod_ne_zero_iff.mpr fun x _ => ?_
    have hzx : ‖z x‖ < 1 := by simpa [edgeDeg] using hz x
    intro h0
    have heq : z x = -1 := eq_neg_of_add_eq_zero_right h0
    have : ‖z x‖ = 1 := by rw [heq, norm_neg, norm_one]
    linarith
  | @insert e E he_not ih =>
    intro hdiag hA1 hAim z hz
    have hdiag_e : ¬ e.IsDiag := hdiag e (Finset.mem_insert_self e E)
    have hdiag_E : ∀ e' ∈ E, ¬ e'.IsDiag := fun e' he' => hdiag e' (Finset.mem_insert_of_mem he')
    have hA1_e : ‖A e‖ < 1 := hA1 e (Finset.mem_insert_self e E)
    have hA1_E : ∀ e' ∈ E, ‖A e'‖ < 1 := fun e' he' => hA1 e' (Finset.mem_insert_of_mem he')
    have hAim_e : |(A e).im| ≤ (1 / 4 : ℝ) * (1 - ‖A e‖ ^ 2) * (1 - r ^ 2) :=
      hAim e (Finset.mem_insert_self e E)
    have hAim_E : ∀ e' ∈ E, |(A e').im| ≤ (1 / 4 : ℝ) * (1 - ‖A e'‖ ^ 2) * (1 - r ^ 2) :=
      fun e' he' => hAim e' (Finset.mem_insert_of_mem he')
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hdiag_e (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
      have hdeg_u : edgeDeg (insert s(u, v) E) u = edgeDeg E u + 1 := by
        unfold edgeDeg
        rw [Finset.filter_insert, if_pos (Sym2.mem_mk_left u v),
          Finset.card_insert_of_notMem (fun h => he_not (Finset.mem_filter.mp h).1)]
      have hdeg_v : edgeDeg (insert s(u, v) E) v = edgeDeg E v + 1 := by
        unfold edgeDeg
        rw [Finset.filter_insert, if_pos (Sym2.mem_mk_right u v),
          Finset.card_insert_of_notMem (fun h => he_not (Finset.mem_filter.mp h).1)]
      have hdeg_other : ∀ x : V, x ≠ u → x ≠ v → edgeDeg (insert s(u, v) E) x = edgeDeg E x := by
        intro x hxu hxv
        unfold edgeDeg
        rw [Finset.filter_insert, if_neg (by simp [Sym2.mem_iff, hxu, hxv])]
      let base : Finset V := (Finset.univ.erase u).erase v
      let coeff (bu bv : Bool) : ℂ :=
        ∑ Y ∈ base.powerset,
          let X := (if bu then insert u else id) ((if bv then insert v else id) Y)
          (∏ e' ∈ E.filter (fun e' => (e'.toFinset ∩ X).card = 1), A e') * (∏ x ∈ Y, z x)
      -- Step 1: For fixed w_v, t_v, contract (w_u, t_u) -> z u
      have hstep1 : ∀ w_v t_v : ℂ, ‖w_v‖ < r ^ edgeDeg E v → ‖t_v‖ < r →
          ((coeff false false + coeff false true * w_v) * (1 + A s(u, v) * t_v)) +
            ((coeff true false + coeff true true * w_v) * (A s(u, v) + t_v)) * z u ≠ 0 := by
        intro w_v t_v hw_v ht_v
        have hcontr := asano_contract_2 (r₁ := r ^ edgeDeg E u) (r₂ := r)
          (pow_pos hr0 _) hr0
          (c₀ := (coeff false false + coeff false true * w_v) * (1 + A s(u, v) * t_v))
          (c₁ := (coeff true false + coeff true true * w_v) * (1 + A s(u, v) * t_v))
          (c₂ := (coeff false false + coeff false true * w_v) * (A s(u, v) + t_v))
          (c₁₂ := (coeff true false + coeff true true * w_v) * (A s(u, v) + t_v))
          (fun w_u t_u hw_u ht_u => by
            have hfac : (coeff false false + coeff false true * w_v) * (1 + A s(u, v) * t_v) +
                (coeff true false + coeff true true * w_v) * (1 + A s(u, v) * t_v) * w_u +
                (coeff false false + coeff false true * w_v) * (A s(u, v) + t_v) * t_u +
                (coeff true false + coeff true true * w_v) * (A s(u, v) + t_v) * w_u * t_u =
                (coeff false false + coeff true false * w_u + coeff false true * w_v +
                  coeff true true * w_u * w_v) * (1 + A s(u, v) * (t_u + t_v) + t_u * t_v) := by
              ring
            rw [hfac]
            apply mul_ne_zero
            · rw [← edgePoly_split_two E A z huv w_u w_v]
              apply ih hdiag_E hA1_E hAim_E
              intro x
              by_cases hxv : x = v
              · subst hxv; simpa [Function.update_self] using hw_v
              · by_cases hxu : x = u
                · subst hxu; simpa [Function.update_of_ne hxv, Function.update_self] using hw_u
                · rw [Function.update_of_ne hxv, Function.update_of_ne hxu]
                  simpa [hdeg_other x hxu hxv] using hz x
            · exact one_edge_ne_zero hr0 hr1 hA1_e hAim_e ht_u ht_v)
        have hzu : ‖z u‖ < r ^ edgeDeg E u * r := by
          have := hz u
          rw [hdeg_u, pow_succ] at this
          exact this
        exact hcontr (z u) hzu
      -- Step 2: Contract (w_v, t_v) -> z v
      have hstep2 := asano_contract_2 (r₁ := r ^ edgeDeg E v) (r₂ := r)
        (pow_pos hr0 _) hr0
        (c₀ := coeff false false + coeff true false * A s(u, v) * z u)
        (c₁ := coeff false true + coeff true true * A s(u, v) * z u)
        (c₂ := coeff false false * A s(u, v) + coeff true false * z u)
        (c₁₂ := coeff false true * A s(u, v) + coeff true true * z u)
        (fun w_v t_v hw_v ht_v => by
          have heq : coeff false false + coeff true false * A s(u, v) * z u +
              (coeff false true + coeff true true * A s(u, v) * z u) * w_v +
              (coeff false false * A s(u, v) + coeff true false * z u) * t_v +
              (coeff false true * A s(u, v) + coeff true true * z u) * w_v * t_v =
              ((coeff false false + coeff false true * w_v) * (1 + A s(u, v) * t_v)) +
                ((coeff true false + coeff true true * w_v) * (A s(u, v) + t_v)) * z u := by
            ring
          rw [heq]
          exact hstep1 w_v t_v hw_v ht_v)
      have hzv : ‖z v‖ < r ^ edgeDeg E v * r := by
        have := hz v
        rw [hdeg_v, pow_succ] at this
        exact this
      have hres := hstep2 (z v) hzv
      -- Identify the contracted expression with edgePoly (insert s(u, v) E) A z
      have hident : edgePoly (insert s(u, v) E) A z =
          (coeff false false + coeff true false * A s(u, v) * z u) +
            (coeff false true * A s(u, v) + coeff true true * z u) * z v := by
        have hupd : Function.update (Function.update z u (z u)) v (z v) = z := by
          funext x
          by_cases hxv : x = v
          · subst hxv; simp
          · by_cases hxu : x = u
            · subst hxu; simp [hxv]
            · simp [hxv, hxu]
        have hsp := edgePoly_split_two (insert s(u, v) E) A z huv (z u) (z v)
        rw [hupd] at hsp
        rw [hsp]
        have hnot_u : ∀ Y ∈ base.powerset, u ∉ Y := fun Y hY hu =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hY hu)).2).1 rfl
        have hnot_v : ∀ Y ∈ base.powerset, v ∉ Y := fun Y hY hv =>
          (Finset.mem_erase.mp (Finset.mem_powerset.mp hY hv)).1 rfl
        have hprod_filt : ∀ X : Finset V,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ X).card = 1), A e') =
            (if (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X) then A s(u, v) else 1) *
              (∏ e' ∈ E.filter (fun e' => (e'.toFinset ∩ X).card = 1), A e') := by
          intro X
          rw [Finset.filter_insert]
          by_cases hcond : ((s(u, v) : Sym2 V).toFinset ∩ X).card = 1
          · rw [if_pos hcond, Finset.prod_insert (fun h => he_not (Finset.mem_filter.mp h).1),
              if_pos ((card_inter_edge_pair huv X).mp hcond)]
          · rw [if_neg hcond, if_neg (fun h => hcond ((card_inter_edge_pair huv X).mpr h)), one_mul]
        have hff : (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ Y).card = 1), A e') *
              ∏ x ∈ Y, z x) = coeff false false := by
          refine Finset.sum_congr rfl fun Y hY => ?_
          rw [hprod_filt Y, if_neg (by simp [hnot_u Y hY, hnot_v Y hY]), one_mul]
          rfl
        have htf : (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ insert u Y).card = 1), A e') *
              ∏ x ∈ Y, z x) = coeff true false * A s(u, v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Y hY => ?_
          have hv' : v ∉ insert u Y := by simp [huv.symm, hnot_v Y hY]
          rw [hprod_filt (insert u Y), if_pos (Or.inl ⟨Finset.mem_insert_self u Y, hv'⟩)]
          dsimp [coeff]; ring
        have hft : (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ insert v Y).card = 1), A e') *
              ∏ x ∈ Y, z x) = coeff false true * A s(u, v) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Y hY => ?_
          have hu' : u ∉ insert v Y := by simp [huv, hnot_u Y hY]
          rw [hprod_filt (insert v Y), if_pos (Or.inr ⟨hu', Finset.mem_insert_self v Y⟩)]
          dsimp [coeff]; ring
        have htt : (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter
              (fun e' => (e'.toFinset ∩ insert u (insert v Y)).card = 1), A e') *
              ∏ x ∈ Y, z x) = coeff true true := by
          refine Finset.sum_congr rfl fun Y hY => ?_
          have hu' : u ∈ insert u (insert v Y) := Finset.mem_insert_self _ _
          have hv' : v ∈ insert u (insert v Y) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          rw [hprod_filt (insert u (insert v Y)), if_neg (by simp [hu', hv']), one_mul]
          rfl
        change (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ Y).card = 1), A e') *
              ∏ x ∈ Y, z x) +
          (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ insert u Y).card = 1), A e') *
              ∏ x ∈ Y, z x) * z u +
          (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter (fun e' => (e'.toFinset ∩ insert v Y).card = 1), A e') *
              ∏ x ∈ Y, z x) * z v +
          (∑ Y ∈ base.powerset,
            (∏ e' ∈ (insert s(u, v) E).filter
              (fun e' => (e'.toFinset ∩ insert u (insert v Y)).card = 1), A e') *
              ∏ x ∈ Y, z x) * z u * z v = _
        rw [hff, htf, hft, htt]
        ring
      rw [hident]
      exact hres

/-- **Lemma 2.2 (`lee:zeros`, Complex-coupling Lee–Yang theorem).** -/
theorem lemma_2_2_lee_yang_zeros {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hdeg : ∀ x : V, G.degree x ≤ 2 * d)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (A : Sym2 V → ℂ)
    (hA1 : ∀ e ∈ G.edgeFinset, ‖A e‖ < 1)
    (hAim : ∀ e ∈ G.edgeFinset, |(A e).im| ≤ (1 / 4 : ℝ) * (1 - ‖A e‖ ^ 2) * (1 - r ^ 2))
    (z : V → ℂ) (hz : ∀ x : V, ‖z x‖ < r ^ (2 * d)) :
    leeYangPoly G A z ≠ 0 := by
  change edgePoly G.edgeFinset A z ≠ 0
  apply edgePoly_ne_zero_of_edge_bounds hr0 hr1 A G.edgeFinset
  · intro e he
    exact G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)
  · exact hA1
  · exact hAim
  · intro x
    have hdeg_eq : edgeDeg G.edgeFinset x = G.degree x := by
      unfold edgeDeg
      rw [← G.card_incidenceFinset_eq_degree]
      congr 1
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset,
        SimpleGraph.incidenceSet, Set.mem_ofPred_eq]
    rw [hdeg_eq]
    have hpow_le : r ^ (2 * d) ≤ r ^ G.degree x :=
      pow_le_pow_of_le_one hr0.le hr1.le (hdeg x)
    exact lt_of_lt_of_le (hz x) hpow_le

/-- Equation (2.1): partition function factorization `Z = exp(∑ β_e + ∑ h_x) * P(z)`. -/
theorem complexPartition_eq_exp_mul_leeYangPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : Sym2 V → ℂ) (h : V → ℂ) :
    complexPartition G β h =
      Complex.exp ((∑ e ∈ G.edgeFinset, β e) + ∑ x : V, h x) *
        leeYangPoly G (fun e => Complex.exp (-2 * β e)) (fun x => Complex.exp (-2 * h x)) := by
  unfold complexPartition leeYangPoly
  rw [Finset.mul_sum]
  let toSet : (V → Bool) → Finset V := fun σ => Finset.univ.filter (fun x => σ x = false)
  let ofSet : Finset V → (V → Bool) := fun X x => decide (x ∉ X)
  refine Finset.sum_bij (fun σ _ => toSet σ)
    (fun σ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun σ₁ _ σ₂ _ heq => by
      funext x
      have hx := Finset.ext_iff.mp heq x
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      cases h1 : σ₁ x <;> cases h2 : σ₂ x <;> simp_all)
    (fun X _ => ⟨ofSet X, Finset.mem_univ _, by
      ext x; simp [toSet, ofSet]⟩)
    (fun σ _ => ?_)
  set X : Finset V := toSet σ
  have hspin : ∀ x : V, (isingSpin (σ x) : ℂ) = 1 + if x ∈ X then (-2 : ℂ) else 0 := by
    intro x
    simp only [X, toSet, Finset.mem_filter, Finset.mem_univ, true_and, isingSpin]
    cases σ x <;> norm_num
  have hsum_h : ∑ x : V, h x * (isingSpin (σ x) : ℂ) =
      (∑ x : V, h x) + ∑ x ∈ X, (-2 * h x) := by
    calc ∑ x : V, h x * (isingSpin (σ x) : ℂ)
        = ∑ x : V, (h x + if x ∈ X then -2 * h x else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hspin x]; split_ifs <;> ring
      _ = (∑ x : V, h x) + ∑ x : V, (if x ∈ X then -2 * h x else 0) :=
          Finset.sum_add_distrib
      _ = (∑ x : V, h x) + ∑ x ∈ X, (-2 * h x) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hedge : ∀ e ∈ G.edgeFinset,
      spinEdgeC e σ = 1 + if e ∈ edgeBoundary G X then (-2 : ℂ) else 0 := by
    intro e he
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp he)
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := fun h => hnd (by subst h; exact Sym2.mk_isDiag_iff.mpr rfl)
      have hto : (s(u, v) : Sym2 V).toFinset = {u, v} := by
        ext x; simp [Sym2.mem_toFinset]
      have hmem_bd : s(u, v) ∈ edgeBoundary G X ↔ (u ∈ X ∧ v ∉ X) ∨ (u ∉ X ∧ v ∈ X) := by
        unfold edgeBoundary
        rw [Finset.mem_filter, and_iff_right he]
        exact card_inter_edge_pair huv X
      unfold spinEdgeC
      rw [hto, Finset.prod_pair huv, hspin u, hspin v]
      by_cases hu : u ∈ X <;> by_cases hv : v ∈ X
      · have hnb : s(u, v) ∉ edgeBoundary G X := by rw [hmem_bd]; simp [hu, hv]
        simp [hu, hv, hnb]; norm_num
      · have hb : s(u, v) ∈ edgeBoundary G X := by rw [hmem_bd]; exact Or.inl ⟨hu, hv⟩
        simp [hu, hv, hb]
      · have hb : s(u, v) ∈ edgeBoundary G X := by rw [hmem_bd]; exact Or.inr ⟨hu, hv⟩
        simp [hu, hv, hb]
      · have hnb : s(u, v) ∉ edgeBoundary G X := by rw [hmem_bd]; simp [hu, hv]
        simp [hu, hv, hnb]
  have hsum_e : ∑ e ∈ G.edgeFinset, β e * spinEdgeC e σ =
      (∑ e ∈ G.edgeFinset, β e) + ∑ e ∈ edgeBoundary G X, (-2 * β e) := by
    have hsub : edgeBoundary G X ⊆ G.edgeFinset := Finset.filter_subset _ _
    calc ∑ e ∈ G.edgeFinset, β e * spinEdgeC e σ
        = ∑ e ∈ G.edgeFinset, (β e + if e ∈ edgeBoundary G X then -2 * β e else 0) := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [hedge e he]; split_ifs <;> ring
      _ = (∑ e ∈ G.edgeFinset, β e) +
            ∑ e ∈ G.edgeFinset, (if e ∈ edgeBoundary G X then -2 * β e else 0) :=
          Finset.sum_add_distrib
      _ = (∑ e ∈ G.edgeFinset, β e) + ∑ e ∈ edgeBoundary G X, (-2 * β e) := by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
  rw [hsum_e, hsum_h]
  rw [show ((∑ e ∈ G.edgeFinset, β e) + ∑ e ∈ edgeBoundary G X, (-2 * β e)) +
      ((∑ x : V, h x) + ∑ x ∈ X, (-2 * h x)) =
      ((∑ e ∈ G.edgeFinset, β e) + ∑ x : V, h x) +
      ((∑ e ∈ edgeBoundary G X, (-2 * β e)) + ∑ x ∈ X, (-2 * h x)) by ring]
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_add,
    Complex.exp_sum, Complex.exp_sum, Complex.exp_sum, Complex.exp_sum]

end IsingAnalyticMass
