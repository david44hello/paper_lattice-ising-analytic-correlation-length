-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core
import IsingAnalyticMass.External.IsingModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Lemma 3.1 (`oz:interp`): Spin-Interpolation Estimates for `q_{G, u}(S)`

Uses the ferromagnetic Ising FKG inequality (`IsingAnalyticMass.External.IsingModel`) and
`OttField` Lemma 3.2 (`ext.ott_lem32_finite`) to prove parts (i), (ii), and (iii) of Lemma 3.1.
-/

namespace IsingAnalyticMass

open ProbabilityTheory
open scoped BigOperators

/-! ### Part 1: Monotonicity and FKG covariance bound (Part (i)) -/

private lemma monotone_sum_add_prod {V : Type*} [DecidableEq V] {A : Finset V}
    (hA : A.card = 1 ∨ A.card = 2) :
    Monotone (fun ω : V → Bool => (∑ i ∈ A, isingSpin (ω i)) + isingSpinProd A ω) := by
  intro ω η hωη
  rcases hA with h1 | h2
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton, isingSpinProd_def, Finset.prod_singleton]
    have hi := monotone_isingSpin (hωη i)
    linarith
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    simp only [Finset.sum_pair hij, isingSpinProd_def, Finset.prod_pair hij]
    have hi : ω i ≤ η i := hωη i
    have hj : ω j ≤ η j := hωη j
    revert hi hj
    cases ω i <;> cases ω j <;> cases η i <;> cases η j <;> simp [isingSpin] <;> norm_num

private lemma monotone_sum_sub_prod {V : Type*} [DecidableEq V] {A : Finset V}
    (hA : A.card = 1 ∨ A.card = 2) :
    Monotone (fun ω : V → Bool => (∑ i ∈ A, isingSpin (ω i)) - isingSpinProd A ω) := by
  intro ω η hωη
  rcases hA with h1 | h2
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton, isingSpinProd_def, Finset.prod_singleton, sub_self, le_refl]
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    simp only [Finset.sum_pair hij, isingSpinProd_def, Finset.prod_pair hij]
    have hi : ω i ≤ η i := hωη i
    have hj : ω j ≤ η j := hωη j
    revert hi hj
    cases ω i <;> cases ω j <;> cases η i <;> cases η j <;> simp [isingSpin] <;> norm_num

private lemma isingPartition_eq_pi_sum {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) :
    isingPartition 1 J h = ∑ ω : V → Bool, isingBoltzmannWeight 1 J h ω := by
  rw [isingPartition_def]
  congr 1
  exact congrArg (@Finset.univ (V → Bool)) (Subsingleton.elim _ _)

private lemma isingExpect_eq_pi_sum {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (f : (V → Bool) → ℝ) :
    isingExpect 1 J h f =
      (∑ ω : V → Bool, isingBoltzmannWeight 1 J h ω * f ω) / isingPartition 1 J h := by
  rw [isingExpect_eq_sum]
  congr 2
  exact congrArg (@Finset.univ (V → Bool)) (Subsingleton.elim _ _)

private lemma isingExpect_linear_add {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (f g : (V → Bool) → ℝ) :
    isingExpect 1 J h (fun ω => f ω + g ω) = isingExpect 1 J h f + isingExpect 1 J h g := by
  simp only [isingExpect_eq_pi_sum]
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => by ring

private lemma isingExpect_linear_sub {V : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (f g : (V → Bool) → ℝ) :
    isingExpect 1 J h (fun ω => f ω - g ω) = isingExpect 1 J h f - isingExpect 1 J h g := by
  simp only [isingExpect_eq_pi_sum]
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => by ring

private lemma isingExpect_sum {V ι : Type*} [Fintype V] [DecidableEq V]
    (J : Matrix V V ℝ) (h : V → ℝ) (s : Finset ι) (f : ι → (V → Bool) → ℝ) :
    isingExpect 1 J h (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, isingExpect 1 J h (f i) := by
  simp only [isingExpect_eq_pi_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]

private lemma fkg_abs_spinCov_le {V : Type*} [Fintype V] [DecidableEq V]
    {J : Matrix V V ℝ} (hJ : IsFerromagnetic J) (h : V → ℝ)
    {A B : Finset V} (hA : A.card = 1 ∨ A.card = 2) (hB : B.card = 1 ∨ B.card = 2) :
    |isingSpinCov 1 J h A B| ≤ ∑ i ∈ A, ∑ j ∈ B, isingSpinCov 1 J h {i} {j} := by
  let SA : (V → Bool) → ℝ := fun ω => ∑ i ∈ A, isingSpin (ω i)
  let SB : (V → Bool) → ℝ := fun ω => ∑ j ∈ B, isingSpin (ω j)
  let pA : (V → Bool) → ℝ := isingSpinProd A
  let pB : (V → Bool) → ℝ := isingSpinProd B
  have hpp := isingExpect_mul_ge_of_monotone (β := 1) zero_le_one hJ h
    (monotone_sum_add_prod hA) (monotone_sum_add_prod hB)
  have hmm := isingExpect_mul_ge_of_monotone (β := 1) zero_le_one hJ h
    (monotone_sum_sub_prod hA) (monotone_sum_sub_prod hB)
  have hpm := isingExpect_mul_ge_of_monotone (β := 1) zero_le_one hJ h
    (monotone_sum_add_prod hA) (monotone_sum_sub_prod hB)
  have hmp := isingExpect_mul_ge_of_monotone (β := 1) zero_le_one hJ h
    (monotone_sum_sub_prod hA) (monotone_sum_add_prod hB)
  -- Express expectations of bilinear combinations
  have hexp_cov : ∀ sA sB : ℝ,
      isingExpect 1 J h (fun ω => (SA ω + sA * pA ω) * (SB ω + sB * pB ω)) -
        isingExpect 1 J h (fun ω => SA ω + sA * pA ω) *
        isingExpect 1 J h (fun ω => SB ω + sB * pB ω) =
      (isingExpect 1 J h (fun ω => SA ω * SB ω) - isingExpect 1 J h SA * isingExpect 1 J h SB) +
      sA * (isingExpect 1 J h (fun ω => pA ω * SB ω) - isingExpect 1 J h pA * isingExpect 1 J h SB) +
      sB * (isingExpect 1 J h (fun ω => SA ω * pB ω) - isingExpect 1 J h SA * isingExpect 1 J h pB) +
      sA * sB * (isingExpect 1 J h (fun ω => pA ω * pB ω) - isingExpect 1 J h pA * isingExpect 1 J h pB) := by
    intro sA sB
    have hsmul : ∀ (c : ℝ) (f : (V → Bool) → ℝ),
        isingExpect 1 J h (fun ω => c * f ω) = c * isingExpect 1 J h f := by
      intro c f
      simp only [isingExpect_eq_pi_sum]
      rw [mul_div_assoc', Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun ω _ => by ring
    have h1 : (fun ω => (SA ω + sA * pA ω) * (SB ω + sB * pB ω)) =
        fun ω => ((SA ω * SB ω + sA * (pA ω * SB ω)) + sB * (SA ω * pB ω)) + sA * sB * (pA ω * pB ω) := by
      funext ω; ring
    rw [h1, isingExpect_linear_add, isingExpect_linear_add, isingExpect_linear_add,
      isingExpect_linear_add, isingExpect_linear_add, hsmul, hsmul, hsmul, hsmul, hsmul]
    ring
  have hcov_pp : 0 ≤ isingExpect 1 J h (fun ω => (SA ω + 1 * pA ω) * (SB ω + 1 * pB ω)) -
      isingExpect 1 J h (fun ω => SA ω + 1 * pA ω) * isingExpect 1 J h (fun ω => SB ω + 1 * pB ω) := by
    simpa [SA, SB, pA, pB, sub_nonneg] using hpp
  have hcov_mm : 0 ≤ isingExpect 1 J h (fun ω => (SA ω + (-1) * pA ω) * (SB ω + (-1) * pB ω)) -
      isingExpect 1 J h (fun ω => SA ω + (-1) * pA ω) * isingExpect 1 J h (fun ω => SB ω + (-1) * pB ω) := by
    simpa [SA, SB, pA, pB, sub_eq_add_neg, sub_nonneg] using hmm
  have hcov_pm : 0 ≤ isingExpect 1 J h (fun ω => (SA ω + 1 * pA ω) * (SB ω + (-1) * pB ω)) -
      isingExpect 1 J h (fun ω => SA ω + 1 * pA ω) * isingExpect 1 J h (fun ω => SB ω + (-1) * pB ω) := by
    simpa [SA, SB, pA, pB, sub_eq_add_neg, sub_nonneg] using hpm
  have hcov_mp : 0 ≤ isingExpect 1 J h (fun ω => (SA ω + (-1) * pA ω) * (SB ω + 1 * pB ω)) -
      isingExpect 1 J h (fun ω => SA ω + (-1) * pA ω) * isingExpect 1 J h (fun ω => SB ω + 1 * pB ω) := by
    simpa [SA, SB, pA, pB, sub_eq_add_neg, sub_nonneg] using hmp
  rw [hexp_cov 1 1] at hcov_pp
  rw [hexp_cov (-1) (-1)] at hcov_mm
  rw [hexp_cov 1 (-1)] at hcov_pm
  rw [hexp_cov (-1) 1] at hcov_mp
  have hsum_cov : isingExpect 1 J h (fun ω => SA ω * SB ω) - isingExpect 1 J h SA * isingExpect 1 J h SB =
      ∑ i ∈ A, ∑ j ∈ B, isingSpinCov 1 J h {i} {j} := by
    have hprod_eq : (fun ω => SA ω * SB ω) = fun ω => ∑ i ∈ A, ∑ j ∈ B, isingSpin (ω i) * isingSpin (ω j) := by
      funext ω; simp only [SA, SB, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
    rw [hprod_eq, isingExpect_sum]
    have h1 : ∀ i ∈ A, isingExpect 1 J h (fun ω => ∑ j ∈ B, isingSpin (ω i) * isingSpin (ω j)) =
        ∑ j ∈ B, isingExpect 1 J h (fun ω => isingSpin (ω i) * isingSpin (ω j)) :=
      fun i _ => isingExpect_sum J h B (fun j ω => isingSpin (ω i) * isingSpin (ω j))
    rw [Finset.sum_congr rfl h1, isingExpect_sum, isingExpect_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [isingSpinCov_def]
    congr 1
    · congr 1; funext ω; simp [isingSpinProd_def]
    · congr 1
      · congr 1; funext ω; simp [isingSpinProd_def]
      · congr 1; funext ω; simp [isingSpinProd_def]
  rw [isingSpinCov_def]
  rw [abs_le]
  constructor <;> linarith

/-! ### Part 2: Helpers for spatial edges and coupling interpolation -/

private lemma edge_to_finset_card_two {d : ℕ} {V : Finset (ZLat d)} {e : Sym2 (ZLat d)}
    (he : e ∈ spatialEdges V) :
    (Finset.univ.filter (fun x : V => x.1 ∈ e)).card = 2 := by
  unfold spatialEdges at he
  rw [Finset.mem_image] at he
  rcases he with ⟨⟨a, b⟩, hab, rfl⟩
  rw [Finset.mem_filter, Finset.mem_offDiag] at hab
  rcases hab with ⟨⟨haV, hbV, hab_ne⟩, _⟩
  have hset : Finset.univ.filter (fun x : V => x.1 ∈ (s(a, b) : Sym2 (ZLat d))) =
      {⟨a, haV⟩, ⟨b, hbV⟩} := by
    ext ⟨x, hx⟩
    simp [Sym2.mem_iff]
  rw [hset, Finset.card_pair (fun h => hab_ne (congrArg Subtype.val h))]

private lemma sum_edge_to_finset_eq {d : ℕ} {V : Finset (ZLat d)} {e : Sym2 (ZLat d)}
    (he : e ∈ spatialEdges V) (f : ZLat d → ℝ) :
    ∑ i ∈ (Finset.univ.filter (fun x : V => x.1 ∈ e)), f i.1 = ∑ i ∈ e.toFinset, f i := by
  unfold spatialEdges at he
  rw [Finset.mem_image] at he
  rcases he with ⟨⟨a, b⟩, hab, rfl⟩
  rw [Finset.mem_filter, Finset.mem_offDiag] at hab
  rcases hab with ⟨⟨haV, hbV, hab_ne⟩, _⟩
  have h1 : Finset.univ.filter (fun x : V => x.1 ∈ (s(a, b) : Sym2 (ZLat d))) =
      {⟨a, haV⟩, ⟨b, hbV⟩} := by
    ext ⟨x, hx⟩; simp [Sym2.mem_iff]
  have h2 : (s(a, b) : Sym2 (ZLat d)).toFinset = {a, b} := by
    ext x; simp [Sym2.mem_toFinset]
  rw [h1, h2, Finset.sum_pair (fun h => hab_ne (congrArg Subtype.val h)), Finset.sum_pair hab_ne]

private lemma isNNCoupling_interp {d : ℕ} (V : Finset (ZLat d))
    (E₁ E₂ : Finset (Sym2 (ZLat d))) {β s t : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IsNNCoupling V (interpCoupling V E₁ E₂ β s t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold interpCoupling
    have hsym : isNearestNeighbor x.1 y.1 ↔ isNearestNeighbor y.1 x.1 :=
      ⟨isNearestNeighbor_symm, isNearestNeighbor_symm⟩
    have hs2 : s(x.1, y.1) = s(y.1, x.1) := Sym2.eq_swap
    by_cases hnn : isNearestNeighbor x.1 y.1
    · rw [if_pos hnn, if_pos (hsym.mp hnn), hs2]
    · rw [if_neg hnn, if_neg (fun h => hnn (hsym.mpr h))]
  · intro x y
    unfold interpCoupling
    split_ifs <;> positivity
  · intro x y hnn
    unfold interpCoupling
    rw [if_neg hnn]

private lemma isFerromagnetic_of_isNNCoupling {d : ℕ} {V : Finset (ZLat d)} {J : Matrix V V ℝ}
    (hJ : IsNNCoupling V J) : IsFerromagnetic J :=
  fun i j _ => hJ.2.1 i j

private lemma neg_hamiltonian_interp_decomp {d : ℕ} (V : Finset (ZLat d))
    {E₁ E₂ : Finset (Sym2 (ZLat d))} (hE₁ : E₁ ⊆ spatialEdges V) (hE₂ : E₂ ⊆ spatialEdges V)
    (hdisj : Disjoint E₁ E₂) (β h s t : ℝ) (ω : V → Bool) :
    -isingHamiltonian (interpCoupling V E₁ E₂ β s t) (fun _ => h) ω =
      (s * β) * (∑ e ∈ E₁, isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω) +
      (t * β) * (∑ f ∈ E₂, isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ f)) ω) +
      (β * (∑ e ∈ (spatialEdges V \ (E₁ ∪ E₂)),
        isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω) +
        ∑ x : V, h * isingSpin (ω x)) := by
  have hsum_all : ∀ (w : Sym2 (ZLat d) → ℝ),
      (1 / 2 : ℝ) * (∑ x : V, ∑ y : V,
        (if isNearestNeighbor x.1 y.1 then w s(x.1, y.1) else 0) *
          isingSpin (ω x) * isingSpin (ω y)) =
      ∑ e ∈ spatialEdges V,
        w e * isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω := by
    intro w
    -- Each undirected edge s(a, b) ∈ spatialEdges V corresponds to exactly 2 ordered pairs (a, b) and (b, a)
    let pairs : Finset (V × V) := Finset.univ.filter (fun p : V × V => isNearestNeighbor p.1.1 p.2.1)
    have h1 : ∑ x : V, ∑ y : V,
        (if isNearestNeighbor x.1 y.1 then w s(x.1, y.1) else 0) *
          isingSpin (ω x) * isingSpin (ω y) =
        ∑ p ∈ pairs, w s(p.1.1, p.2.1) * isingSpin (ω p.1) * isingSpin (ω p.2) := by
      rw [← Fintype.sum_prod_type']
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [h1]
    have hmap : ∀ p ∈ pairs, s(p.1.1, p.2.1) ∈ spatialEdges V := by
      intro p hp
      have hnn : isNearestNeighbor p.1.1 p.2.1 := (Finset.mem_filter.mp hp).2
      have hne : p.1.1 ≠ p.2.1 := fun h => isNearestNeighbor_irrefl p.1.1 (h ▸ hnn)
      unfold spatialEdges
      exact Finset.mem_image.mpr ⟨(p.1.1, p.2.1),
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨p.1.2, p.2.2, hne⟩, hnn⟩, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' := he
    unfold spatialEdges at he'
    rw [Finset.mem_image] at he'
    rcases he' with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.mem_filter, Finset.mem_offDiag] at hab
    rcases hab with ⟨⟨haV, hbV, hab_ne⟩, hnn⟩
    let pa : V := ⟨a, haV⟩
    let pb : V := ⟨b, hbV⟩
    have hpab : pa ≠ pb := fun h => hab_ne (congrArg Subtype.val h)
    have hfib : pairs.filter (fun p : V × V => s(p.1.1, p.2.1) = s(a, b)) =
        {(pa, pb), (pb, pa)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, pairs, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff, Subtype.ext_iff]
      constructor
      · rintro ⟨_, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨by rw [hx, hy]; exact hnn, Or.inl ⟨hx, hy⟩⟩
        · exact ⟨by rw [hx, hy]; exact isNearestNeighbor_symm hnn, Or.inr ⟨hx, hy⟩⟩
    have hfilt : Finset.univ.filter (fun x : V => x.1 ∈ (s(a, b) : Sym2 (ZLat d))) = {pa, pb} := by
      ext ⟨x, hx⟩; simp [pa, pb, Sym2.mem_iff]
    rw [hfib, Finset.sum_pair (fun h => hpab (Prod.mk.inj h).1), hfilt,
      isingSpinProd_def, Finset.prod_pair hpab]
    have hswap : s(pb.1, pa.1) = s(pa.1, pb.1) := Sym2.eq_swap
    rw [hswap]
    ring
  rw [isingHamiltonian_def]
  have hneg : -(-(1 / 2 : ℝ) * (∑ i : V, ∑ j : V,
      interpCoupling V E₁ E₂ β s t i j * isingSpin (ω i) * isingSpin (ω j)) -
      ∑ i : V, h * isingSpin (ω i)) =
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V,
        interpCoupling V E₁ E₂ β s t i j * isingSpin (ω i) * isingSpin (ω j)) +
      ∑ i : V, h * isingSpin (ω i) := by ring
  rw [hneg]
  let w : Sym2 (ZLat d) → ℝ := fun e =>
    if e ∈ E₁ then s * β else if e ∈ E₂ then t * β else β
  have hw_eq : (1 / 2 : ℝ) * (∑ i : V, ∑ j : V,
      interpCoupling V E₁ E₂ β s t i j * isingSpin (ω i) * isingSpin (ω j)) =
      ∑ e ∈ spatialEdges V, w e * isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω := by
    simpa [interpCoupling, w] using hsum_all w
  rw [hw_eq]
  have hunion_sub : E₁ ∪ E₂ ⊆ spatialEdges V := Finset.union_subset hE₁ hE₂
  rw [← Finset.sum_sdiff hunion_sub, Finset.sum_union hdisj]
  have hS1 : ∑ e ∈ E₁, w e * isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω =
      (s * β) * ∑ e ∈ E₁, isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => by simp [w, he]
  have hS2 : ∑ e ∈ E₂, w e * isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω =
      (t * β) * ∑ e ∈ E₂, isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => by
      have hne : e ∉ E₁ := Finset.disjoint_right.mp hdisj he
      simp [w, hne, he]
  have hS3 : ∑ e ∈ spatialEdges V \ (E₁ ∪ E₂),
      w e * isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω =
      β * ∑ e ∈ spatialEdges V \ (E₁ ∪ E₂),
        isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => by
      rw [Finset.mem_sdiff, Finset.mem_union] at he
      push Not at he
      simp [w, he.2.1, he.2.2]
  rw [hS1, hS2, hS3]
  ring

private lemma hasDerivAt_log_Z_tilde_s {d : ℕ} (V : Finset (ZLat d))
    {E₁ E₂ : Finset (Sym2 (ZLat d))} (hE₁ : E₁ ⊆ spatialEdges V) (hE₂ : E₂ ⊆ spatialEdges V)
    (hdisj : Disjoint E₁ E₂) (β h s t : ℝ) :
    HasDerivAt (fun s' : ℝ => Real.log (Z_tilde V (interpCoupling V E₁ E₂ β s' t) h))
      (β * ∑ e ∈ E₁, isingExpect 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h)
        (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)))) s := by
  let S₁ : (V → Bool) → ℝ := fun ω =>
    ∑ e ∈ E₁, isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω
  let rest : (V → Bool) → ℝ := fun ω =>
    (t * β) * (∑ f ∈ E₂, isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ f)) ω) +
    (β * (∑ e ∈ (spatialEdges V \ (E₁ ∪ E₂)),
      isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω) +
      ∑ x : V, h * isingSpin (ω x))
  have hw_eq : ∀ s' : ℝ, ∀ ω : V → Bool,
      isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s' t) (fun _ => h) ω =
      Real.exp (s' * (β * S₁ ω) + rest ω) := by
    intro s' ω
    rw [isingBoltzmannWeight_def, neg_one_mul,
      neg_hamiltonian_interp_decomp V hE₁ hE₂ hdisj β h s' t ω]
    congr 1; dsimp [S₁, rest]; ring
  have hd_part : HasDerivAt (fun s' : ℝ => isingPartition 1 (interpCoupling V E₁ E₂ β s' t) (fun _ => h))
      (∑ ω : V → Bool,
        isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) ω * (β * S₁ ω)) s := by
    have hfun : (fun s' : ℝ => isingPartition 1 (interpCoupling V E₁ E₂ β s' t) (fun _ => h)) =
        fun s' : ℝ => ∑ ω : V → Bool, Real.exp (s' * (β * S₁ ω) + rest ω) := by
      funext s'; rw [isingPartition_eq_pi_sum]; refine Finset.sum_congr rfl fun ω _ => hw_eq s' ω
    rw [hfun]
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (V → Bool)))
      (A := fun ω s' => Real.exp (s' * (β * S₁ ω) + rest ω))
      (A' := fun ω => Real.exp (s * (β * S₁ ω) + rest ω) * (β * S₁ ω))
      (x := s)
      (fun ω _ => by
        have hlin : HasDerivAt (fun s' : ℝ => s' * (β * S₁ ω) + rest ω) (β * S₁ ω) s := by
          simpa using ((hasDerivAt_id s).mul_const (β * S₁ ω)).add_const (rest ω)
        exact hlin.exp)
    refine hsum.congr_deriv ?_
    refine Finset.sum_congr rfl fun ω _ => by rw [hw_eq s ω]
  have hd_ztilde : HasDerivAt (fun s' : ℝ => Z_tilde V (interpCoupling V E₁ E₂ β s' t) h)
      ((2 : ℝ)⁻¹ ^ V.card * ∑ ω : V → Bool,
        isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) ω * (β * S₁ ω)) s := by
    unfold Z_tilde
    exact hd_part.const_mul _
  have hZpos : 0 < Z_tilde V (interpCoupling V E₁ E₂ β s t) h :=
    mul_pos (pow_pos (by norm_num) _) (isingPartition_pos _ _ _)
  have hd_log := hd_ztilde.log hZpos.ne'
  refine hd_log.congr_deriv ?_
  unfold Z_tilde
  have h2ne : ((2 : ℝ)⁻¹ ^ V.card) ≠ 0 := (pow_pos (by norm_num) _).ne'
  rw [mul_div_mul_left _ _ h2ne]
  have hexp : ∑ e ∈ E₁, isingExpect 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h)
      (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e))) =
      isingExpect 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) S₁ :=
    (isingExpect_sum _ _ _ _).symm
  rw [hexp, isingExpect_eq_pi_sum, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => by ring

private lemma hasDerivAt_isingExpect_t {d : ℕ} (V : Finset (ZLat d))
    {E₁ E₂ : Finset (Sym2 (ZLat d))} (hE₁ : E₁ ⊆ spatialEdges V) (hE₂ : E₂ ⊆ spatialEdges V)
    (hdisj : Disjoint E₁ E₂) (β h s t : ℝ) (A : Finset V) :
    HasDerivAt (fun t' : ℝ => isingExpect 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h) (isingSpinProd A))
      (β * ∑ f ∈ E₂, isingSpinCov 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h)
        (Finset.univ.filter (fun x : V => x.1 ∈ f)) A) t := by
  let S₂ : (V → Bool) → ℝ := fun ω =>
    ∑ f ∈ E₂, isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ f)) ω
  let rest : (V → Bool) → ℝ := fun ω =>
    (s * β) * (∑ e ∈ E₁, isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω) +
    (β * (∑ e ∈ (spatialEdges V \ (E₁ ∪ E₂)),
      isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)) ω) +
      ∑ x : V, h * isingSpin (ω x))
  have hw_eq : ∀ t' : ℝ, ∀ ω : V → Bool,
      isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h) ω =
      Real.exp (t' * (β * S₂ ω) + rest ω) := by
    intro t' ω
    rw [isingBoltzmannWeight_def, neg_one_mul,
      neg_hamiltonian_interp_decomp V hE₁ hE₂ hdisj β h s t' ω]
    congr 1; dsimp [S₂, rest]; ring
  have hd_w : ∀ ω : V → Bool,
      HasDerivAt (fun t' : ℝ => isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h) ω)
        (isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) ω * (β * S₂ ω)) t := by
    intro ω
    have hfun : (fun t' : ℝ => isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h) ω) =
        fun t' : ℝ => Real.exp (t' * (β * S₂ ω) + rest ω) := funext fun t' => hw_eq t' ω
    rw [hfun]
    have hlin : HasDerivAt (fun t' : ℝ => t' * (β * S₂ ω) + rest ω) (β * S₂ ω) t := by
      simpa using ((hasDerivAt_id t).mul_const (β * S₂ ω)).add_const (rest ω)
    simpa [hw_eq t ω] using hlin.exp
  have hd_num : HasDerivAt (fun t' : ℝ =>
      ∑ ω : V → Bool, isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h) ω * isingSpinProd A ω)
      (∑ ω : V → Bool, isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) ω *
        (β * S₂ ω) * isingSpinProd A ω) t :=
    HasDerivAt.fun_sum (fun ω _ => (hd_w ω).mul_const _)
  have hd_den : HasDerivAt (fun t' : ℝ => isingPartition 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h))
      (∑ ω : V → Bool, isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) ω * (β * S₂ ω)) t := by
    have hfun : (fun t' : ℝ => isingPartition 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h)) =
        fun t' : ℝ => ∑ ω : V → Bool, isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h) ω :=
      funext fun t' => isingPartition_eq_pi_sum _ _
    rw [hfun]
    exact HasDerivAt.fun_sum (fun ω _ => hd_w ω)
  have hZpos : 0 < isingPartition 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) :=
    isingPartition_pos _ _ _
  have hfun_exp : (fun t' : ℝ => isingExpect 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h) (isingSpinProd A)) =
      fun t' : ℝ =>
        (∑ ω : V → Bool, isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h) ω * isingSpinProd A ω) /
        isingPartition 1 (interpCoupling V E₁ E₂ β s t') (fun _ => h) :=
    funext fun t' => isingExpect_eq_pi_sum _ _ _
  rw [hfun_exp]
  refine (hd_num.div hd_den hZpos.ne').congr_deriv ?_
  have hcov_sum : ∑ f ∈ E₂, isingSpinCov 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h)
      (Finset.univ.filter (fun x : V => x.1 ∈ f)) A =
      isingExpect 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) (fun ω => S₂ ω * isingSpinProd A ω) -
      isingExpect 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) S₂ *
      isingExpect 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) (isingSpinProd A) := by
    have h1 : (fun ω => S₂ ω * isingSpinProd A ω) =
        fun ω => ∑ f ∈ E₂, isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ f)) ω * isingSpinProd A ω := by
      funext ω; simp [S₂, Finset.sum_mul]
    rw [h1, isingExpect_sum, isingExpect_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => (isingSpinCov_def _ _ _ _ _).symm
  rw [hcov_sum, isingExpect_eq_pi_sum, isingExpect_eq_pi_sum, isingExpect_eq_pi_sum]
  have hZne : isingPartition 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) ≠ 0 := hZpos.ne'
  have hnum_eq : ∑ ω : V → Bool,
      isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) ω * (β * S₂ ω) * isingSpinProd A ω =
      β * ∑ ω : V → Bool,
        isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) ω * (S₂ ω * isingSpinProd A ω) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
  have hden_eq : ∑ ω : V → Bool,
      isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) ω * (β * S₂ ω) =
      β * ∑ ω : V → Bool,
        isingBoltzmannWeight 1 (interpCoupling V E₁ E₂ β s t) (fun _ => h) ω * S₂ ω := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hnum_eq, hden_eq]
  field_simp [hZne]

/-! ### Part 3: Decoupling of `S` from `V \ S` at `s = 0` -/

private lemma decouple_partition_and_expect {d : ℕ} (V S : Finset (ZLat d)) (β h : ℝ) :
    let J0 := interpCoupling V (incSpatialEdges V S) ∅ β 0 1
    Z_tilde V J0 h = (Real.cosh h) ^ (V ∩ S).card * Z_tilde (V \ S) (β • nnAdj (V \ S)) h ∧
    ∀ (B : Finset (V \ S : Finset (ZLat d))),
      let B_in_V : Finset V := B.attach.image (fun x => ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩)
      isingExpect 1 J0 (fun _ => h) (isingSpinProd B_in_V) =
        isingExpect 1 (β • nnAdj (V \ S)) (fun _ => h) (isingSpinProd B) := by
  intro J0
  -- Split V into V1 = V \ S and V2 = V ∩ S
  let V1 : Finset (ZLat d) := V \ S
  let V2 : Finset (ZLat d) := V ∩ S
  let splitEquiv : (V → Bool) ≃ (V1 → Bool) × (V2 → Bool) :=
    { toFun := fun ω =>
        (fun x => ω ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
         fun y => ω ⟨y.1, (Finset.mem_inter.mp y.2).1⟩)
      invFun := fun p x =>
        if hx : x.1 ∈ S then p.2 ⟨x.1, Finset.mem_inter.mpr ⟨x.2, hx⟩⟩
        else p.1 ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
      left_inv := fun ω => by
        funext x; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨p1, p2⟩ => by
        ext x
        · have hx : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2
          simp [hx]
        · have hx : x.1 ∈ S := (Finset.mem_inter.mp x.2).2
          simp [hx] }
  have hboltz : ∀ ω : V → Bool,
      isingBoltzmannWeight 1 J0 (fun _ => h) ω =
      isingBoltzmannWeight 1 (β • nnAdj V1) (fun _ => h) (splitEquiv ω).1 *
      Real.exp (∑ y : V2, h * isingSpin ((splitEquiv ω).2 y)) := by
    intro ω
    rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_add]
    congr 1
    rw [neg_one_mul, neg_one_mul, isingHamiltonian_def, isingHamiltonian_def]
    -- Show field sum splits over V1 and V2
    have hfield : ∑ x : V, h * isingSpin (ω x) =
        (∑ x : V1, h * isingSpin ((splitEquiv ω).1 x)) +
        (∑ y : V2, h * isingSpin ((splitEquiv ω).2 y)) := by
      have hdisj : Disjoint V1 V2 := Finset.disjoint_left.mpr fun z hz1 hz2 =>
        (Finset.mem_sdiff.mp hz1).2 (Finset.mem_inter.mp hz2).2
      have hunion : V1 ∪ V2 = V := Finset.sdiff_union_inter V S
      have h1 : ∑ x : V, h * isingSpin (ω x) = ∑ x ∈ V.attach, h * isingSpin (ω x) := rfl
      have h2 : ∑ x : V1, h * isingSpin ((splitEquiv ω).1 x) =
          ∑ z ∈ V1, if hz : z ∈ V then h * isingSpin (ω ⟨z, hz⟩) else 0 := by
        rw [← Finset.sum_attach V1]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : x.1 ∈ V := (Finset.mem_sdiff.mp x.2).1
        simp [splitEquiv, hx]
      have h3 : ∑ y : V2, h * isingSpin ((splitEquiv ω).2 y) =
          ∑ z ∈ V2, if hz : z ∈ V then h * isingSpin (ω ⟨z, hz⟩) else 0 := by
        rw [← Finset.sum_attach V2]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hy : y.1 ∈ V := (Finset.mem_inter.mp y.2).1
        simp [splitEquiv, hy]
      rw [h2, h3, ← Finset.sum_union hdisj, hunion, ← Finset.sum_attach V]
      refine Finset.sum_congr rfl fun x _ => by simp [x.2]
    -- Show coupling sum over V equals coupling sum over V1
    have hcoup : ∑ x : V, ∑ y : V, J0 x y * isingSpin (ω x) * isingSpin (ω y) =
        ∑ x : V1, ∑ y : V1, (β • nnAdj V1) x y * isingSpin ((splitEquiv ω).1 x) *
          isingSpin ((splitEquiv ω).1 y) := by
      have hJ0_zero : ∀ x y : V, (x.1 ∈ S ∨ y.1 ∈ S) → J0 x y = 0 := by
        intro x y hxy
        dsimp [J0, interpCoupling]
        by_cases hnn : isNearestNeighbor x.1 y.1
        · rw [if_pos hnn]
          have hmem : s(x.1, y.1) ∈ incSpatialEdges V S := by
            unfold incSpatialEdges spatialEdges
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_image.mpr ⟨(x.1, y.1), Finset.mem_filter.mpr
              ⟨Finset.mem_offDiag.mpr ⟨x.2, y.2, fun heq => isNearestNeighbor_irrefl x.1 (by dsimp only at heq; rw [← heq] at hnn; exact hnn)⟩,
               hnn⟩, rfl⟩, ?_⟩
            rcases hxy with hx | hy
            · exact ⟨x.1, hx, Sym2.mem_mk_left _ _⟩
            · exact ⟨y.1, hy, Sym2.mem_mk_right _ _⟩
          rw [if_pos hmem, zero_mul]
        · rw [if_neg hnn]
      have hJ0_V1 : ∀ x y : V1,
          J0 ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ =
          (β • nnAdj V1) x y := by
        intro x y
        dsimp [J0, interpCoupling, nnAdj]
        by_cases hnn : isNearestNeighbor x.1 y.1
        · rw [if_pos hnn, if_pos hnn]
          have hnot : s(x.1, y.1) ∉ incSpatialEdges V S := by
            intro hmem
            rcases (Finset.mem_filter.mp hmem).2 with ⟨v, hvS, hve⟩
            rw [Sym2.mem_iff] at hve
            rcases hve with rfl | rfl
            · exact (Finset.mem_sdiff.mp x.2).2 hvS
            · exact (Finset.mem_sdiff.mp y.2).2 hvS
          rw [if_neg hnot]; simp only [Finset.notMem_empty, ↓reduceIte, mul_one]
        · rw [if_neg hnn, if_neg hnn, mul_zero]
      -- Restrict double sum from V to V1 using subtype injection
      have hsum_restrict : ∀ f : V → ℝ, (∀ x : V, x.1 ∈ S → f x = 0) →
          ∑ x : V, f x = ∑ x : V1, f ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩ := by
        intro f hf
        rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun x : V => x.1 ∉ S))
          (Finset.subset_univ _) (fun x _ hx => hf x (by simpa using hx))]
        refine Finset.sum_bij (fun x hx => ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => Subtype.ext (congrArg (fun (p : V1) => p.1) h))
          (fun y _ => ⟨⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp y.2).2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hsum_restrict _ (fun x hx => Finset.sum_eq_zero fun y _ => by rw [hJ0_zero x y (Or.inl hx)]; ring)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hsum_restrict _ (fun y hy => by rw [hJ0_zero _ y (Or.inr hy)]; ring)]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hJ0_V1 x y]
      rfl
    rw [hcoup, hfield]
    ring
  have hsum_V2 : ∑ σ2 : V2 → Bool, Real.exp (∑ y : V2, h * isingSpin (σ2 y)) =
      (2 * Real.cosh h) ^ V2.card := by
    have hprod : ∑ σ2 : V2 → Bool, Real.exp (∑ y : V2, h * isingSpin (σ2 y)) =
        ∑ σ2 : V2 → Bool, ∏ y : V2, Real.exp (h * isingSpin (σ2 y)) := by
      refine Finset.sum_congr rfl fun σ2 _ => Real.exp_sum _ _
    rw [hprod, ← Fintype.prod_sum (fun (_ : V2) (b : Bool) => Real.exp (h * isingSpin b))]
    have hcard : Fintype.card V2 = V2.card := Fintype.card_coe V2
    rw [← hcard, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun _ _ => ?_
    rw [Fintype.sum_bool]
    simp [isingSpin, Real.cosh_eq]
    ring
  have hpart_fac : isingPartition 1 J0 (fun _ => h) =
      isingPartition 1 (β • nnAdj V1) (fun _ => h) * (2 * Real.cosh h) ^ V2.card := by
    rw [isingPartition_eq_pi_sum, isingPartition_eq_pi_sum]
    calc ∑ ω : V → Bool, isingBoltzmannWeight 1 J0 (fun _ => h) ω
        = ∑ p : (V1 → Bool) × (V2 → Bool),
            isingBoltzmannWeight 1 (β • nnAdj V1) (fun _ => h) p.1 *
              Real.exp (∑ y : V2, h * isingSpin (p.2 y)) := by
          refine Fintype.sum_equiv splitEquiv _ _ fun ω => hboltz ω
      _ = (∑ σ1 : V1 → Bool, isingBoltzmannWeight 1 (β • nnAdj V1) (fun _ => h) σ1) *
          (∑ σ2 : V2 → Bool, Real.exp (∑ y : V2, h * isingSpin (σ2 y))) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ1 _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [hsum_V2]
  constructor
  · unfold Z_tilde
    rw [hpart_fac]
    have hcard : V.card = V1.card + V2.card := by
      have hdisj : Disjoint V1 V2 := Finset.disjoint_left.mpr fun z hz1 hz2 =>
        (Finset.mem_sdiff.mp hz1).2 (Finset.mem_inter.mp hz2).2
      rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_inter]
    rw [hcard, pow_add, mul_pow]
    have h2 : (2 : ℝ)⁻¹ ^ V2.card * (2 : ℝ) ^ V2.card = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    calc (2 : ℝ)⁻¹ ^ V1.card * (2 : ℝ)⁻¹ ^ V2.card *
          (isingPartition 1 (β • nnAdj V1) (fun _ => h) * ((2 : ℝ) ^ V2.card * Real.cosh h ^ V2.card))
        = Real.cosh h ^ V2.card *
          ((2 : ℝ)⁻¹ ^ V1.card * isingPartition 1 (β • nnAdj V1) (fun _ => h)) *
          ((2 : ℝ)⁻¹ ^ V2.card * (2 : ℝ) ^ V2.card) := by ring
      _ = Real.cosh h ^ V2.card * ((2 : ℝ)⁻¹ ^ V1.card * isingPartition 1 (β • nnAdj V1) (fun _ => h)) := by
          rw [h2, mul_one]
  · intro B B_in_V
    have hinj : ∀ a b : {x // x ∈ B},
        (⟨a.1.1, (Finset.mem_sdiff.mp a.1.2).1⟩ : V) = ⟨b.1.1, (Finset.mem_sdiff.mp b.1.2).1⟩ → a = b := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun (p : V) => p.1) hab
    have hspin_eq : ∀ ω : V → Bool, isingSpinProd B_in_V ω = isingSpinProd B (splitEquiv ω).1 := by
      intro ω
      simp only [isingSpinProd_def, B_in_V]
      rw [Finset.prod_image (g := fun x : {y // y ∈ B} => (⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩ : V))
        (fun a _ b _ h => hinj a b h)]
      rw [← Finset.prod_attach B]
      rfl
    rw [isingExpect_eq_pi_sum, isingExpect_eq_pi_sum, hpart_fac]
    have hnum_fac : ∑ ω : V → Bool, isingBoltzmannWeight 1 J0 (fun _ => h) ω * isingSpinProd B_in_V ω =
        (∑ σ1 : V1 → Bool, isingBoltzmannWeight 1 (β • nnAdj V1) (fun _ => h) σ1 * isingSpinProd B σ1) *
        (2 * Real.cosh h) ^ V2.card := by
      calc ∑ ω : V → Bool, isingBoltzmannWeight 1 J0 (fun _ => h) ω * isingSpinProd B_in_V ω
          = ∑ p : (V1 → Bool) × (V2 → Bool),
              (isingBoltzmannWeight 1 (β • nnAdj V1) (fun _ => h) p.1 * isingSpinProd B p.1) *
                Real.exp (∑ y : V2, h * isingSpin (p.2 y)) := by
            refine Fintype.sum_equiv splitEquiv _ _ fun ω => by
              rw [hboltz ω, hspin_eq ω]; ring
        _ = (∑ σ1 : V1 → Bool, isingBoltzmannWeight 1 (β • nnAdj V1) (fun _ => h) σ1 * isingSpinProd B σ1) *
            (∑ σ2 : V2 → Bool, Real.exp (∑ y : V2, h * isingSpin (σ2 y))) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ1 _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [hsum_V2]
    rw [hnum_fac]
    have hpos : (2 * Real.cosh h) ^ V2.card ≠ 0 :=
      (pow_pos (mul_pos (by norm_num) (Real.cosh_pos h)) _).ne'
    exact mul_div_mul_right _ _ hpos

private def stepVec {d : ℕ} (z : ZLat d) (i : Fin d) (s : ℤ) : ZLat d :=
  fun j => if j = i then z j + s else z j

private lemma card_inc_edges_at_vertex_le {d : ℕ} (V : Finset (ZLat d)) (z : ZLat d) :
    ((spatialEdges V).filter (fun e => z ∈ e)).card ≤ 2 * d := by
  let neighSet : Finset (ZLat d) :=
    (Finset.univ : Finset (Fin d)).biUnion fun i =>
      {stepVec z i 1, stepVec z i (-1)}
  have hneigh_card : neighSet.card ≤ 2 * d := by
    calc neighSet.card
        ≤ ∑ i : Fin d, ({stepVec z i 1, stepVec z i (-1)} : Finset (ZLat d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun i _ =>
          (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
      _ = 2 * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hsub : (spatialEdges V).filter (fun e => z ∈ e) ⊆ neighSet.image (fun w => s(z, w)) := by
    intro e he
    rw [Finset.mem_filter] at he
    rcases he with ⟨heV, hze⟩
    unfold spatialEdges at heV
    rw [Finset.mem_image] at heV
    rcases heV with ⟨⟨x, y⟩, hxy, rfl⟩
    have hnn : isNearestNeighbor x y := (Finset.mem_filter.mp hxy).2
    rw [Sym2.mem_iff] at hze
    have hother : ∃ w : ZLat d, s(x, y) = s(z, w) ∧ isNearestNeighbor z w := by
      rcases hze with rfl | rfl
      · exact ⟨y, rfl, hnn⟩
      · exact ⟨x, Sym2.eq_swap, isNearestNeighbor_symm hnn⟩
    rcases hother with ⟨w, heq, hnn'⟩
    rw [heq]
    refine Finset.mem_image.mpr ⟨w, ?_, rfl⟩
    unfold isNearestNeighbor l1NormZ at hnn'
    simp only [Pi.sub_apply] at hnn'
    have hex : ∃ i : Fin d, (z i - w i).natAbs = 1 := by
      by_contra hnone
      push Not at hnone
      have hle : ∀ i : Fin d, (z i - w i).natAbs ≠ 1 := hnone
      have hzero : ∃ i : Fin d, 0 < (z i - w i).natAbs := by
        by_contra hall
        push Not at hall
        have : ∑ i : Fin d, (z i - w i).natAbs = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      rcases hzero with ⟨i, hi⟩
      have hge2 : 2 ≤ (z i - w i).natAbs := by have := hle i; omega
      have hle_sum := Finset.single_le_sum (f := fun j : Fin d => (z j - w j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rcases hex with ⟨i, hi⟩
    have hothers : ∀ j : Fin d, j ≠ i → w j = z j := by
      intro j hji
      have hsum2 : (z i - w i).natAbs + (z j - w j).natAbs ≤ ∑ k : Fin d, (z k - w k).natAbs := by
        have hsub2 : ({i, j} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin d => (z k - w k).natAbs)
          hsub2 (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hji.symm] at hle
        exact hle
      have hj0 : (z j - w j).natAbs = 0 := by omega
      have : z j - w j = 0 := Int.natAbs_eq_zero.mp hj0
      omega
    have hcases : w i = z i + 1 ∨ w i = z i - 1 := by
      rcases Int.natAbs_eq (z i - w i) with h | h
      · right; omega
      · left; omega
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases hcases with hplus | hminus
    · rw [Finset.mem_insert]
      left
      funext j
      by_cases hj : j = i
      · subst hj; simp [stepVec, hplus]
      · simp [stepVec, hj, hothers j hj]
    · rw [Finset.mem_insert, Finset.mem_singleton]
      right
      funext j
      by_cases hj : j = i
      · subst hj; simp [stepVec, hminus]; ring
      · simp [stepVec, hj, hothers j hj]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hneigh_card)

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

/-- **Lemma 3.1 (`oz:interp`, Spin-interpolation estimates, parts (i), (ii), (iii)).** -/
theorem lemma_3_1_spin_interpolation {d : ℕ} (ext : ExternalIsingInputs d)
    {β_min β_max h_min h_max : ℝ}
    (hβ0 : 0 < β_min) (hβ : β_min ≤ β_max) (hh0 : 0 < h_min) (hh : h_min ≤ h_max)
    (V : Finset (ZLat d)) {u : ℝ × ℝ}
    (huβ : β_min ≤ u.1 ∧ u.1 ≤ β_max) (huh : h_min ≤ u.2 ∧ u.2 ≤ h_max) :
    let a : ℝ := Real.log (Real.cosh h_min)
    let C_int : ℝ := 8 * (d : ℝ) ^ 2 * β_max ^ 2 * (1 + Real.exp a) ^ 2
    -- (i) Spin covariance bound for |A|, |B| ∈ {1, 2}
    (∀ (J : Matrix V V ℝ), IsNNCoupling V J →
      ∀ (A B : Finset V), (A.card = 1 ∨ A.card = 2) → (B.card = 1 ∨ B.card = 2) →
        |isingSpinCov 1 J (fun _ => u.2) A B|
          ≤ ∑ i ∈ A, ∑ j ∈ B, Real.exp (-a * (l1NormZ (i.1 - j.1) : ℝ))) ∧
    -- (ii)(a) Mixed second-difference bound on log Z̃(J^{(s,t)}, h)
    (∀ (E₁ E₂ : Finset (Sym2 (ZLat d))),
      E₁ ⊆ spatialEdges V → E₂ ⊆ spatialEdges V → Disjoint E₁ E₂ →
      let F : ℝ → ℝ → ℝ := fun s t =>
        Real.log (Z_tilde V (interpCoupling V E₁ E₂ u.1 s t) u.2)
      |F 0 0 - F 0 1 - F 1 0 + F 1 1|
        ≤ β_max ^ 2 * ∑ e ∈ E₁, ∑ f ∈ E₂, ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset,
            Real.exp (-a * (l1NormZ (i - j) : ℝ))) ∧
    -- (ii)(b) Single-variable spin expectation difference bound
    (∀ (S : Finset (ZLat d)) (B : Finset (V \ S : Finset (ZLat d))),
      (B.card = 1 ∨ B.card = 2) →
      let B_in_V : Finset V := B.attach.image (fun x => ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩)
      |isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => u.2) (isingSpinProd B) -
       isingExpect 1 (u.1 • nnAdj V) (fun _ => u.2) (isingSpinProd B_in_V)|
        ≤ β_max * ∑ e ∈ incSpatialEdges V S, ∑ i ∈ e.toFinset, ∑ j ∈ B,
            Real.exp (-a * (l1NormZ (i - j.1) : ℝ))) ∧
    -- (iii) Factorization bound for q_{V, u}(P ∪ T) / (q_{V, u}(P) q_{V, u}(T))
    (∀ (P T : Finset (ZLat d)), P ⊆ V → T ⊆ V →
      (∀ z ∈ P, ∀ y ∈ T, 1 < l1NormZ (z - y)) →
      |Real.log (q_graph V u (P ∪ T) / (q_graph V u P * q_graph V u T))|
        ≤ C_int * ∑ z ∈ P, ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ))) := by
  intro a C_int
  have hu1_pos : 0 < u.1 := lt_of_lt_of_le hβ0 huβ.1
  have hu2_pos : 0 < u.2 := lt_of_lt_of_le hh0 huh.1
  have hcosh_ge : Real.cosh h_min ≤ Real.cosh u.2 := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have hexp_le : Real.exp h_min ≤ Real.exp u.2 := Real.exp_le_exp.mpr huh.1
    have h1 : 1 ≤ Real.exp h_min := Real.one_le_exp hh0.le
    have hinv_le : Real.exp (-u.2) = (Real.exp u.2)⁻¹ := Real.exp_neg u.2
    have hinv_min : Real.exp (-h_min) = (Real.exp h_min)⁻¹ := Real.exp_neg h_min
    rw [hinv_le, hinv_min]
    have hprod : 1 ≤ Real.exp h_min * Real.exp u.2 := by nlinarith
    have hp1 : 0 < Real.exp h_min := Real.exp_pos h_min
    have hp2 : 0 < Real.exp u.2 := Real.exp_pos u.2
    have hdiff : (Real.exp u.2 + (Real.exp u.2)⁻¹) - (Real.exp h_min + (Real.exp h_min)⁻¹) =
        (Real.exp u.2 - Real.exp h_min) * (Real.exp h_min * Real.exp u.2 - 1) /
          (Real.exp h_min * Real.exp u.2) := by
      field_simp [hp1.ne', hp2.ne']; ring
    have hnn : 0 ≤ (Real.exp u.2 - Real.exp h_min) * (Real.exp h_min * Real.exp u.2 - 1) /
        (Real.exp h_min * Real.exp u.2) := by
      apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hp1 hp2).le
    linarith
  have hcosh_pos : 0 < Real.cosh h_min := Real.cosh_pos h_min
  have hcosh_gt_one : 1 < Real.cosh h_min := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hexp_gt : 1 < Real.exp h_min := Real.one_lt_exp_iff.mpr hh0
    have hp : 0 < Real.exp h_min := Real.exp_pos h_min
    have hsq : 0 < (Real.exp h_min - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hid : Real.exp h_min + (Real.exp h_min)⁻¹ - 2 = (Real.exp h_min - 1) ^ 2 / Real.exp h_min := by
      field_simp [hp.ne']; ring
    have hpos : 0 < (Real.exp h_min - 1) ^ 2 / Real.exp h_min := div_pos hsq hp
    linarith
  have ha_pos : 0 < a := Real.log_pos hcosh_gt_one
  have hexp_decay : ∀ m : ℕ, ((Real.cosh u.2) ^ m)⁻¹ ≤ Real.exp (-a * (m : ℝ)) := by
    intro m
    have h1 : ((Real.cosh u.2) ^ m)⁻¹ ≤ ((Real.cosh h_min) ^ m)⁻¹ := by
      exact inv_anti₀ (pow_pos hcosh_pos m) (pow_le_pow_left₀ hcosh_pos.le hcosh_ge m)
    have h2 : ((Real.cosh h_min) ^ m)⁻¹ = Real.exp (-a * (m : ℝ)) := by
      dsimp [a]
      rw [neg_mul, Real.exp_neg, Real.exp_mul, Real.exp_log hcosh_pos, Real.rpow_natCast]
    exact h1.trans_eq h2
  -- Part (i)
  have hpart1 : ∀ (J : Matrix V V ℝ), IsNNCoupling V J →
      ∀ (A B : Finset V), (A.card = 1 ∨ A.card = 2) → (B.card = 1 ∨ B.card = 2) →
        |isingSpinCov 1 J (fun _ => u.2) A B|
          ≤ ∑ i ∈ A, ∑ j ∈ B, Real.exp (-a * (l1NormZ (i.1 - j.1) : ℝ)) := by
    intro J hJ A B hA hB
    calc |isingSpinCov 1 J (fun _ => u.2) A B|
        ≤ ∑ i ∈ A, ∑ j ∈ B, isingSpinCov 1 J (fun _ => u.2) {i} {j} :=
          fkg_abs_spinCov_le (isFerromagnetic_of_isNNCoupling hJ) (fun _ => u.2) hA hB
      _ ≤ ∑ i ∈ A, ∑ j ∈ B, Real.exp (-a * (l1NormZ (i.1 - j.1) : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          exact (ext.ott_lem32_finite V J hJ u.2 hu2_pos i j).trans (hexp_decay _)
  -- Part (ii)(a)
  have hpart2a : ∀ (E₁ E₂ : Finset (Sym2 (ZLat d))),
      E₁ ⊆ spatialEdges V → E₂ ⊆ spatialEdges V → Disjoint E₁ E₂ →
      let F : ℝ → ℝ → ℝ := fun s t =>
        Real.log (Z_tilde V (interpCoupling V E₁ E₂ u.1 s t) u.2)
      |F 0 0 - F 0 1 - F 1 0 + F 1 1|
        ≤ β_max ^ 2 * ∑ e ∈ E₁, ∑ f ∈ E₂, ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset,
            Real.exp (-a * (l1NormZ (i - j) : ℝ)) := by
    intro E₁ E₂ hE₁ hE₂ hdisj F
    let g : ℝ → ℝ := fun s => F s 1 - F s 0
    have hdg : ∀ s : ℝ, HasDerivAt g
        (u.1 * ∑ e ∈ E₁, (isingExpect 1 (interpCoupling V E₁ E₂ u.1 s 1) (fun _ => u.2)
            (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e))) -
          isingExpect 1 (interpCoupling V E₁ E₂ u.1 s 0) (fun _ => u.2)
            (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e))))) s := by
      intro s
      have h1 := hasDerivAt_log_Z_tilde_s V hE₁ hE₂ hdisj u.1 u.2 s 1
      have h0 := hasDerivAt_log_Z_tilde_s V hE₁ hE₂ hdisj u.1 u.2 s 0
      refine (h1.sub h0).congr_deriv ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    obtain ⟨s₀, ⟨hs₀0, hs₀1⟩, hs₀_eq⟩ := exists_hasDerivAt_eq_slope g _ (by norm_num : (0 : ℝ) < 1)
      (fun s _ => (hdg s).continuousAt.continuousWithinAt)
      (fun s _ => hdg s)
    let h_t : ℝ → ℝ := fun t =>
      u.1 * ∑ e ∈ E₁, isingExpect 1 (interpCoupling V E₁ E₂ u.1 s₀ t) (fun _ => u.2)
        (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)))
    have hdh : ∀ t : ℝ, HasDerivAt h_t
        (u.1 ^ 2 * ∑ e ∈ E₁, ∑ f ∈ E₂,
          isingSpinCov 1 (interpCoupling V E₁ E₂ u.1 s₀ t) (fun _ => u.2)
            (Finset.univ.filter (fun x : V => x.1 ∈ f))
            (Finset.univ.filter (fun x : V => x.1 ∈ e))) t := by
      intro t
      have hsum := HasDerivAt.fun_sum (u := E₁)
        (fun e _ => hasDerivAt_isingExpect_t V hE₁ hE₂ hdisj u.1 u.2 s₀ t
          (Finset.univ.filter (fun x : V => x.1 ∈ e)))
      refine (hsum.const_mul u.1).congr_deriv ?_
      rw [← Finset.mul_sum]; ring
    obtain ⟨t₀, ⟨ht₀0, ht₀1⟩, ht₀_eq⟩ := exists_hasDerivAt_eq_slope h_t _ (by norm_num : (0 : ℝ) < 1)
      (fun t _ => (hdh t).continuousAt.continuousWithinAt)
      (fun t _ => hdh t)
    have hdiff_eq : F 0 0 - F 0 1 - F 1 0 + F 1 1 =
        u.1 ^ 2 * ∑ e ∈ E₁, ∑ f ∈ E₂,
          isingSpinCov 1 (interpCoupling V E₁ E₂ u.1 s₀ t₀) (fun _ => u.2)
            (Finset.univ.filter (fun x : V => x.1 ∈ f))
            (Finset.univ.filter (fun x : V => x.1 ∈ e)) := by
      have h1 : g 1 - g 0 = F 0 0 - F 0 1 - F 1 0 + F 1 1 := by dsimp [g]; ring
      have h2 : (g 1 - g 0) / (1 - 0) = g 1 - g 0 := by ring
      have h3 : (h_t 1 - h_t 0) / (1 - 0) = h_t 1 - h_t 0 := by ring
      have h4 : h_t 1 - h_t 0 = u.1 * ∑ e ∈ E₁,
          (isingExpect 1 (interpCoupling V E₁ E₂ u.1 s₀ 1) (fun _ => u.2)
              (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e))) -
            isingExpect 1 (interpCoupling V E₁ E₂ u.1 s₀ 0) (fun _ => u.2)
              (isingSpinProd (Finset.univ.filter (fun x : V => x.1 ∈ e)))) := by
        dsimp [h_t]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      linarith [hs₀_eq, ht₀_eq]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (sq_nonneg u.1)]
    have hJ0 : IsNNCoupling V (interpCoupling V E₁ E₂ u.1 s₀ t₀) :=
      isNNCoupling_interp V E₁ E₂ hu1_pos.le hs₀0.le ht₀0.le
    have hsum_le : |∑ e ∈ E₁, ∑ f ∈ E₂,
        isingSpinCov 1 (interpCoupling V E₁ E₂ u.1 s₀ t₀) (fun _ => u.2)
          (Finset.univ.filter (fun x : V => x.1 ∈ f))
          (Finset.univ.filter (fun x : V => x.1 ∈ e))| ≤
        ∑ e ∈ E₁, ∑ f ∈ E₂, ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset,
          Real.exp (-a * (l1NormZ (i - j) : ℝ)) := by
      calc |∑ e ∈ E₁, ∑ f ∈ E₂, _|
          ≤ ∑ e ∈ E₁, |∑ f ∈ E₂, _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ E₁, ∑ f ∈ E₂, |isingSpinCov 1 (interpCoupling V E₁ E₂ u.1 s₀ t₀) (fun _ => u.2)
              (Finset.univ.filter (fun x : V => x.1 ∈ f))
              (Finset.univ.filter (fun x : V => x.1 ∈ e))| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ E₁, ∑ f ∈ E₂, ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset,
              Real.exp (-a * (l1NormZ (i - j) : ℝ)) := by
            refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun f hf => ?_
            rw [isingSpinCov_comm]
            have hbound := hpart1 _ hJ0
              (Finset.univ.filter (fun x : V => x.1 ∈ e))
              (Finset.univ.filter (fun x : V => x.1 ∈ f))
              (Or.inr (edge_to_finset_card_two (hE₁ he)))
              (Or.inr (edge_to_finset_card_two (hE₂ hf)))
            refine hbound.trans_eq ?_
            rw [sum_edge_to_finset_eq (hE₁ he) (fun i => ∑ j ∈ Finset.univ.filter (fun x : V => x.1 ∈ f),
              Real.exp (-a * (l1NormZ (i - j.1) : ℝ)))]
            refine Finset.sum_congr rfl fun i _ => ?_
            exact sum_edge_to_finset_eq (hE₂ hf) (fun j => Real.exp (-a * (l1NormZ (i - j) : ℝ)))
    have hnonneg : 0 ≤ ∑ e ∈ E₁, ∑ f ∈ E₂, ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset,
        Real.exp (-a * (l1NormZ (i - j) : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    have hβsq : u.1 ^ 2 ≤ β_max ^ 2 := by nlinarith [hu1_pos, huβ.2]
    exact mul_le_mul hβsq hsum_le (abs_nonneg _) (sq_nonneg _)
  -- Part (ii)(b)
  have hpart2b : ∀ (S : Finset (ZLat d)) (B : Finset (V \ S : Finset (ZLat d))),
      (B.card = 1 ∨ B.card = 2) →
      let B_in_V : Finset V := B.attach.image (fun x => ⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩)
      |isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => u.2) (isingSpinProd B) -
       isingExpect 1 (u.1 • nnAdj V) (fun _ => u.2) (isingSpinProd B_in_V)|
        ≤ β_max * ∑ e ∈ incSpatialEdges V S, ∑ i ∈ e.toFinset, ∑ j ∈ B,
            Real.exp (-a * (l1NormZ (i - j.1) : ℝ)) := by
    intro S B hB B_in_V
    let E₁ := incSpatialEdges V S
    have hE₁ : E₁ ⊆ spatialEdges V := Finset.filter_subset _ _
    have hB_inj : Function.Injective (fun x : {y // y ∈ B} => (⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩ : V)) := by
      intro a b hab
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun (p : V) => p.1) hab
    have hB_card : B_in_V.card = B.card := by
      dsimp [B_in_V]
      rw [Finset.card_image_of_injective _ hB_inj, Finset.card_attach]
    have hB_in_V : B_in_V.card = 1 ∨ B_in_V.card = 2 := by rw [hB_card]; exact hB
    -- Use interpCoupling V ∅ E₁ u.1 1 t so t varies E₁ from 0 to 1
    let g : ℝ → ℝ := fun t =>
      isingExpect 1 (interpCoupling V ∅ E₁ u.1 1 t) (fun _ => u.2) (isingSpinProd B_in_V)
    have hdg : ∀ t : ℝ, HasDerivAt g
        (u.1 * ∑ e ∈ E₁, isingSpinCov 1 (interpCoupling V ∅ E₁ u.1 1 t) (fun _ => u.2)
          (Finset.univ.filter (fun x : V => x.1 ∈ e)) B_in_V) t :=
      fun t => hasDerivAt_isingExpect_t V (Finset.empty_subset _) hE₁ (Finset.disjoint_empty_left _)
        u.1 u.2 1 t B_in_V
    obtain ⟨t₀, ⟨ht₀0, ht₀1⟩, ht₀_eq⟩ := exists_hasDerivAt_eq_slope g _ (by norm_num : (0 : ℝ) < 1)
      (fun t _ => (hdg t).continuousAt.continuousWithinAt) (fun t _ => hdg t)
    have hg1 : g 1 = isingExpect 1 (u.1 • nnAdj V) (fun _ => u.2) (isingSpinProd B_in_V) := by
      dsimp [g]; congr 1; ext x y
      simp only [interpCoupling, Finset.notMem_empty, ↓reduceIte, one_mul, Matrix.smul_apply,
        nnAdj, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> rfl
    have hg0 : g 0 = isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => u.2) (isingSpinProd B) := by
      have hJeq : interpCoupling V ∅ E₁ u.1 1 0 = interpCoupling V E₁ ∅ u.1 0 1 := by
        ext x y
        simp only [interpCoupling, Finset.notMem_empty, ↓reduceIte, zero_mul]
      dsimp [g]; rw [hJeq]
      exact (decouple_partition_and_expect V S u.1 u.2).2 B
    have hdiff : isingExpect 1 (u.1 • nnAdj (V \ S)) (fun _ => u.2) (isingSpinProd B) -
        isingExpect 1 (u.1 • nnAdj V) (fun _ => u.2) (isingSpinProd B_in_V) = -(g 1 - g 0) := by
      rw [hg1, hg0]; ring
    rw [hdiff, abs_neg]
    have hg_eq : g 1 - g 0 = u.1 * ∑ e ∈ E₁,
        isingSpinCov 1 (interpCoupling V ∅ E₁ u.1 1 t₀) (fun _ => u.2)
          (Finset.univ.filter (fun x : V => x.1 ∈ e)) B_in_V := by
      have : (g 1 - g 0) / (1 - 0) = g 1 - g 0 := by ring
      linarith [ht₀_eq]
    rw [hg_eq, abs_mul, abs_of_pos hu1_pos]
    have hJ0 : IsNNCoupling V (interpCoupling V ∅ E₁ u.1 1 t₀) :=
      isNNCoupling_interp V ∅ E₁ hu1_pos.le zero_le_one ht₀0.le
    have hsum_le : |∑ e ∈ E₁, isingSpinCov 1 (interpCoupling V ∅ E₁ u.1 1 t₀) (fun _ => u.2)
        (Finset.univ.filter (fun x : V => x.1 ∈ e)) B_in_V| ≤
        ∑ e ∈ E₁, ∑ i ∈ e.toFinset, ∑ j ∈ B, Real.exp (-a * (l1NormZ (i - j.1) : ℝ)) := by
      calc |∑ e ∈ E₁, _|
          ≤ ∑ e ∈ E₁, |isingSpinCov 1 (interpCoupling V ∅ E₁ u.1 1 t₀) (fun _ => u.2)
              (Finset.univ.filter (fun x : V => x.1 ∈ e)) B_in_V| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ E₁, ∑ i ∈ e.toFinset, ∑ j ∈ B, Real.exp (-a * (l1NormZ (i - j.1) : ℝ)) := by
            refine Finset.sum_le_sum fun e he => ?_
            have hbound := hpart1 _ hJ0
              (Finset.univ.filter (fun x : V => x.1 ∈ e)) B_in_V
              (Or.inr (edge_to_finset_card_two (hE₁ he))) hB_in_V
            refine hbound.trans_eq ?_
            rw [sum_edge_to_finset_eq (hE₁ he) (fun i => ∑ j ∈ B_in_V, Real.exp (-a * (l1NormZ (i - j.1) : ℝ)))]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp [B_in_V]
            rw [Finset.sum_image (g := fun x : {y // y ∈ B} => (⟨x.1.1, (Finset.mem_sdiff.mp x.1.2).1⟩ : V))
                (fun a _ b _ h => hB_inj h),
              Finset.sum_attach B (fun j => Real.exp (-a * (l1NormZ (i - j.1) : ℝ)))]
    have hnonneg : 0 ≤ ∑ e ∈ E₁, ∑ i ∈ e.toFinset, ∑ j ∈ B,
        Real.exp (-a * (l1NormZ (i - j.1) : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
    exact mul_le_mul huβ.2 hsum_le (abs_nonneg _) (by linarith)
  -- Part (iii)
  have hpart3 : ∀ (P T : Finset (ZLat d)), P ⊆ V → T ⊆ V →
      (∀ z ∈ P, ∀ y ∈ T, 1 < l1NormZ (z - y)) →
      |Real.log (q_graph V u (P ∪ T) / (q_graph V u P * q_graph V u T))|
        ≤ C_int * ∑ z ∈ P, ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ)) := by
    intro P T hPV hTV hdist
    have hdisjPT : Disjoint P T := by
      refine Finset.disjoint_left.mpr fun z hzP hzT => ?_
      have h := hdist z hzP z hzT
      have h0 : l1NormZ (z - z) = 0 := by simp [l1NormZ]
      omega
    let E₁ := incSpatialEdges V P
    let E₂ := incSpatialEdges V T
    have hE₁ : E₁ ⊆ spatialEdges V := Finset.filter_subset _ _
    have hE₂ : E₂ ⊆ spatialEdges V := Finset.filter_subset _ _
    have hdisjE : Disjoint E₁ E₂ := by
      refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
      rcases (Finset.mem_filter.mp he1).2 with ⟨z, hzP, hze⟩
      rcases (Finset.mem_filter.mp he2).2 with ⟨y, hyT, hye⟩
      have heV := hE₁ he1
      unfold spatialEdges at heV
      rw [Finset.mem_image] at heV
      rcases heV with ⟨⟨x₁, x₂⟩, hx, rfl⟩
      have hnn : isNearestNeighbor x₁ x₂ := (Finset.mem_filter.mp hx).2
      rw [Sym2.mem_iff] at hze hye
      have hle1 : l1NormZ (z - y) ≤ 1 := by
        rcases hze with rfl | rfl <;> rcases hye with rfl | rfl
        · simp [l1NormZ]
        · exact hnn.le
        · exact (isNearestNeighbor_symm hnn).le
        · simp [l1NormZ]
      have hgt1 := hdist z hzP y hyT
      omega
    have hE_union : E₁ ∪ E₂ = incSpatialEdges V (P ∪ T) := by
      ext e
      simp only [E₁, E₂, incSpatialEdges, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨heV, v, hvP, hve⟩ | ⟨heV, v, hvT, hve⟩)
        · exact ⟨heV, v, Or.inl hvP, hve⟩
        · exact ⟨heV, v, Or.inr hvT, hve⟩
      · rintro ⟨heV, v, hvP | hvT, hve⟩
        · exact Or.inl ⟨heV, v, hvP, hve⟩
        · exact Or.inr ⟨heV, v, hvT, hve⟩
    -- Express log q_graph via Z_tilde and decouple_partition_and_expect
    have hZ_pos : ∀ W : Finset (ZLat d), ∀ J : Matrix W W ℝ, 0 < Z_tilde W J u.2 :=
      fun W J => mul_pos (pow_pos (by norm_num) _) (isingPartition_pos _ _ _)
    have hq_pos : ∀ S : Finset (ZLat d), 0 < q_graph V u S := fun S =>
      sq_pos_of_pos (div_pos (hZ_pos _ _) (hZ_pos _ _))
    have hlog_q : ∀ S : Finset (ZLat d), S ⊆ V →
        (1 / 2 : ℝ) * Real.log (q_graph V u S) =
          Real.log (Z_tilde V (interpCoupling V (incSpatialEdges V S) ∅ u.1 0 1) u.2) -
          Real.log (Z_tilde V (u.1 • nnAdj V) u.2) - (S.card : ℝ) * Real.log (Real.cosh u.2) := by
      intro S hSV
      have hdec := (decouple_partition_and_expect V S u.1 u.2).1
      rw [Finset.inter_eq_right.mpr hSV] at hdec
      unfold q_graph
      rw [Real.log_pow, Real.log_div (hZ_pos _ _).ne' (hZ_pos _ _).ne']
      have hlog_dec := congrArg Real.log hdec
      rw [Real.log_mul (pow_pos (Real.cosh_pos u.2) _).ne' (hZ_pos _ _).ne', Real.log_pow] at hlog_dec
      push_cast at hlog_dec ⊢
      linarith
    let F : ℝ → ℝ → ℝ := fun s t => Real.log (Z_tilde V (interpCoupling V E₁ E₂ u.1 s t) u.2)
    have hF11 : F 1 1 = Real.log (Z_tilde V (u.1 • nnAdj V) u.2) := by
      dsimp [F]; congr 2; ext x y
      simp only [interpCoupling, one_mul, Matrix.smul_apply, nnAdj, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> rfl
    have hF01 : F 0 1 = Real.log (Z_tilde V (interpCoupling V E₁ ∅ u.1 0 1) u.2) := by
      dsimp [F]; congr 2; ext x y
      simp only [interpCoupling, Finset.notMem_empty, ↓reduceIte, zero_mul, one_mul]
      split_ifs <;> rfl
    have hF10 : F 1 0 = Real.log (Z_tilde V (interpCoupling V E₂ ∅ u.1 0 1) u.2) := by
      dsimp [F]; congr 2; ext x y
      simp only [interpCoupling, Finset.notMem_empty, ↓reduceIte, zero_mul, one_mul]
      by_cases hnn : isNearestNeighbor x.1 y.1
      · rw [if_pos hnn, if_pos hnn]
        by_cases h1 : s(x.1, y.1) ∈ E₁
        · have h2 : s(x.1, y.1) ∉ E₂ := Finset.disjoint_left.mp hdisjE h1
          simp [h1, h2]
        · by_cases h2 : s(x.1, y.1) ∈ E₂ <;> simp [h1, h2]
      · rw [if_neg hnn, if_neg hnn]
    have hF00 : F 0 0 = Real.log (Z_tilde V (interpCoupling V (incSpatialEdges V (P ∪ T)) ∅ u.1 0 1) u.2) := by
      dsimp [F]; congr 2; ext x y
      rw [← hE_union]
      simp only [interpCoupling, Finset.notMem_empty, ↓reduceIte, zero_mul, Finset.mem_union]
      by_cases hnn : isNearestNeighbor x.1 y.1
      · rw [if_pos hnn, if_pos hnn]
        by_cases h1 : s(x.1, y.1) ∈ E₁ <;> by_cases h2 : s(x.1, y.1) ∈ E₂ <;> simp [h1, h2]
      · rw [if_neg hnn, if_neg hnn]
    have hident : Real.log (q_graph V u (P ∪ T) / (q_graph V u P * q_graph V u T)) =
        2 * (F 0 0 - F 0 1 - F 1 0 + F 1 1) := by
      rw [Real.log_div (hq_pos _).ne' (mul_pos (hq_pos _) (hq_pos _)).ne',
        Real.log_mul (hq_pos _).ne' (hq_pos _).ne']
      have h1 := hlog_q (P ∪ T) (Finset.union_subset hPV hTV)
      have h2 := hlog_q P hPV
      have h3 := hlog_q T hTV
      have hcard : ((P ∪ T).card : ℝ) = (P.card : ℝ) + (T.card : ℝ) := by
        rw [Finset.card_union_of_disjoint hdisjPT]; push_cast; rfl
      rw [← hF00, ← hF11, hcard] at h1
      rw [← hF01, ← hF11] at h2
      rw [← hF10, ← hF11] at h3
      linarith [h1, h2, h3]
    rw [hident, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2a := hpart2a E₁ E₂ hE₁ hE₂ hdisjE
    -- Bound ∑_{e ∈ E₁, f ∈ E₂, i ∈ e, j ∈ f} exp(-a |i - j|₁)
    have hstep_tri : ∀ e ∈ spatialEdges V, ∀ z ∈ e.toFinset, ∀ j : ZLat d,
        ∑ i ∈ e.toFinset, Real.exp (-a * (l1NormZ (i - j) : ℝ)) ≤
          (1 + Real.exp a) * Real.exp (-a * (l1NormZ (z - j) : ℝ)) := by
      intro e he z hz j
      unfold spatialEdges at he
      rw [Finset.mem_image] at he
      rcases he with ⟨⟨x, y⟩, hxy, rfl⟩
      have hnn : isNearestNeighbor x y := (Finset.mem_filter.mp hxy).2
      have hne : x ≠ y := (Finset.mem_offDiag.mp (Finset.mem_filter.mp hxy).1).2.2
      have hto : (s(x, y) : Sym2 (ZLat d)).toFinset = {x, y} := by ext w; simp [Sym2.mem_toFinset]
      rw [hto] at hz ⊢
      rw [Finset.sum_pair hne]
      have htri : ∀ p q : ZLat d, isNearestNeighbor p q →
          Real.exp (-a * (l1NormZ (q - j) : ℝ)) ≤ Real.exp a * Real.exp (-a * (l1NormZ (p - j) : ℝ)) := by
        intro p q hpq
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have htriZ : l1NormZ (p - j) ≤ l1NormZ (p - q) + l1NormZ (q - j) := by
          unfold l1NormZ
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun k _ => ?_
          have : (p - j) k = (p - q) k + (q - j) k := by simp only [Pi.sub_apply]; ring
          rw [this]; exact Int.natAbs_add_le _ _
        have hpq1 : l1NormZ (p - q) = 1 := hpq
        have hleR : (l1NormZ (p - j) : ℝ) ≤ 1 + (l1NormZ (q - j) : ℝ) := by exact_mod_cast (hpq1 ▸ htriZ)
        nlinarith [ha_pos]
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzx | hzy
      · rw [hzx]; have := htri x y hnn; linarith
      · rw [hzy]; have := htri y x (isNearestNeighbor_symm hnn); linarith
    have hbound_sum : ∑ e ∈ E₁, ∑ f ∈ E₂, ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset,
        Real.exp (-a * (l1NormZ (i - j) : ℝ)) ≤
        4 * (d : ℝ) ^ 2 * (1 + Real.exp a) ^ 2 *
          ∑ z ∈ P, ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ)) := by
      -- For each e ∈ E₁ choose z ∈ P ∩ e, and for each f ∈ E₂ choose y ∈ T ∩ f
      have hE₁_sub : E₁ ⊆ P.biUnion (fun z => (spatialEdges V).filter (fun e => z ∈ e)) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heV, ⟨z, hzP, hze⟩⟩
        exact Finset.mem_biUnion.mpr ⟨z, hzP, Finset.mem_filter.mpr ⟨heV, hze⟩⟩
      have hE₂_sub : E₂ ⊆ T.biUnion (fun y => (spatialEdges V).filter (fun f => y ∈ f)) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfV, ⟨y, hyT, hyf⟩⟩
        exact Finset.mem_biUnion.mpr ⟨y, hyT, Finset.mem_filter.mpr ⟨hfV, hyf⟩⟩
      have hterm_nn : ∀ e f : Sym2 (ZLat d),
          0 ≤ ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset, Real.exp (-a * (l1NormZ (i - j) : ℝ)) :=
        fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
      calc ∑ e ∈ E₁, ∑ f ∈ E₂, ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset,
              Real.exp (-a * (l1NormZ (i - j) : ℝ))
          ≤ ∑ e ∈ P.biUnion (fun z => (spatialEdges V).filter (fun e => z ∈ e)),
              ∑ f ∈ T.biUnion (fun y => (spatialEdges V).filter (fun f => y ∈ f)),
                ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset, Real.exp (-a * (l1NormZ (i - j) : ℝ)) := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hE₁_sub
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => hterm_nn _ _)).trans ?_
            refine Finset.sum_le_sum fun e _ =>
              Finset.sum_le_sum_of_subset_of_nonneg hE₂_sub (fun _ _ _ => hterm_nn _ _)
        _ ≤ ∑ z ∈ P, ∑ e ∈ (spatialEdges V).filter (fun e => z ∈ e),
              ∑ y ∈ T, ∑ f ∈ (spatialEdges V).filter (fun f => y ∈ f),
                ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset, Real.exp (-a * (l1NormZ (i - j) : ℝ)) := by
            refine (sum_biUnion_le_sum P _ _
              (fun _ => Finset.sum_nonneg fun _ _ => hterm_nn _ _)).trans ?_
            refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun e _ =>
              sum_biUnion_le_sum T _ _ (fun _ => hterm_nn _ _)
        _ ≤ ∑ z ∈ P, ∑ e ∈ (spatialEdges V).filter (fun e => z ∈ e),
              ∑ y ∈ T, ∑ f ∈ (spatialEdges V).filter (fun f => y ∈ f),
                ((1 + Real.exp a) ^ 2 * Real.exp (-a * (l1NormZ (z - y) : ℝ))) := by
            refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun e he =>
              Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun f hf => ?_
            have heV : e ∈ spatialEdges V := (Finset.mem_filter.mp he).1
            have hze : z ∈ e.toFinset := Sym2.mem_toFinset.mpr (Finset.mem_filter.mp he).2
            have hfV : f ∈ spatialEdges V := (Finset.mem_filter.mp hf).1
            have hyf : y ∈ f.toFinset := Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hf).2
            calc ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset, Real.exp (-a * (l1NormZ (i - j) : ℝ))
                = ∑ j ∈ f.toFinset, ∑ i ∈ e.toFinset, Real.exp (-a * (l1NormZ (i - j) : ℝ)) :=
                  Finset.sum_comm
              _ ≤ ∑ j ∈ f.toFinset, (1 + Real.exp a) * Real.exp (-a * (l1NormZ (z - j) : ℝ)) :=
                  Finset.sum_le_sum fun j _ => hstep_tri e heV z hze j
              _ = (1 + Real.exp a) * ∑ j ∈ f.toFinset, Real.exp (-a * (l1NormZ (j - z) : ℝ)) := by
                  rw [← Finset.mul_sum]; congr 1
                  refine Finset.sum_congr rfl fun j _ => ?_
                  have hsym : l1NormZ (z - j) = l1NormZ (j - z) := by
                    unfold l1NormZ
                    refine Finset.sum_congr rfl fun k _ => by
                      rw [Pi.sub_apply, Pi.sub_apply, ← Int.natAbs_neg, neg_sub]
                  rw [hsym]
              _ ≤ (1 + Real.exp a) * ((1 + Real.exp a) * Real.exp (-a * (l1NormZ (y - z) : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hstep_tri f hfV y hyf z) (by positivity)
              _ = (1 + Real.exp a) ^ 2 * Real.exp (-a * (l1NormZ (z - y) : ℝ)) := by
                  have hsym : l1NormZ (y - z) = l1NormZ (z - y) := by
                    unfold l1NormZ
                    refine Finset.sum_congr rfl fun k _ => by
                      rw [Pi.sub_apply, Pi.sub_apply, ← Int.natAbs_neg, neg_sub]
                  rw [hsym]; ring
        _ ≤ 4 * (d : ℝ) ^ 2 * (1 + Real.exp a) ^ 2 *
              ∑ z ∈ P, ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul]
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun z _ => ?_
            have hcz : (((spatialEdges V).filter (fun e => z ∈ e)).card : ℝ) ≤ 2 * (d : ℝ) := by
              exact_mod_cast card_inc_edges_at_vertex_le V z
            have hsum_y_le : ∑ y ∈ T, (((spatialEdges V).filter (fun f => y ∈ f)).card : ℝ) *
                ((1 + Real.exp a) ^ 2 * Real.exp (-a * (l1NormZ (z - y) : ℝ))) ≤
                (2 * (d : ℝ)) * (1 + Real.exp a) ^ 2 * ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun y _ => ?_
              have hcy : (((spatialEdges V).filter (fun f => y ∈ f)).card : ℝ) ≤ 2 * (d : ℝ) := by
                exact_mod_cast card_inc_edges_at_vertex_le V y
              have hpos : 0 ≤ (1 + Real.exp a) ^ 2 * Real.exp (-a * (l1NormZ (z - y) : ℝ)) := by positivity
              calc (((spatialEdges V).filter (fun f => y ∈ f)).card : ℝ) *
                    ((1 + Real.exp a) ^ 2 * Real.exp (-a * (l1NormZ (z - y) : ℝ)))
                  ≤ (2 * (d : ℝ)) * ((1 + Real.exp a) ^ 2 * Real.exp (-a * (l1NormZ (z - y) : ℝ))) :=
                    mul_le_mul_of_nonneg_right hcy hpos
                _ = 2 * (d : ℝ) * (1 + Real.exp a) ^ 2 * Real.exp (-a * (l1NormZ (z - y) : ℝ)) := by ring
            have hnn_y : 0 ≤ ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ)) :=
              Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
            calc (((spatialEdges V).filter (fun e => z ∈ e)).card : ℝ) *
                  ∑ y ∈ T, (((spatialEdges V).filter (fun f => y ∈ f)).card : ℝ) *
                    ((1 + Real.exp a) ^ 2 * Real.exp (-a * (l1NormZ (z - y) : ℝ)))
                ≤ (2 * (d : ℝ)) * ((2 * (d : ℝ)) * (1 + Real.exp a) ^ 2 *
                    ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ))) :=
                  mul_le_mul hcz hsum_y_le
                    (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
              _ = 4 * (d : ℝ) ^ 2 * (1 + Real.exp a) ^ 2 *
                    ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ)) := by ring
    calc 2 * |F 0 0 - F 0 1 - F 1 0 + F 1 1|
        ≤ 2 * (β_max ^ 2 * ∑ e ∈ E₁, ∑ f ∈ E₂, ∑ i ∈ e.toFinset, ∑ j ∈ f.toFinset,
            Real.exp (-a * (l1NormZ (i - j) : ℝ))) :=
          mul_le_mul_of_nonneg_left h2a (by norm_num)
      _ ≤ 2 * (β_max ^ 2 * (4 * (d : ℝ) ^ 2 * (1 + Real.exp a) ^ 2 *
            ∑ z ∈ P, ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound_sum (sq_nonneg _)) (by norm_num)
      _ = C_int * ∑ z ∈ P, ∑ y ∈ T, Real.exp (-a * (l1NormZ (z - y) : ℝ)) := by
          dsimp [C_int]; ring
  exact ⟨hpart1, hpart2a, hpart2b, hpart3⟩

end IsingAnalyticMass
