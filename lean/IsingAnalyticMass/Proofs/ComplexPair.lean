-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core
public import IsingAnalyticMass.Proofs.TwoConstants
public import IsingAnalyticMass.Proofs.LeeYang
import IsingAnalyticMass.External.IsingModel

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

@[expose] public section

/-!
# Proposition 2.3 (`lee:main`): Complex-Parameter Analyticity and Exponential Decay of `G_u(x)`
-/

namespace IsingAnalyticMass

open Filter Topology ProbabilityTheory Complex Set
open scoped BigOperators

/-! ### Part 1: Coordinate and Euclidean Norm Helpers -/

private lemma norm_coord_le_l2NormC {k : ℕ} (v : CVec k) (i : Fin k) :
    ‖v i‖ ≤ l2NormC v := by
  unfold l2NormC
  rw [← Real.sqrt_sq (norm_nonneg (v i))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin k => ‖v j‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private lemma pi_norm_le_l2NormC {k : ℕ} (v : CVec k) :
    ‖v‖ ≤ l2NormC v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (norm_coord_le_l2NormC v)

private lemma abs_coord_le_l2NormR {k : ℕ} (v : RVec k) (i : Fin k) :
    |v i| ≤ l2NormR v := by
  unfold l2NormR
  rw [← Real.sqrt_sq (abs_nonneg (v i)), sq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j : Fin k => (v j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private lemma l2NormR_reVec_sub_le {k : ℕ} (u : CVec k) (a : RVec k) :
    l2NormR (reVec u - a) ≤ l2NormC (u - rToC a) := by
  unfold l2NormR l2NormC
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Pi.sub_apply, reVec, rToC, Complex.normSq_apply,
    Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  nlinarith [sq_nonneg (u i).im]

private lemma l2NormR_imVec_le {k : ℕ} (u : CVec k) (a : RVec k) :
    l2NormR (imVec u) ≤ l2NormC (u - rToC a) := by
  unfold l2NormR l2NormC
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Pi.sub_apply, imVec, rToC, Complex.normSq_apply,
    Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  nlinarith [sq_nonneg ((u i).re - a i)]

private lemma l2NormC_rToC_sub {k : ℕ} (v a : RVec k) :
    l2NormC (rToC v - rToC a) = l2NormR (v - a) := by
  unfold l2NormC l2NormR rToC
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  rw [show ((v i : ℂ) - (a i : ℂ)) = ((v i - a i : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sum_sq_le_sq_sum_of_nonneg {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hih := ih hfs
    nlinarith

private lemma l2NormR_zToR_le_l1NormZ {d : ℕ} (x : ZLat d) :
    l2NormR (zToR x) ≤ (l1NormZ x : ℝ) := by
  unfold l2NormR l1NormZ zToR
  rw [Nat.cast_sum, ← Real.sqrt_sq (Finset.sum_nonneg fun i _ => Nat.cast_nonneg (x i).natAbs)]
  apply Real.sqrt_le_sqrt
  have h1 : ∑ i : Fin d, ((x i : ℝ)) ^ 2 = ∑ i : Fin d, (((x i).natAbs : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize hn : (x i).natAbs = m
    rcases Int.natAbs_eq (x i) with h | h
    · rw [hn] at h
      rw [h]; push_cast; rfl
    · rw [hn] at h
      rw [h]; push_cast; ring
  rw [h1]
  exact sum_sq_le_sq_sum_of_nonneg Finset.univ (fun i => ((x i).natAbs : ℝ))
    (fun i _ => Nat.cast_nonneg _)

/-! ### Part 2: Spin-Flip Symmetry and Real-Complex Finite-Volume Bridge -/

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

private lemma isingBoltzmannWeight_neg_field_flipConfig {V : Type*} [Fintype V]
    (J : Matrix V V ℝ) (h : ℝ) (ω : V → Bool) :
    isingBoltzmannWeight 1 J (fun _ => -h) (flipConfig ω) =
      isingBoltzmannWeight 1 J (fun _ => h) ω := by
  simp only [isingBoltzmannWeight_def, isingHamiltonian_def, isingSpin_flipConfig]
  congr 1
  have h1 : (∑ i : V, ∑ j : V, J i j * -isingSpin (ω i) * -isingSpin (ω j)) =
      ∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ i : V, -h * -isingSpin (ω i)) = ∑ i : V, h * isingSpin (ω i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]

lemma G_box_neg_field (d n : ℕ) (β h : ℝ) (x : ZLat d) :
    G_box d n (β, -h) x = G_box d n (β, h) x := by
  unfold G_box
  split_ifs with hx
  · let V := box d n
    let J : Matrix V V ℝ := β • nnAdj V
    let x0 : V := ⟨0, hx.1⟩
    let xx : V := ⟨x, hx.2⟩
    let flipEquiv : (V → Bool) ≃ (V → Bool) :=
      ⟨flipConfig, flipConfig, flipConfig_flipConfig, flipConfig_flipConfig⟩
    have hZ : isingPartition 1 J (fun _ => -h) = isingPartition 1 J (fun _ => h) := by
      rw [isingPartition_eq_pi_sum, isingPartition_eq_pi_sum]
      rw [← Fintype.sum_equiv flipEquiv _ (isingBoltzmannWeight 1 J (fun _ => -h)) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun ω _ => isingBoltzmannWeight_neg_field_flipConfig J h ω
    have hpair : isingExpect 1 J (fun _ => -h)
          (fun ω => isingSpinProd {x0} ω * isingSpinProd {xx} ω) =
        isingExpect 1 J (fun _ => h)
          (fun ω => isingSpinProd {x0} ω * isingSpinProd {xx} ω) := by
      rw [isingExpect_eq_pi_sum, isingExpect_eq_pi_sum, hZ]
      congr 1
      rw [← Fintype.sum_equiv flipEquiv _
        (fun ω => isingBoltzmannWeight 1 J (fun _ => -h) ω *
          (isingSpinProd {x0} ω * isingSpinProd {xx} ω)) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp [flipEquiv]
      rw [isingBoltzmannWeight_neg_field_flipConfig J h ω]
      simp only [isingSpinProd_singleton, isingSpin_flipConfig]
      ring
    have hsingle : ∀ v : V,
        isingExpect 1 J (fun _ => -h) (isingSpinProd {v}) =
          -isingExpect 1 J (fun _ => h) (isingSpinProd {v}) := by
      intro v
      rw [isingExpect_eq_pi_sum, isingExpect_eq_pi_sum, hZ, ← neg_div]
      congr 1
      rw [← Finset.sum_neg_distrib]
      rw [← Fintype.sum_equiv flipEquiv _
        (fun ω => isingBoltzmannWeight 1 J (fun _ => -h) ω * isingSpinProd {v} ω) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp [flipEquiv]
      rw [isingBoltzmannWeight_neg_field_flipConfig J h ω]
      simp only [isingSpinProd_singleton, isingSpin_flipConfig]
      ring
    change isingSpinCov 1 J (fun _ => -h) {x0} {xx} = isingSpinCov 1 J (fun _ => h) {x0} {xx}
    rw [isingSpinCov_def, isingSpinCov_def, hpair, hsingle x0, hsingle xx]
    ring
  · rfl

lemma G_inf_neg_field (d : ℕ) (β h : ℝ) (x : ZLat d) :
    G_inf d (β, -h) x = G_inf d (β, h) x := by
  unfold G_inf
  simp_rw [G_box_neg_field]

private lemma complex_boltzmann_eq_ofReal {d : ℕ} (V : Finset (ZLat d))
    (β h : ℝ) (σ : V → Bool) :
    Complex.exp ((∑ e ∈ (inducedNN V).edgeFinset, (β : ℂ) * spinEdgeC e σ) +
        ∑ a : V, (h : ℂ) * (isingSpin (σ a) : ℂ)) =
      (isingBoltzmannWeight 1 (β • nnAdj V) (fun _ => h) σ : ℂ) := by
  set G := inducedNN V
  let pairs : Finset (V × V) := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)
  have hdouble : ∑ a : V, ∑ b : V, (β • nnAdj V) a b * isingSpin (σ a) * isingSpin (σ b) =
      ∑ p ∈ pairs, β * isingSpin (σ p.1) * isingSpin (σ p.2) := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    change ((β * if isNearestNeighbor p.1.1 p.2.1 then 1 else 0) *
      isingSpin (σ p.1) * isingSpin (σ p.2)) =
      if isNearestNeighbor p.1.1 p.2.1 then β * isingSpin (σ p.1) * isingSpin (σ p.2) else 0
    split_ifs <;> ring
  have hmap : ∀ p ∈ pairs, s(p.1, p.2) ∈ G.edgeFinset := by
    intro p hp
    have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    exact G.mem_edgeFinset.mpr hadj
  have hedges : (((1 / 2 : ℝ) * ∑ a : V, ∑ b : V,
        (β • nnAdj V) a b * isingSpin (σ a) * isingSpin (σ b) : ℝ) : ℂ) =
      ∑ e ∈ G.edgeFinset, (β : ℂ) * spinEdgeC e σ := by
    rw [hdouble, ← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeFinset.mp he
      have hab : a ≠ b := G.ne_of_adj hadj
      have hfib : pairs.filter (fun p : V × V => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, pairs, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, hxy⟩
          exact hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨G.adj_symm hadj, Or.inr ⟨rfl, rfl⟩⟩
      have hto : (s(a, b) : Sym2 V).toFinset = {a, b} := by
        ext z; simp [Sym2.mem_toFinset]
      rw [hfib, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1)]
      unfold spinEdgeC
      rw [hto, Finset.prod_pair hab]
      push_cast
      ring
  rw [isingBoltzmannWeight_def, isingHamiltonian_def, Complex.ofReal_exp]
  congr 1
  have hneg : (-1 * (-(1 / 2 : ℝ) * (∑ i : V, ∑ j : V,
        (β • nnAdj V) i j * isingSpin (σ i) * isingSpin (σ j)) -
      ∑ i : V, h * isingSpin (σ i))) =
      (1 / 2 : ℝ) * (∑ i : V, ∑ j : V,
        (β • nnAdj V) i j * isingSpin (σ i) * isingSpin (σ j)) +
      ∑ i : V, h * isingSpin (σ i) := by ring
  rw [hneg, Complex.ofReal_add, ← hedges]
  push_cast
  rfl

private lemma complexExpect_eq_ofReal {d : ℕ} (V : Finset (ZLat d))
    (β h : ℝ) (f : (V → Bool) → ℝ) :
    complexExpect (inducedNN V) (fun _ => (β : ℂ)) (fun _ => (h : ℂ)) (fun σ => (f σ : ℂ)) =
      (isingExpect 1 (β • nnAdj V) (fun _ => h) f : ℂ) := by
  have hZ : complexPartition (inducedNN V) (fun _ => (β : ℂ)) (fun _ => (h : ℂ)) =
      (isingPartition 1 (β • nnAdj V) (fun _ => h) : ℂ) := by
    unfold complexPartition
    rw [isingPartition_eq_pi_sum]
    push_cast
    refine Finset.sum_congr rfl fun σ _ => complex_boltzmann_eq_ofReal V β h σ
  unfold complexExpect
  rw [hZ, isingExpect_eq_pi_sum, Complex.ofReal_div, div_eq_inv_mul]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [complex_boltzmann_eq_ofReal V β h σ, mul_comm]

private lemma G_box_complex_ofReal (d n : ℕ) (u : ℝ × ℝ) (x : ZLat d) :
    G_box_complex d n ((u.1 : ℂ), (u.2 : ℂ)) x = (G_box d n u x : ℂ) := by
  unfold G_box_complex G_box
  split_ifs with hx
  · let V := box d n
    let x0 : V := ⟨0, hx.1⟩
    let xx : V := ⟨x, hx.2⟩
    have h1 : complexExpect (inducedNN V) (fun _ => (u.1 : ℂ)) (fun _ => (u.2 : ℂ))
          (fun σ => (isingSpin (σ x0) : ℂ) * (isingSpin (σ xx) : ℂ)) =
        (isingExpect 1 (u.1 • nnAdj V) (fun _ => u.2)
          (fun ω => isingSpinProd {x0} ω * isingSpinProd {xx} ω) : ℂ) := by
      simpa [isingSpinProd_singleton] using
        complexExpect_eq_ofReal V u.1 u.2 (fun ω => isingSpinProd {x0} ω * isingSpinProd {xx} ω)
    have h2 : complexExpect (inducedNN V) (fun _ => (u.1 : ℂ)) (fun _ => (u.2 : ℂ))
          (fun σ => (isingSpin (σ x0) : ℂ)) =
        (isingExpect 1 (u.1 • nnAdj V) (fun _ => u.2) (isingSpinProd {x0}) : ℂ) := by
      simpa [isingSpinProd_singleton] using
        complexExpect_eq_ofReal V u.1 u.2 (isingSpinProd {x0})
    have h3 : complexExpect (inducedNN V) (fun _ => (u.1 : ℂ)) (fun _ => (u.2 : ℂ))
          (fun σ => (isingSpin (σ xx) : ℂ)) =
        (isingExpect 1 (u.1 • nnAdj V) (fun _ => u.2) (isingSpinProd {xx}) : ℂ) := by
      simpa [isingSpinProd_singleton] using
        complexExpect_eq_ofReal V u.1 u.2 (isingSpinProd {xx})
    change complexExpect (inducedNN V) (fun _ => (u.1 : ℂ)) (fun _ => (u.2 : ℂ))
          (fun σ => (isingSpin (σ x0) : ℂ) * (isingSpin (σ xx) : ℂ)) -
        complexExpect (inducedNN V) (fun _ => (u.1 : ℂ)) (fun _ => (u.2 : ℂ))
          (fun σ => (isingSpin (σ x0) : ℂ)) *
        complexExpect (inducedNN V) (fun _ => (u.1 : ℂ)) (fun _ => (u.2 : ℂ))
          (fun σ => (isingSpin (σ xx) : ℂ)) =
      (isingSpinCov 1 (u.1 • nnAdj V) (fun _ => u.2) {x0} {xx} : ℂ)
    rw [isingSpinCov_def, Complex.ofReal_sub, Complex.ofReal_mul, h1, h2, h3]
  · exact Complex.ofReal_zero.symm

/-! ### Part 3: Degree Bound, Lee–Yang Single-Spin Bound, and Cauchy Covariance Estimate -/

private def stepVec {d : ℕ} (z : ZLat d) (i : Fin d) (s : ℤ) : ZLat d :=
  fun j => if j = i then z j + s else z j

lemma degree_inducedNN_le {d : ℕ} (V : Finset (ZLat d)) (v : V) :
    (inducedNN V).degree v ≤ 2 * d := by
  let neighSet : Finset (ZLat d) :=
    (Finset.univ : Finset (Fin d)).biUnion fun i =>
      {stepVec v.1 i 1, stepVec v.1 i (-1)}
  have hneigh_card : neighSet.card ≤ 2 * d := by
    calc neighSet.card
        ≤ ∑ i : Fin d, ({stepVec v.1 i 1, stepVec v.1 i (-1)} : Finset (ZLat d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin d, 2 := Finset.sum_le_sum fun i _ =>
          (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
      _ = 2 * d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hsub : ((inducedNN V).neighborFinset v).image Subtype.val ⊆ neighSet := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    have hnn : isNearestNeighbor v.1 u.1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    unfold isNearestNeighbor l1NormZ at hnn
    simp only [Pi.sub_apply] at hnn
    have hex : ∃ i : Fin d, (v.1 i - u.1 i).natAbs = 1 := by
      by_contra hnone
      push Not at hnone
      have hpos : ∃ i : Fin d, 0 < (v.1 i - u.1 i).natAbs := by
        by_contra hall
        push Not at hall
        have : ∑ i : Fin d, (v.1 i - u.1 i).natAbs = 0 :=
          Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      rcases hpos with ⟨i, hi⟩
      have hge2 : 2 ≤ (v.1 i - u.1 i).natAbs := by have := hnone i; omega
      have hle_sum := Finset.single_le_sum (f := fun j : Fin d => (v.1 j - u.1 j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rcases hex with ⟨i, hi⟩
    have hothers : ∀ j : Fin d, j ≠ i → u.1 j = v.1 j := by
      intro j hji
      have hsum2 : (v.1 i - u.1 i).natAbs + (v.1 j - u.1 j).natAbs ≤
          ∑ k : Fin d, (v.1 k - u.1 k).natAbs := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun k : Fin d => (v.1 k - u.1 k).natAbs)
          (Finset.subset_univ ({i, j} : Finset (Fin d))) (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair hji.symm] at hle
        exact hle
      have hj0 : (v.1 j - u.1 j).natAbs = 0 := by omega
      have : v.1 j - u.1 j = 0 := Int.natAbs_eq_zero.mp hj0
      omega
    have hcases : u.1 i = v.1 i + 1 ∨ u.1 i = v.1 i - 1 := by
      rcases Int.natAbs_eq (v.1 i - u.1 i) with h | h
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
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective]
  exact (Finset.card_le_card hsub).trans hneigh_card

private lemma complexExpect_spin_eq_leeYangPoly_div {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β_edge : Sym2 V → ℂ) (h : V → ℂ) (v : V)
    (_hP : leeYangPoly G (fun e => Complex.exp (-2 * β_edge e))
      (fun w => Complex.exp (-2 * h w)) ≠ 0) :
    complexExpect G β_edge h (fun σ => (isingSpin (σ v) : ℂ)) =
      leeYangPoly G (fun e => Complex.exp (-2 * β_edge e))
        (Function.update (fun w => Complex.exp (-2 * h w)) v (-Complex.exp (-2 * h v))) /
      leeYangPoly G (fun e => Complex.exp (-2 * β_edge e))
        (fun w => Complex.exp (-2 * h w)) := by
  let c : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.I
  let h' : V → ℂ := Function.update h v (h v + c)
  have hexp_c : Complex.exp c = Complex.I := by
    dsimp [c]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_c_spin : ∀ b : Bool,
      Complex.exp (c * (isingSpin b : ℂ)) = Complex.I * (isingSpin b : ℂ) := by
    intro b
    dsimp [c]
    cases b
    · simp only [isingSpin_false, Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one]
      rw [show -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
            ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    · simp only [isingSpin_true, Complex.ofReal_one, mul_one]
      exact hexp_c
  have hpart_shift : complexPartition G β_edge h' =
      Complex.I * ∑ σ : V → Bool,
        (isingSpin (σ v) : ℂ) * Complex.exp ((∑ e ∈ G.edgeFinset, β_edge e * spinEdgeC e σ) +
          ∑ w : V, h w * (isingSpin (σ w) : ℂ)) := by
    unfold complexPartition
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsum_w : ∑ w : V, h' w * (isingSpin (σ w) : ℂ) =
        (∑ w : V, h w * (isingSpin (σ w) : ℂ)) + c * (isingSpin (σ v) : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun w => h' w * (isingSpin (σ w) : ℂ)) (Finset.mem_univ v),
          ← Finset.add_sum_erase Finset.univ (fun w => h w * (isingSpin (σ w) : ℂ)) (Finset.mem_univ v)]
      have herase : ∑ w ∈ Finset.univ.erase v, h' w * (isingSpin (σ w) : ℂ) =
          ∑ w ∈ Finset.univ.erase v, h w * (isingSpin (σ w) : ℂ) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        simp [h', hwv]
      rw [herase]
      simp only [h', Function.update_self]
      ring
    rw [hsum_w, ← add_assoc, Complex.exp_add, hexp_c_spin (σ v)]
    ring
  have hsum_h' : ∑ w : V, h' w = (∑ w : V, h w) + c := by
    rw [← Finset.add_sum_erase Finset.univ h' (Finset.mem_univ v),
        ← Finset.add_sum_erase Finset.univ h (Finset.mem_univ v)]
    have herase : ∑ w ∈ Finset.univ.erase v, h' w = ∑ w ∈ Finset.univ.erase v, h w := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp [h', (Finset.mem_erase.mp hw).1]
    rw [herase]
    simp only [h', Function.update_self]
    ring
  have hz' : (fun w : V => Complex.exp (-2 * h' w)) =
      Function.update (fun w : V => Complex.exp (-2 * h w)) v (-Complex.exp (-2 * h v)) := by
    funext w
    by_cases hw : w = v
    · subst hw
      simp only [h', Function.update_self]
      have h2c : -2 * (h w + c) = -2 * h w + ((-Real.pi : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      rw [h2c, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
      simp
    · simp [h', hw]
  have hly_h' := complexPartition_eq_exp_mul_leeYangPoly G β_edge h'
  rw [hpart_shift, hsum_h', ← add_assoc, Complex.exp_add, hexp_c, hz'] at hly_h'
  have hnum_eq : (∑ σ : V → Bool,
        (isingSpin (σ v) : ℂ) * Complex.exp ((∑ e ∈ G.edgeFinset, β_edge e * spinEdgeC e σ) +
          ∑ w : V, h w * (isingSpin (σ w) : ℂ))) =
      Complex.exp ((∑ e ∈ G.edgeFinset, β_edge e) + ∑ w : V, h w) *
        leeYangPoly G (fun e => Complex.exp (-2 * β_edge e))
          (Function.update (fun w => Complex.exp (-2 * h w)) v (-Complex.exp (-2 * h v))) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hly_h']
    ring
  unfold complexExpect
  rw [hnum_eq, complexPartition_eq_exp_mul_leeYangPoly G β_edge h]
  have hexp_ne : Complex.exp ((∑ e ∈ G.edgeFinset, β_edge e) + ∑ w : V, h w) ≠ 0 :=
    Complex.exp_ne_zero _
  field_simp [hexp_ne, _hP]

private lemma leeYangPoly_split_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Sym2 V → ℂ) (z : V → ℂ) (v : V) :
    ∃ P_plus P_minus : ℂ, ∀ ζ : ℂ,
      leeYangPoly G A (Function.update z v ζ) = P_plus + P_minus * ζ := by
  let base : Finset V := Finset.univ.erase v
  let P_plus : ℂ := ∑ Y ∈ base.powerset,
    (∏ e ∈ edgeBoundary G Y, A e) * (∏ w ∈ Y, z w)
  let P_minus : ℂ := ∑ Y ∈ base.powerset,
    (∏ e ∈ edgeBoundary G (insert v Y), A e) * (∏ w ∈ Y, z w)
  refine ⟨P_plus, P_minus, fun ζ => ?_⟩
  unfold leeYangPoly
  let f : Finset V → ℂ := fun X =>
    (∏ e ∈ edgeBoundary G X, A e) * (∏ w ∈ X, Function.update z v ζ w)
  have h1 : (Finset.univ : Finset V) = insert v base :=
    (Finset.insert_erase (Finset.mem_univ v)).symm
  change ∑ X ∈ (Finset.univ : Finset V).powerset, f X = P_plus + P_minus * ζ
  rw [h1, Finset.powerset_insert,
    Finset.sum_union (Finset.disjoint_left.mpr fun X hX hX' => by
      rcases Finset.mem_image.mp hX' with ⟨Y, _, rfl⟩
      exact Finset.notMem_erase v _ (Finset.mem_powerset.mp hX (Finset.mem_insert_self v Y))),
    Finset.sum_image (fun Y₁ hY₁ Y₂ hY₂ h => by
      have h1' : v ∉ Y₁ := fun hv => Finset.notMem_erase v _ (Finset.mem_powerset.mp hY₁ hv)
      have h2' : v ∉ Y₂ := fun hv => Finset.notMem_erase v _ (Finset.mem_powerset.mp hY₂ hv)
      have := congrArg (fun S => S.erase v) h
      simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this)]
  have hY_prod : ∀ Y ∈ base.powerset,
      ∏ w ∈ Y, Function.update z v ζ w = ∏ w ∈ Y, z w := by
    intro Y hY
    refine Finset.prod_congr rfl fun w hw => ?_
    have hwv : w ≠ v := (Finset.mem_erase.mp (Finset.mem_powerset.mp hY hw)).1
    simp [hwv]
  congr 1
  · refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp [f]
    rw [hY_prod Y hY]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y hY => ?_
    have hnot : v ∉ Y := fun hv => Finset.notMem_erase v _ (Finset.mem_powerset.mp hY hv)
    dsimp [f]
    rw [Finset.prod_insert hnot, Function.update_self, hY_prod Y hY]
    ring

private lemma single_spin_bound_of_lee_yang {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ w : V, G.degree w ≤ 2 * d)
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    {β : ℂ}
    (hA1 : ‖Complex.exp (-2 * β)‖ < 1)
    (hAim : |(Complex.exp (-2 * β)).im| ≤
      (1 / 4 : ℝ) * (1 - ‖Complex.exp (-2 * β)‖ ^ 2) *
        (1 - (Real.exp (-h₀ / (4 * (d : ℝ)))) ^ 2))
    {h : V → ℂ} (hh : ∀ w : V, h₀ / 2 ≤ (h w).re) :
    complexPartition G (fun _ => β) h ≠ 0 ∧
      ∀ v : V,
        ‖complexExpect G (fun _ => β) h (fun σ => (isingSpin (σ v) : ℂ))‖ ≤
          (1 + Real.exp (-h₀ / 2)) / (1 - Real.exp (-h₀ / 2)) := by
  set r : ℝ := Real.exp (-h₀ / (4 * (d : ℝ)))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))]
    linarith)
  set R : ℝ := Real.exp (-h₀ / 2)
  have hR_pos : 0 < R := Real.exp_pos _
  have hR_lt1 : R < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_pow : r ^ (2 * d) = R := by
    dsimp [r, R]
    rw [← Real.exp_natCast_mul]
    congr 1
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    push_cast
    field_simp [hd_ne]
    ring
  set z : V → ℂ := fun w => Complex.exp (-2 * h w)
  have hz_le : ∀ w : V, ‖z w‖ ≤ Real.exp (-h₀) := by
    intro w
    dsimp [z]
    rw [Complex.norm_exp]
    have hre : (-2 * h w).re = -2 * (h w).re := by
      rw [show (-2 : ℂ) * h w = -(h w + h w) by ring, Complex.neg_re, Complex.add_re]
      ring
    rw [hre]
    exact Real.exp_le_exp.mpr (by linarith [hh w])
  have hexp_lt_R : Real.exp (-h₀) < R := Real.exp_lt_exp.mpr (by linarith)
  have hz_lt : ∀ w : V, ‖z w‖ < r ^ (2 * d) := fun w => by
    rw [hr_pow]; exact (hz_le w).trans_lt hexp_lt_R
  have hP_ne : leeYangPoly G (fun _ => Complex.exp (-2 * β)) z ≠ 0 :=
    lemma_2_2_lee_yang_zeros G d hdeg hr0 hr1 (fun _ => Complex.exp (-2 * β))
      (fun _ _ => hA1) (fun _ _ => hAim) z hz_lt
  refine ⟨?_, fun v => ?_⟩
  · rw [complexPartition_eq_exp_mul_leeYangPoly]
    exact mul_ne_zero (Complex.exp_ne_zero _) hP_ne
  · rw [complexExpect_spin_eq_leeYangPoly_div G (fun _ => β) h v hP_ne]
    obtain ⟨P_plus, P_minus, hsplit⟩ :=
      leeYangPoly_split_vertex G (fun _ => Complex.exp (-2 * β)) z v
    have hno_root : ∀ ζ : ℂ, ‖ζ‖ < R → P_plus + P_minus * ζ ≠ 0 := by
      intro ζ hζ
      rw [← hsplit ζ]
      apply lemma_2_2_lee_yang_zeros G d hdeg hr0 hr1 (fun _ => Complex.exp (-2 * β))
        (fun _ _ => hA1) (fun _ _ => hAim)
      intro w
      by_cases hw : w = v
      · subst hw; rw [Function.update_self, hr_pow]; exact hζ
      · rw [Function.update_of_ne hw]; exact hz_lt w
    have hPp_ne : P_plus ≠ 0 := by
      have h0 := hno_root 0 (by simpa using hR_pos)
      simpa using h0
    have hratio_le : ‖P_minus‖ * R ≤ ‖P_plus‖ := by
      by_contra hgt
      push Not at hgt
      have hPm_pos : 0 < ‖P_minus‖ := by nlinarith [norm_nonneg P_plus]
      have hPm_ne : P_minus ≠ 0 := norm_ne_zero_iff.mp hPm_pos.ne'
      let ζ : ℂ := -P_plus / P_minus
      have hζ_lt : ‖ζ‖ < R := by
        dsimp [ζ]
        rw [norm_div, norm_neg, div_lt_iff₀ hPm_pos]
        linarith
      have hroot : P_plus + P_minus * ζ = 0 := by
        dsimp [ζ]; field_simp [hPm_ne]; ring
      exact hno_root ζ hζ_lt hroot
    have hupd_self : Function.update z v (z v) = z := Function.update_eq_self v z
    have hden_eq : leeYangPoly G (fun _ => Complex.exp (-2 * β)) z = P_plus + P_minus * z v := by
      simpa [hupd_self] using hsplit (z v)
    have hnum_eq : leeYangPoly G (fun _ => Complex.exp (-2 * β)) (Function.update z v (-z v)) =
        P_plus - P_minus * z v := by
      rw [hsplit (-z v)]; ring
    rw [hnum_eq, hden_eq]
    set w : ℂ := (P_minus * z v) / P_plus
    have hfrac : (P_plus - P_minus * z v) / (P_plus + P_minus * z v) = (1 - w) / (1 + w) := by
      dsimp [w]; field_simp [hPp_ne]
    rw [hfrac, norm_div]
    have hR_sq : Real.exp (-h₀) = R ^ 2 := by
      dsimp [R]; rw [sq, ← Real.exp_add]; congr 1; ring
    have hw_le : ‖w‖ ≤ R := by
      dsimp [w]
      rw [norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.mpr hPp_ne)]
      have hzv : ‖z v‖ ≤ R ^ 2 := by rw [← hR_sq]; exact hz_le v
      calc ‖P_minus‖ * ‖z v‖
          ≤ ‖P_minus‖ * R ^ 2 := mul_le_mul_of_nonneg_left hzv (norm_nonneg _)
        _ = (‖P_minus‖ * R) * R := by ring
        _ ≤ ‖P_plus‖ * R := mul_le_mul_of_nonneg_right hratio_le hR_pos.le
        _ = R * ‖P_plus‖ := mul_comm _ _
    have h1w_pos : 0 < 1 - R := by linarith
    have hden_ge : 1 - R ≤ ‖1 + w‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 + w‖ + ‖w‖ := by
        simpa using norm_sub_le (1 + w) w
      rw [norm_one] at htri
      linarith
    have hnum_le : ‖1 - w‖ ≤ 1 + R := by
      have htri := norm_sub_le (1 : ℂ) w
      rw [norm_one] at htri
      linarith
    have h1w_norm_pos : 0 < ‖1 + w‖ := lt_of_lt_of_le h1w_pos hden_ge
    rw [div_le_div_iff₀ h1w_norm_pos h1w_pos]
    nlinarith [norm_nonneg (1 - w)]

private lemma G_box_complex_bound_of_lee_yang {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (x : ZLat d)
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    {β h : ℂ}
    (hA1 : ‖Complex.exp (-2 * β)‖ < 1)
    (hAim : |(Complex.exp (-2 * β)).im| ≤
      (1 / 4 : ℝ) * (1 - ‖Complex.exp (-2 * β)‖ ^ 2) *
        (1 - (Real.exp (-h₀ / (4 * (d : ℝ)))) ^ 2))
    (hh : 7 * h₀ / 8 < h.re) :
    let C₁ : ℝ := (1 + Real.exp (-h₀ / 2)) / (1 - Real.exp (-h₀ / 2))
    ‖G_box_complex d n (β, h) x‖ ≤ 4 * C₁ / h₀ := by
  intro C₁
  have hR_lt1 : Real.exp (-h₀ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hC₁_pos : 0 < C₁ := div_pos (by positivity) (by linarith)
  unfold G_box_complex
  split_ifs with hx
  · let V := box d n
    let G := inducedNN V
    let x0 : V := ⟨0, hx.1⟩
    let xx : V := ⟨x, hx.2⟩
    let W : (V → Bool) → ℂ := fun σ =>
      Complex.exp ((∑ e ∈ G.edgeFinset, β * spinEdgeC e σ) +
        ∑ w : V, h * (isingSpin (σ w) : ℂ))
    let N : ℂ → ℂ := fun t =>
      ∑ σ : V → Bool, (isingSpin (σ x0) : ℂ) *
        (W σ * Complex.exp (t * (isingSpin (σ xx) : ℂ)))
    let D : ℂ → ℂ := fun t =>
      ∑ σ : V → Bool, W σ * Complex.exp (t * (isingSpin (σ xx) : ℂ))
    let Φ : ℂ → ℂ := fun t =>
      complexExpect G (fun _ => β) (Function.update (fun _ : V => h) xx (h + t))
        (fun σ => (isingSpin (σ x0) : ℂ))
    have hWt : ∀ (t : ℂ) (σ : V → Bool),
        Complex.exp ((∑ e ∈ G.edgeFinset, β * spinEdgeC e σ) +
          ∑ w : V, Function.update (fun _ : V => h) xx (h + t) w * (isingSpin (σ w) : ℂ)) =
        W σ * Complex.exp (t * (isingSpin (σ xx) : ℂ)) := by
      intro t σ
      dsimp [W]
      rw [← Complex.exp_add]
      congr 1
      have hsum_split : ∀ (s : Finset V), xx ∈ s →
          (∑ w ∈ s, Function.update (fun _ : V => h) xx (h + t) w * (isingSpin (σ w) : ℂ)) =
            (∑ w ∈ s, h * (isingSpin (σ w) : ℂ)) + t * (isingSpin (σ xx) : ℂ) := by
        intro s hxx
        rw [← Finset.add_sum_erase s _ hxx,
            ← Finset.add_sum_erase s (fun w : V => h * (isingSpin (σ w) : ℂ)) hxx]
        have her : ∑ w ∈ s.erase xx,
              Function.update (fun _ : V => h) xx (h + t) w * (isingSpin (σ w) : ℂ) =
            ∑ w ∈ s.erase xx, h * (isingSpin (σ w) : ℂ) :=
          Finset.sum_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1]
        rw [her, Function.update_self]
        ring
      rw [hsum_split V.attach (Finset.mem_attach V xx)]
      ring
    have hΦ_eq : ∀ t : ℂ, Φ t = N t / D t := by
      intro t
      unfold Φ complexExpect complexPartition
      rw [div_eq_inv_mul]
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun σ _ => hWt t σ
      · exact Finset.sum_congr rfl fun σ _ => by rw [hWt t σ]
    have hN_deriv : ∀ t : ℂ, HasDerivAt N
        (∑ σ : V → Bool, (isingSpin (σ x0) : ℂ) *
          (W σ * (Complex.exp (t * (isingSpin (σ xx) : ℂ)) * (isingSpin (σ xx) : ℂ)))) t := by
      intro t
      refine HasDerivAt.fun_sum fun σ _ => ?_
      have h1 : HasDerivAt (fun s : ℂ => s * (isingSpin (σ xx) : ℂ))
          (1 * (isingSpin (σ xx) : ℂ)) t :=
        (hasDerivAt_id t).mul_const ((isingSpin (σ xx) : ℂ))
      rw [one_mul] at h1
      exact (h1.cexp.const_mul (W σ)).const_mul (isingSpin (σ x0) : ℂ)
    have hD_deriv : ∀ t : ℂ, HasDerivAt D
        (∑ σ : V → Bool,
          W σ * (Complex.exp (t * (isingSpin (σ xx) : ℂ)) * (isingSpin (σ xx) : ℂ))) t := by
      intro t
      refine HasDerivAt.fun_sum fun σ _ => ?_
      have h1 : HasDerivAt (fun s : ℂ => s * (isingSpin (σ xx) : ℂ))
          (1 * (isingSpin (σ xx) : ℂ)) t :=
        (hasDerivAt_id t).mul_const ((isingSpin (σ xx) : ℂ))
      rw [one_mul] at h1
      exact h1.cexp.const_mul (W σ)
    have hball_ly : ∀ t : ℂ, ‖t‖ < 3 * h₀ / 8 →
        D t ≠ 0 ∧ ‖Φ t‖ ≤ C₁ := by
      intro t ht
      have hre_ge : ∀ w : V, h₀ / 2 ≤ (Function.update (fun _ : V => h) xx (h + t) w).re := by
        intro w
        by_cases hw : w = xx
        · subst hw
          rw [Function.update_self, Complex.add_re]
          have htre : -‖t‖ ≤ t.re := neg_le_of_abs_le (Complex.abs_re_le_norm t)
          linarith
        · rw [Function.update_of_ne hw]
          linarith
      obtain ⟨hZ_ne, hsp_le⟩ := single_spin_bound_of_lee_yang G hd (degree_inducedNN_le V)
        hh₀ hA1 hAim hre_ge
      refine ⟨?_, hsp_le x0⟩
      have hD_eq : D t = complexPartition G (fun _ => β)
          (Function.update (fun _ : V => h) xx (h + t)) := by
        unfold complexPartition
        exact (Finset.sum_congr rfl fun σ _ => hWt t σ).symm
      rw [hD_eq]
      exact hZ_ne
    have hΦ_diffAt : ∀ t ∈ Metric.closedBall (0 : ℂ) (h₀ / 4), DifferentiableAt ℂ Φ t := by
      intro t ht
      have ht_norm : ‖t‖ ≤ h₀ / 4 := by simpa [Metric.mem_closedBall] using ht
      have hD_ne : D t ≠ 0 := (hball_ly t (by linarith)).1
      rw [funext hΦ_eq]
      exact (hN_deriv t).differentiableAt.div (hD_deriv t).differentiableAt hD_ne
    have hΦ_diffCont : DiffContOnCl ℂ Φ (Metric.ball (0 : ℂ) (h₀ / 4)) := by
      refine ⟨fun t ht => (hΦ_diffAt t (Metric.ball_subset_closedBall ht)).differentiableWithinAt,
        fun t ht => (hΦ_diffAt t (Metric.closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt⟩
    have hΦ_sphere : ∀ t ∈ Metric.sphere (0 : ℂ) (h₀ / 4), ‖Φ t‖ ≤ C₁ := by
      intro t ht
      have ht_norm : ‖t‖ = h₀ / 4 := by simpa [Metric.mem_sphere] using ht
      exact (hball_ly t (by linarith)).2
    have hD0_ne : D 0 ≠ 0 := (hball_ly 0 (by simp; positivity)).1
    have hderiv0 : deriv Φ 0 =
        complexExpect G (fun _ => β) (fun _ => h)
          (fun σ => (isingSpin (σ x0) : ℂ) * (isingSpin (σ xx) : ℂ)) -
        complexExpect G (fun _ => β) (fun _ => h) (fun σ => (isingSpin (σ x0) : ℂ)) *
          complexExpect G (fun _ => β) (fun _ => h) (fun σ => (isingSpin (σ xx) : ℂ)) := by
      have hd0 : HasDerivAt Φ
          (((∑ σ : V → Bool, (isingSpin (σ x0) : ℂ) *
              (W σ * (Complex.exp (0 * (isingSpin (σ xx) : ℂ)) * (isingSpin (σ xx) : ℂ)))) * D 0 -
            N 0 * (∑ σ : V → Bool,
              W σ * (Complex.exp (0 * (isingSpin (σ xx) : ℂ)) * (isingSpin (σ xx) : ℂ)))) /
            (D 0) ^ 2) 0 := by
        rw [funext hΦ_eq]
        exact (hN_deriv 0).div (hD_deriv 0) hD0_ne
      rw [hd0.deriv]
      unfold complexExpect
      have hZ_eq : complexPartition G (fun _ => β) (fun _ => h) = D 0 := by
        unfold complexPartition
        dsimp [D, W]
        refine Finset.sum_congr rfl fun σ _ => by simp
      rw [hZ_eq]
      have hN0 : N 0 = ∑ σ : V → Bool, (isingSpin (σ x0) : ℂ) * W σ := by
        dsimp [N]; refine Finset.sum_congr rfl fun σ _ => by simp
      have hN'0 : (∑ σ : V → Bool, (isingSpin (σ x0) : ℂ) *
            (W σ * (Complex.exp (0 * (isingSpin (σ xx) : ℂ)) * (isingSpin (σ xx) : ℂ)))) =
          ∑ σ : V → Bool, ((isingSpin (σ x0) : ℂ) * (isingSpin (σ xx) : ℂ)) * W σ := by
        refine Finset.sum_congr rfl fun σ _ => by simp; ring
      have hD'0 : (∑ σ : V → Bool,
            W σ * (Complex.exp (0 * (isingSpin (σ xx) : ℂ)) * (isingSpin (σ xx) : ℂ))) =
          ∑ σ : V → Bool, (isingSpin (σ xx) : ℂ) * W σ := by
        refine Finset.sum_congr rfl fun σ _ => by simp; ring
      rw [hN0, hN'0, hD'0]
      change ((∑ σ : V → Bool, ((isingSpin (σ x0) : ℂ) * (isingSpin (σ xx) : ℂ)) * W σ) * D 0 -
          (∑ σ : V → Bool, (isingSpin (σ x0) : ℂ) * W σ) *
            (∑ σ : V → Bool, (isingSpin (σ xx) : ℂ) * W σ)) / D 0 ^ 2 =
        (D 0)⁻¹ * (∑ σ : V → Bool, ((isingSpin (σ x0) : ℂ) * (isingSpin (σ xx) : ℂ)) * W σ) -
        ((D 0)⁻¹ * (∑ σ : V → Bool, (isingSpin (σ x0) : ℂ) * W σ)) *
          ((D 0)⁻¹ * (∑ σ : V → Bool, (isingSpin (σ xx) : ℂ) * W σ))
      field_simp [hD0_ne]
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by positivity : 0 < h₀ / 4) hΦ_diffCont hΦ_sphere
    rw [hderiv0] at hcauchy
    have hdiv : C₁ / (h₀ / 4) = 4 * C₁ / h₀ := by
      field_simp [hh₀.ne']
    rw [hdiv] at hcauchy
    exact hcauchy
  · rw [norm_zero]
    positivity

private lemma G_box_complex_differentiableOn {d : ℕ} (n : ℕ) (x : ZLat d)
    {U : Set (CVec 2)}
    (hZ_ne : ∀ u ∈ U, complexPartition (inducedNN (box d n))
      (fun _ => u 0) (fun _ => u 1) ≠ 0) :
    DifferentiableOn ℂ (fun u : CVec 2 => G_box_complex d n (u 0, u 1) x) U := by
  unfold G_box_complex
  split_ifs with hx
  · let V := box d n
    let G := inducedNN V
    let x0 : V := ⟨0, hx.1⟩
    let xx : V := ⟨x, hx.2⟩
    have hboltz_diff : ∀ σ : V → Bool, Differentiable ℂ (fun u : CVec 2 =>
        Complex.exp ((∑ e ∈ G.edgeFinset, u 0 * spinEdgeC e σ) +
          ∑ w : V, u 1 * (isingSpin (σ w) : ℂ))) := by
      intro σ u
      have hu0 : DifferentiableAt ℂ (fun v : CVec 2 => v 0) u :=
        differentiableAt_pi.mp differentiableAt_id 0
      have hu1 : DifferentiableAt ℂ (fun v : CVec 2 => v 1) u :=
        differentiableAt_pi.mp differentiableAt_id 1
      have hs1 : DifferentiableAt ℂ
          (fun v : CVec 2 => ∑ e ∈ G.edgeFinset, v 0 * spinEdgeC e σ) u :=
        DifferentiableAt.fun_sum fun e _ => hu0.mul_const (spinEdgeC e σ)
      have hs2 : DifferentiableAt ℂ
          (fun v : CVec 2 => ∑ w : V, v 1 * (isingSpin (σ w) : ℂ)) u :=
        DifferentiableAt.fun_sum fun w _ => hu1.mul_const (isingSpin (σ w) : ℂ)
      exact (hs1.add hs2).cexp
    have hpart_diff : Differentiable ℂ (fun u : CVec 2 =>
        complexPartition G (fun _ => u 0) (fun _ => u 1)) := by
      intro u
      unfold complexPartition
      exact DifferentiableAt.fun_sum fun σ _ => hboltz_diff σ u
    have hexp_diff : ∀ f : (V → Bool) → ℂ, DifferentiableOn ℂ (fun u : CVec 2 =>
        complexExpect G (fun _ => u 0) (fun _ => u 1) f) U := by
      intro f u hu
      unfold complexExpect
      have hnum : DifferentiableAt ℂ (fun v : CVec 2 =>
          ∑ σ : V → Bool, f σ * Complex.exp ((∑ e ∈ G.edgeFinset, v 0 * spinEdgeC e σ) +
            ∑ w : V, v 1 * (isingSpin (σ w) : ℂ))) u :=
        DifferentiableAt.fun_sum fun σ _ => (hboltz_diff σ u).const_mul (f σ)
      exact ((hpart_diff u).inv (hZ_ne u hu)).mul hnum |>.differentiableWithinAt
    exact (hexp_diff (fun σ => (isingSpin (σ x0) : ℂ) * (isingSpin (σ xx) : ℂ))).sub
      ((hexp_diff (fun σ => (isingSpin (σ x0) : ℂ))).mul
        (hexp_diff (fun σ => (isingSpin (σ xx) : ℂ))))
  · exact differentiableOn_const 0

/-! ### Part 4: 2D Montel Subsequence Extraction on `CVec 2` -/

private lemma norm_fderiv_le_of_ball_bound {w : CVec 2} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) {f : CVec 2 → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball w R))
    (hb : ∀ u ∈ Metric.ball w R, ‖f u‖ ≤ M) :
    ‖fderiv ℂ f w‖ ≤ 2 * M / R := by
  refine ContinuousLinearMap.opNorm_le_bound' (fderiv ℂ f w) (by positivity) fun v hv => ?_
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  let c : ℂ := (‖v‖ : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hv
  have hc_norm : ‖c‖ = ‖v‖ := by
    dsimp [c]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos]
  let vhat : CVec 2 := c⁻¹ • v
  have hvhat_norm : ‖vhat‖ = 1 := by
    dsimp [vhat]
    rw [norm_smul, norm_inv, hc_norm, inv_mul_cancel₀ hv]
  have hv_eq : v = c • vhat := by
    dsimp [vhat]
    rw [smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  suffices hbound : ‖(fderiv ℂ f w) vhat‖ ≤ 2 * M / R by
    conv_lhs => rw [hv_eq]
    rw [map_smul, norm_smul, hc_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right hbound hv_pos.le
  let γ : ℂ → CVec 2 := fun t => w + t • vhat
  have hγ : ∀ t : ℂ, HasDerivAt γ vhat t := by
    intro t
    have h1 : HasDerivAt (fun s : ℂ => s • vhat) ((1 : ℂ) • vhat) t :=
      (hasDerivAt_id t).smul_const vhat
    rw [one_smul] at h1
    exact h1.const_add w
  have hγ_ball : ∀ t ∈ Metric.closedBall (0 : ℂ) (R / 2), γ t ∈ Metric.ball w R := by
    intro t ht
    have ht_le : ‖t‖ ≤ R / 2 := by simpa [Metric.mem_closedBall] using ht
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : γ t - w = t • vhat := by dsimp [γ]; abel
    rw [hsub, norm_smul, hvhat_norm, mul_one]
    linarith
  have hfγ_diffAt : ∀ t ∈ Metric.closedBall (0 : ℂ) (R / 2), DifferentiableAt ℂ (f ∘ γ) t := by
    intro t ht
    exact (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hγ_ball t ht))).comp t
      (hγ t).differentiableAt
  have hfγ_diffCont : DiffContOnCl ℂ (f ∘ γ) (Metric.ball (0 : ℂ) (R / 2)) :=
    ⟨fun t ht => (hfγ_diffAt t (Metric.ball_subset_closedBall ht)).differentiableWithinAt,
     fun t ht => (hfγ_diffAt t (Metric.closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt⟩
  have hfγ_sphere : ∀ t ∈ Metric.sphere (0 : ℂ) (R / 2), ‖(f ∘ γ) t‖ ≤ M := by
    intro t ht
    have ht_cb : t ∈ Metric.closedBall (0 : ℂ) (R / 2) := Metric.sphere_subset_closedBall ht
    exact hb (γ t) (hγ_ball t ht_cb)
  have hderiv0 : deriv (f ∘ γ) 0 = (fderiv ℂ f w) vhat := by
    have hw_diff : DifferentiableAt ℂ f w :=
      hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
    have h0 : γ 0 = w := by simp [γ]
    have hcomp : HasDerivAt (f ∘ γ) ((fderiv ℂ f w) vhat) 0 := by
      have hfd : HasFDerivAt f (fderiv ℂ f w) (γ 0) := by rw [h0]; exact hw_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 (hγ 0)
    exact hcomp.deriv
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (half_pos hR) hfγ_diffCont hfγ_sphere
  rw [hderiv0] at hcauchy
  have hdiv : M / (R / 2) = 2 * M / R := by field_simp [hR.ne']
  rwa [hdiv] at hcauchy

private lemma exists_holomorphic_subseq_limit (u₀_C : CVec 2) {r C : ℝ}
    (hr : 0 < r) (hC : 0 < C) (F : ℕ → CVec 2 → ℂ)
    (hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball u₀_C (2 * r)))
    (hF_bdd : ∀ n : ℕ, ∀ u ∈ Metric.ball u₀_C (2 * r), ‖F n u‖ ≤ C) :
    ∃ (g : CVec 2 → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      DifferentiableOn ℂ g (Metric.ball u₀_C r) ∧
      (∀ u ∈ Metric.closedBall u₀_C ((3 / 2 : ℝ) * r),
        Tendsto (fun k => F (φ k) u) atTop (nhds (g u))) ∧
      (∀ u ∈ Metric.closedBall u₀_C ((3 / 2 : ℝ) * r), ‖g u‖ ≤ C) := by
  let K : Set (CVec 2) := Metric.closedBall u₀_C ((3 / 2 : ℝ) * r)
  let B₇₄ : Set (CVec 2) := Metric.ball u₀_C ((7 / 4 : ℝ) * r)
  have hK_sub_74 : K ⊆ B₇₄ := fun u hu => by
    rw [Metric.mem_closedBall] at hu
    rw [Metric.mem_ball]
    linarith
  have h74_sub_2 : B₇₄ ⊆ Metric.ball u₀_C (2 * r) := fun u hu => by
    rw [Metric.mem_ball] at hu ⊢
    linarith
  have hK_sub_2 : K ⊆ Metric.ball u₀_C (2 * r) := hK_sub_74.trans h74_sub_2
  have hF_lip : ∀ (n : ℕ), ∀ x ∈ B₇₄, ∀ y ∈ B₇₄,
      ‖F n y - F n x‖ ≤ (8 * C / r) * ‖y - x‖ := by
    intro n x hx y hy
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) (s := B₇₄)
      (fun w hw => (hF_diff n).differentiableAt
        (Metric.isOpen_ball.mem_nhds (h74_sub_2 hw)))
      (fun w hw => ?_) (convex_ball u₀_C ((7 / 4 : ℝ) * r)) hx hy
    have hsub_w : Metric.ball w (r / 4) ⊆ Metric.ball u₀_C (2 * r) := by
      intro z hz
      rw [Metric.mem_ball] at hz hw ⊢
      calc dist z u₀_C ≤ dist z w + dist w u₀_C := dist_triangle z w u₀_C
        _ < r / 4 + (7 / 4 : ℝ) * r := add_lt_add hz hw
        _ = 2 * r := by ring
    have hb_w := norm_fderiv_le_of_ball_bound (by positivity : 0 < r / 4) hC.le
      ((hF_diff n).mono hsub_w) (fun z hz => hF_bdd n z (hsub_w hz))
    have hdiv : 2 * C / (r / 4) = 8 * C / r := by field_simp [hr.ne']; ring
    rwa [hdiv] at hb_w
  have hK_compact : IsCompact K := isCompact_closedBall u₀_C ((3 / 2 : ℝ) * r)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  let F_K : ℕ → BoundedContinuousFunction K ℂ := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun p : K => F n p.1,
        continuousOn_iff_continuous_domRestrict.mp ((hF_diff n).continuousOn.mono hK_sub_2)⟩
  have hcomp_closure : IsCompact (closure (Set.range F_K)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) C)
      (isCompact_closedBall (0 : ℂ) C) (Set.range F_K) ?_ ?_
    · rintro _ p ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hF_bdd n p.1 (hK_sub_2 p.2)
    · have hmod_cont : Continuous (fun t : ℝ => (8 * C / r) * t) :=
        continuous_const.mul continuous_id'
      refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (8 * C / r) * t)
        (by simpa using hmod_cont.tendsto (0 : ℝ))
        ((↑) : Set.range F_K → K → ℂ) ?_
      rintro p q ⟨_, n, rfl⟩
      change dist (F n p.1) (F n q.1) ≤ (8 * C / r) * dist p q
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
      exact hF_lip n q.1 (hK_sub_74 q.2) p.1 (hK_sub_74 p.2)
  obtain ⟨g_K, _, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp_closure.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  let g : CVec 2 → ℂ := fun u =>
    open Classical in if hu : u ∈ K then g_K ⟨u, hu⟩ else 0
  have hg_tendsto_K : ∀ u ∈ K, Tendsto (fun k => F (φ k) u) atTop (nhds (g u)) := by
    intro u hu
    have hgu : g u = g_K ⟨u, hu⟩ := by simp [g, hu]
    rw [hgu, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tendsto ε hε
    refine ⟨N, fun k hk => ?_⟩
    exact (BoundedContinuousFunction.dist_coe_le_dist (x := ⟨u, hu⟩)).trans_lt (hN k hk)
  have hg_bdd_K : ∀ u ∈ K, ‖g u‖ ≤ C := by
    intro u hu
    exact le_of_tendsto' ((continuous_norm.tendsto (g u)).comp (hg_tendsto_K u hu))
      (fun k => hF_bdd (φ k) u (hK_sub_2 hu))
  -- Prove DifferentiableOn ℂ g (Metric.ball u₀_C r) via uniform convergence of fderiv
  let B₁ : Set (CVec 2) := Metric.ball u₀_C r
  have hB₁_sub_K : B₁ ⊆ K := fun u hu => by
    rw [Metric.mem_ball] at hu
    rw [Metric.mem_closedBall]
    linarith
  have hfderiv_diff_le : ∀ (k j : ℕ), ∀ w ∈ B₁,
      dist (fderiv ℂ (F (φ k)) w) (fderiv ℂ (F (φ j)) w) ≤
        (4 / r) * dist (F_K (φ k)) (F_K (φ j)) := by
    intro k j w hw
    have hball_sub_K : Metric.ball w (r / 2) ⊆ K := by
      intro z hz
      rw [Metric.mem_ball] at hz hw
      rw [Metric.mem_closedBall]
      calc dist z u₀_C ≤ dist z w + dist w u₀_C := dist_triangle z w u₀_C
        _ ≤ r / 2 + r := add_le_add hz.le hw.le
        _ = (3 / 2 : ℝ) * r := by ring
    have hball_sub_2 : Metric.ball w (r / 2) ⊆ Metric.ball u₀_C (2 * r) :=
      hball_sub_K.trans hK_sub_2
    have hsub_diff : DifferentiableOn ℂ (fun z => F (φ k) z - F (φ j) z)
        (Metric.ball w (r / 2)) :=
      ((hF_diff (φ k)).mono hball_sub_2).sub ((hF_diff (φ j)).mono hball_sub_2)
    have hsub_bdd : ∀ z ∈ Metric.ball w (r / 2),
        ‖F (φ k) z - F (φ j) z‖ ≤ dist (F_K (φ k)) (F_K (φ j)) := by
      intro z hz
      have hzK : z ∈ K := hball_sub_K hz
      rw [← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (f := F_K (φ k)) (g := F_K (φ j))
        (x := ⟨z, hzK⟩)
    have hcau := norm_fderiv_le_of_ball_bound (half_pos hr) dist_nonneg hsub_diff hsub_bdd
    have hw2 : w ∈ Metric.ball u₀_C (2 * r) := hK_sub_2 (hB₁_sub_K hw)
    have hfd_eq : fderiv ℂ (fun z => F (φ k) z - F (φ j) z) w =
        fderiv ℂ (F (φ k)) w - fderiv ℂ (F (φ j)) w :=
      fderiv_sub ((hF_diff (φ k)).differentiableAt (Metric.isOpen_ball.mem_nhds hw2))
        ((hF_diff (φ j)).differentiableAt (Metric.isOpen_ball.mem_nhds hw2))
    rw [hfd_eq, ← dist_eq_norm] at hcau
    have hdiv : 2 * dist (F_K (φ k)) (F_K (φ j)) / (r / 2) =
        (4 / r) * dist (F_K (φ k)) (F_K (φ j)) := by field_simp [hr.ne']; ring
    rwa [hdiv] at hcau
  let g' : CVec 2 → (CVec 2 →L[ℂ] ℂ) := fun w =>
    limUnder atTop (fun k : ℕ => fderiv ℂ (F (φ k)) w)
  have hg'_tendsto : ∀ w ∈ B₁,
      Tendsto (fun k : ℕ => fderiv ℂ (F (φ k)) w) atTop (nhds (g' w)) := by
    intro w hw
    have hcau_FK : CauchySeq (F_K ∘ φ) := hφ_tendsto.cauchySeq
    have hcau_w : CauchySeq (fun k : ℕ => fderiv ℂ (F (φ k)) w) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hε' : 0 < ε / (4 / r) := div_pos hε (by positivity)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcau_FK (ε / (4 / r)) hε'
      refine ⟨N, fun k hk j hj => ?_⟩
      calc dist (fderiv ℂ (F (φ k)) w) (fderiv ℂ (F (φ j)) w)
          ≤ (4 / r) * dist (F_K (φ k)) (F_K (φ j)) := hfderiv_diff_le k j w hw
        _ < (4 / r) * (ε / (4 / r)) :=
          mul_lt_mul_of_pos_left (hN k hk j hj) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity : (4 / r) ≠ 0)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau_w
    have hlim : g' w = L := hL.limUnder_eq
    rwa [hlim]
  have hg'_unif : TendstoUniformlyOn (fun k w => fderiv ℂ (F (φ k)) w) g' atTop B₁ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hε' : 0 < ε / (4 / r) := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tendsto (ε / (4 / r)) hε'
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk w hw => ?_⟩
    have hle_lim : dist (fderiv ℂ (F (φ k)) w) (g' w) ≤
        (4 / r) * dist (F_K (φ k)) g_K := by
      refine le_of_tendsto_of_tendsto
        (tendsto_const_nhds.dist (hg'_tendsto w hw))
        ((tendsto_const_nhds.dist hφ_tendsto).const_mul (4 / r))
        (Filter.Eventually.of_forall fun j => hfderiv_diff_le k j w hw)
    rw [dist_comm]
    calc dist (fderiv ℂ (F (φ k)) w) (g' w)
        ≤ (4 / r) * dist (F_K (φ k)) g_K := hle_lim
      _ < (4 / r) * (ε / (4 / r)) :=
        mul_lt_mul_of_pos_left (hN k hk) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity : (4 / r) ≠ 0)
  have hg_diff : DifferentiableOn ℂ g B₁ := by
    intro w hw
    have hhas := hasFDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hg'_unif
      (fun k z hz => ((hF_diff (φ k)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hK_sub_2 (hB₁_sub_K hz)))).hasFDerivAt)
      (fun z hz => hg_tendsto_K z (hB₁_sub_K hz)) hw
    exact hhas.differentiableAt.differentiableWithinAt
  exact ⟨g, φ, hφ_mono, hg_diff, hg_tendsto_K, hg_bdd_K⟩

/-! ### Part 5: Real-Parameter Decay, Two Constants, and Proposition 2.3 -/

private lemma G_inf_bounds_of_pos_field {d : ℕ} (ext : ExternalIsingInputs d)
    {u : ℝ × ℝ} (hu1 : 0 < u.1) (hu2 : 0 < u.2) (x : ZLat d) :
    0 ≤ G_inf d u x ∧ G_inf d u x ≤ ((Real.cosh u.2) ^ (l1NormZ x))⁻¹ := by
  have hu_nz : u ∈ nonzeroFieldDomain := ⟨hu1, hu2.ne'⟩
  obtain ⟨L, hL⟩ := ext.lml_tendsto_G u hu_nz x
  have hL_eq : G_inf d u x = L := hL.limUnder_eq
  rw [← hL_eq] at hL
  have hbox_mem : ∀ n : ℕ, l1NormZ x ≤ n → (0 : ZLat d) ∈ box d n ∧ x ∈ box d n := by
    intro n hn
    unfold box
    rw [Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨fun _ => Finset.mem_Icc.mpr (by simp only [Pi.zero_apply]; exact ⟨by omega, by omega⟩),
      fun i => ?_⟩
    rw [Finset.mem_Icc]
    have hi_le : (x i).natAbs ≤ n :=
      (Finset.single_le_sum (f := fun j : Fin d => (x j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hn
    rcases Int.natAbs_eq (x i) with h | h <;> omega
  have hGbox_bounds : ∀ n : ℕ, l1NormZ x ≤ n →
      0 ≤ G_box d n u x ∧ G_box d n u x ≤ ((Real.cosh u.2) ^ (l1NormZ x))⁻¹ := by
    intro n hn
    have hx := hbox_mem n hn
    unfold G_box
    rw [dite_eq_left_of_eq_true (eq_true hx)]
    let V := box d n
    let J : Matrix V V ℝ := u.1 • nnAdj V
    let x0 : V := ⟨0, hx.1⟩
    let xx : V := ⟨x, hx.2⟩
    have hJ : IsNNCoupling V J := by
      refine ⟨fun a b => ?_, fun a b => ?_, fun a b hnn => ?_⟩
      · dsimp [J, nnAdj]
        by_cases hab : isNearestNeighbor a.1 b.1
        · simp [hab, isNearestNeighbor_symm hab]
        · have hba : ¬ isNearestNeighbor b.1 a.1 := fun h => hab (isNearestNeighbor_symm h)
          simp [hab, hba]
      · dsimp [J, nnAdj]
        split_ifs <;> positivity
      · dsimp [J, nnAdj]
        simp [hnn]
    have hnonneg : 0 ≤ isingSpinCov 1 J (fun _ => u.2) {x0} {xx} :=
      isingSpinCov_singleton_nonneg zero_le_one (fun a b _ => hJ.2.1 a b) (fun _ => u.2) x0 xx
    have hupper := ext.ott_lem32_finite V J hJ u.2 hu2 x0 xx
    unfold G_graph at hupper
    have hnorm_eq : l1NormZ (x0.1 - xx.1) = l1NormZ x := by
      unfold l1NormZ
      refine Finset.sum_congr rfl fun i _ => ?_
      change (0 - x i).natAbs = (x i).natAbs
      rw [zero_sub, Int.natAbs_neg]
    rw [hnorm_eq] at hupper
    exact ⟨hnonneg, hupper⟩
  refine ⟨ge_of_tendsto hL ((Filter.eventually_ge_atTop (l1NormZ x)).mono fun n hn =>
      (hGbox_bounds n hn).1),
    le_of_tendsto hL ((Filter.eventually_ge_atTop (l1NormZ x)).mono fun n hn =>
      (hGbox_bounds n hn).2)⟩

private lemma cosh_gt_one_of_pos {t : ℝ} (ht : 0 < t) : 1 < Real.cosh t := by
  rw [Real.cosh_eq]
  have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  rw [Real.exp_neg]
  have hsq : 0 < (Real.exp t - 1) ^ 2 / (2 * Real.exp t) :=
    div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  have hdiff : (Real.exp t + (Real.exp t)⁻¹) / 2 - 1 =
      (Real.exp t - 1) ^ 2 / (2 * Real.exp t) := by
    field_simp [hexp_pos.ne']; ring
  linarith

private lemma cosh_mono_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.cosh a ≤ Real.cosh b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
  have heab : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hpa : 0 < Real.exp a := Real.exp_pos a
  have hpb : 0 < Real.exp b := Real.exp_pos b
  have hdiff : (Real.exp b + (Real.exp b)⁻¹) / 2 - (Real.exp a + (Real.exp a)⁻¹) / 2 =
      (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
        (2 * Real.exp a * Real.exp b) := by
    field_simp [hpa.ne', hpb.ne']; ring
  have hnn : 0 ≤ (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
      (2 * Real.exp a * Real.exp b) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

private lemma prop_2_3_pos {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
    {u₀ : ℝ × ℝ} (hβ₀ : 0 < u₀.1) (hh₀ : 0 < u₀.2) :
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
        ‖G_ext x u‖ ≤ C * Real.exp (-ν * l2NormR (zToR x))) := by
  set β₀ : ℝ := u₀.1
  set h₀ : ℝ := u₀.2
  set r_ly : ℝ := Real.exp (-h₀ / (4 * (d : ℝ)))
  have hr_ly_pos : 0 < r_ly := Real.exp_pos _
  have hr_ly_lt1 : r_ly < 1 := Real.exp_lt_one_iff.mpr (by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (d : ℝ))]
    linarith)
  -- Step 1: Continuity of β ↦ exp(-2 β) at β₀ gives δ_β > 0 for Lee–Yang edge condition
  let A_fn : ℂ → ℂ := fun β => Complex.exp (-2 * β)
  have hA_cont : Continuous A_fn :=
    Complex.continuous_exp.comp (continuous_const.mul continuous_id)
  let S_β : Set ℂ := {β : ℂ | ‖A_fn β‖ < 1 ∧
    |(A_fn β).im| < (1 / 4 : ℝ) * (1 - ‖A_fn β‖ ^ 2) * (1 - r_ly ^ 2)}
  have hS_open : IsOpen S_β := by
    have hc1 : Continuous (fun β : ℂ => ‖A_fn β‖) := continuous_norm.comp hA_cont
    have hc2 : Continuous (fun β : ℂ => |(A_fn β).im|) :=
      continuous_abs.comp (Complex.continuous_im.comp hA_cont)
    have hc3 : Continuous (fun β : ℂ => (1 / 4 : ℝ) * (1 - ‖A_fn β‖ ^ 2) * (1 - r_ly ^ 2)) :=
      (continuous_const.mul (continuous_const.sub (hc1.pow 2))).mul continuous_const
    exact (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 hc3)
  have hβ₀_mem : (β₀ : ℂ) ∈ S_β := by
    have hA₀ : A_fn (β₀ : ℂ) = ((Real.exp (-2 * β₀) : ℝ) : ℂ) := by
      dsimp [A_fn]
      rw [show (-2 : ℂ) * (β₀ : ℂ) = ((-2 * β₀ : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_exp]
    have hnorm₀ : ‖A_fn (β₀ : ℂ)‖ = Real.exp (-2 * β₀) := by
      rw [hA₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hlt1 : Real.exp (-2 * β₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine ⟨by rw [hnorm₀]; exact hlt1, ?_⟩
    rw [hnorm₀, hA₀, Complex.ofReal_im, abs_zero]
    have h1 : 0 < 1 - Real.exp (-2 * β₀) ^ 2 := by nlinarith [Real.exp_pos (-2 * β₀)]
    have h2 : 0 < 1 - r_ly ^ 2 := by nlinarith
    positivity
  obtain ⟨δ_β, hδ_β_pos, hδ_β_sub⟩ := Metric.isOpen_iff.mp hS_open (β₀ : ℂ) hβ₀_mem
  -- Step 2: Radius r > 0 and uniform bound C ≥ 1 on Metric.ball u₀_C (2 * r)
  let u₀_vec : RVec 2 := ![β₀, h₀]
  let u₀_C : CVec 2 := rToC u₀_vec
  let r : ℝ := (1 / 2 : ℝ) * min δ_β (min (β₀ / 2) (h₀ / 8))
  have hr_pos : 0 < r := by
    dsimp [r]
    exact mul_pos (by norm_num) (lt_min hδ_β_pos (lt_min (by positivity) (by positivity)))
  have h2r_le_δ : 2 * r ≤ δ_β := by
    have : min δ_β (min (β₀ / 2) (h₀ / 8)) ≤ δ_β := min_le_left _ _
    dsimp [r]; linarith
  have h2r_le_β : 2 * r ≤ β₀ / 2 := by
    have h1 : min δ_β (min (β₀ / 2) (h₀ / 8)) ≤ min (β₀ / 2) (h₀ / 8) := min_le_right _ _
    have h2 : min (β₀ / 2) (h₀ / 8) ≤ β₀ / 2 := min_le_left _ _
    dsimp [r]; linarith
  have h2r_le_h : 2 * r ≤ h₀ / 8 := by
    have h1 : min δ_β (min (β₀ / 2) (h₀ / 8)) ≤ min (β₀ / 2) (h₀ / 8) := min_le_right _ _
    have h2 : min (β₀ / 2) (h₀ / 8) ≤ h₀ / 8 := min_le_right _ _
    dsimp [r]; linarith
  let C₁ : ℝ := (1 + Real.exp (-h₀ / 2)) / (1 - Real.exp (-h₀ / 2))
  have hR_lt1 : Real.exp (-h₀ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hC₁_pos : 0 < C₁ := div_pos (by positivity) (by linarith)
  let C : ℝ := max 1 (4 * C₁ / h₀)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hball_props : ∀ u ∈ Metric.ball u₀_C (2 * r),
      u 0 ∈ S_β ∧ 7 * h₀ / 8 < (u 1).re ∧ β₀ / 2 < (u 0).re := by
    intro u hu
    rw [Metric.mem_ball] at hu
    have hd0 : dist (u 0) (β₀ : ℂ) < 2 * r := by
      have h0 : u₀_C 0 = (β₀ : ℂ) := rfl
      rw [← h0]
      exact (dist_le_pi_dist u u₀_C 0).trans_lt hu
    have hd1 : dist (u 1) (h₀ : ℂ) < 2 * r := by
      have h1 : u₀_C 1 = (h₀ : ℂ) := rfl
      rw [← h1]
      exact (dist_le_pi_dist u u₀_C 1).trans_lt hu
    have hu0_S : u 0 ∈ S_β := hδ_β_sub (Metric.mem_ball.mpr (hd0.trans_le h2r_le_δ))
    have hu1_re : 7 * h₀ / 8 < (u 1).re := by
      rw [dist_eq_norm] at hd1
      have hre : |((u 1) - (h₀ : ℂ)).re| ≤ ‖u 1 - (h₀ : ℂ)‖ := Complex.abs_re_le_norm _
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have := abs_lt.mp (hre.trans_lt (hd1.trans_le h2r_le_h))
      linarith
    have hu0_re : β₀ / 2 < (u 0).re := by
      rw [dist_eq_norm] at hd0
      have hre : |((u 0) - (β₀ : ℂ)).re| ≤ ‖u 0 - (β₀ : ℂ)‖ := Complex.abs_re_le_norm _
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have := abs_lt.mp (hre.trans_lt (hd0.trans_le h2r_le_β))
      linarith
    exact ⟨hu0_S, hu1_re, hu0_re⟩
  -- Step 3: For each x, extract a holomorphic subsequential limit G_ext x on Metric.ball u₀_C r
  have hexists_G : ∀ x : ZLat d,
      ∃ g : CVec 2 → ℂ,
        DifferentiableOn ℂ g (Metric.ball u₀_C r) ∧
        (∀ u ∈ Metric.closedBall u₀_C ((3 / 2 : ℝ) * r), ‖g u‖ ≤ C) ∧
        (∀ v : RVec 2, rToC v ∈ Metric.closedBall u₀_C ((3 / 2 : ℝ) * r) →
          (v 0, v 1) ∈ nonzeroFieldDomain →
          g (rToC v) = (G_inf d (v 0, v 1) x : ℂ)) := by
    intro x
    let F : ℕ → CVec 2 → ℂ := fun n u => G_box_complex d n (u 0, u 1) x
    have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball u₀_C (2 * r)) := by
      intro n
      refine G_box_complex_differentiableOn n x fun u hu => ?_
      obtain ⟨hu0_S, hu1_re, _⟩ := hball_props u hu
      exact (single_spin_bound_of_lee_yang (inducedNN (box d n)) hd
        (degree_inducedNN_le (box d n)) hh₀ hu0_S.1 hu0_S.2.le
        (fun _ => by linarith)).1
    have hF_bdd : ∀ n : ℕ, ∀ u ∈ Metric.ball u₀_C (2 * r), ‖F n u‖ ≤ C := by
      intro n u hu
      obtain ⟨hu0_S, hu1_re, _⟩ := hball_props u hu
      have hb := G_box_complex_bound_of_lee_yang hd n x hh₀ hu0_S.1 hu0_S.2.le hu1_re
      exact hb.trans (le_max_right _ _)
    obtain ⟨g, φ, hφ_mono, hg_diff, hg_tendsto, hg_bdd⟩ :=
      exists_holomorphic_subseq_limit u₀_C hr_pos hC_pos F hF_diff hF_bdd
    refine ⟨g, hg_diff, hg_bdd, fun v hvK hv_nz => ?_⟩
    have hlim1 : Tendsto (fun k : ℕ => F (φ k) (rToC v)) atTop (nhds (g (rToC v))) :=
      hg_tendsto (rToC v) hvK
    obtain ⟨L, hL⟩ := ext.lml_tendsto_G (v 0, v 1) hv_nz x
    have hL_eq : G_inf d (v 0, v 1) x = L := hL.limUnder_eq
    rw [← hL_eq] at hL
    have hL_C : Tendsto (fun n : ℕ => (G_box d n (v 0, v 1) x : ℂ)) atTop
        (nhds (G_inf d (v 0, v 1) x : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hL
    have hF_real : (fun k : ℕ => F (φ k) (rToC v)) =
        fun k : ℕ => (G_box d (φ k) (v 0, v 1) x : ℂ) := by
      funext k
      exact G_box_complex_ofReal d (φ k) (v 0, v 1) x
    have hlim2 : Tendsto (fun k : ℕ => F (φ k) (rToC v)) atTop
        (nhds (G_inf d (v 0, v 1) x : ℂ)) := by
      rw [hF_real]
      exact hL_C.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique hlim1 hlim2
  choose G_ext hG_diff hG_bdd hG_real using hexists_G
  -- Step 4: Exponential decay via Ott Lemma 3.2 + Two Constants (Lemma 2.1)
  let ν : ℝ := (1 / 2 : ℝ) * Real.log (Real.cosh (3 * h₀ / 4))
  have hcosh_gt1 : 1 < Real.cosh (3 * h₀ / 4) := cosh_gt_one_of_pos (by positivity)
  have hν_pos : 0 < ν := mul_pos (by norm_num) (Real.log_pos hcosh_gt1)
  obtain ⟨δ_tc, hδ_tc_pos, htwo⟩ :=
    lemma_2_1_two_constants (k := 2) (ε := 1 / 2) (by norm_num) (by norm_num)
  let ρ : ℝ := min (r / 2) (δ_tc * r)
  have hρ_pos : 0 < ρ := lt_min (half_pos hr_pos) (mul_pos hδ_tc_pos hr_pos)
  have hρ_le_half : ρ ≤ r / 2 := min_le_left _ _
  have hρ_le_δ : ρ ≤ δ_tc * r := min_le_right _ _
  have hρ_lt_r : ρ < r := lt_of_le_of_lt hρ_le_half (by linarith)
  have hl2_sub_B1 : ∀ {rad : ℝ}, rad ≤ r →
      {u : CVec 2 | l2NormC (u - u₀_C) < rad} ⊆ Metric.ball u₀_C r := by
    intro rad hrad u hu
    rw [Metric.mem_ball, dist_eq_norm]
    exact (pi_norm_le_l2NormC (u - u₀_C)).trans_lt (lt_of_lt_of_le hu hrad)
  refine ⟨ρ, C, ν, G_ext, hρ_pos, hC_pos, hν_pos, ?_, ?_, ?_⟩
  · intro x
    exact (hG_diff x).mono (hl2_sub_B1 hρ_lt_r.le)
  · intro x u hu_norm hu_nz
    have hu_C : rToC ![u.1, u.2] ∈ Metric.closedBall u₀_C ((3 / 2 : ℝ) * r) := by
      have hB1 : rToC ![u.1, u.2] ∈ Metric.ball u₀_C r := by
        apply hl2_sub_B1 hρ_lt_r.le
        change l2NormC (rToC ![u.1, u.2] - rToC u₀_vec) < ρ
        rwa [l2NormC_rToC_sub]
      rw [Metric.mem_ball] at hB1
      rw [Metric.mem_closedBall]
      linarith
    exact hG_real x ![u.1, u.2] hu_C hu_nz
  · intro x u hu_ρ
    let q : ℝ := Real.exp (-2 * ν * l2NormR (zToR x))
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_le1 : q ≤ 1 := by
      dsimp [q]
      rw [Real.exp_le_one_iff]
      have hl2_nn : 0 ≤ l2NormR (zToR x) := Real.sqrt_nonneg _
      nlinarith
    have hg_diff_l2 : DifferentiableOn ℂ (G_ext x)
        {w : CVec 2 | l2NormC (w - u₀_C) < r} :=
      (hG_diff x).mono (hl2_sub_B1 le_rfl)
    have hg_bdd_l2 : ∀ w : CVec 2, l2NormC (w - u₀_C) < r → ‖G_ext x w‖ ≤ C := by
      intro w hw
      have hwB1 : w ∈ Metric.ball u₀_C r := hl2_sub_B1 le_rfl hw
      rw [Metric.mem_ball] at hwB1
      exact hG_bdd x w (Metric.mem_closedBall.mpr (by linarith))
    have hg_real_l2 : ∀ v : RVec 2, l2NormR (v - u₀_vec) < r →
        ‖G_ext x (rToC v)‖ ≤ C * q := by
      intro v hv
      have hv_C : rToC v ∈ Metric.ball u₀_C (2 * r) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hl2 : l2NormC (rToC v - u₀_C) < r := by
          change l2NormC (rToC v - rToC u₀_vec) < r
          rwa [l2NormC_rToC_sub]
        exact ((pi_norm_le_l2NormC (rToC v - u₀_C)).trans_lt hl2).trans (by linarith)
      obtain ⟨_, hv1_re, hv0_re⟩ := hball_props (rToC v) hv_C
      simp only [rToC, Complex.ofReal_re] at hv1_re hv0_re
      have hv0_pos : 0 < v 0 := by linarith
      have hv1_ge : 3 * h₀ / 4 ≤ v 1 := by linarith
      have hv1_pos : 0 < v 1 := by linarith
      have hv_cb : rToC v ∈ Metric.closedBall u₀_C ((3 / 2 : ℝ) * r) := by
        have hl2 : l2NormC (rToC v - u₀_C) < r := by
          change l2NormC (rToC v - rToC u₀_vec) < r
          rwa [l2NormC_rToC_sub]
        have hB1 : rToC v ∈ Metric.ball u₀_C r := hl2_sub_B1 le_rfl hl2
        rw [Metric.mem_ball] at hB1
        exact Metric.mem_closedBall.mpr (by linarith)
      rw [hG_real x v hv_cb ⟨hv0_pos, hv1_pos.ne'⟩, Complex.norm_real, Real.norm_eq_abs]
      obtain ⟨hG_nn, hG_up⟩ := G_inf_bounds_of_pos_field ext (u := (v 0, v 1)) hv0_pos hv1_pos x
      rw [abs_of_nonneg hG_nn]
      have hcosh_le : Real.cosh (3 * h₀ / 4) ≤ Real.cosh (v 1) :=
        cosh_mono_nonneg (by positivity) hv1_ge
      have hpow_le : (Real.cosh (3 * h₀ / 4)) ^ (l1NormZ x) ≤ (Real.cosh (v 1)) ^ (l1NormZ x) :=
        pow_le_pow_left₀ (by positivity) hcosh_le (l1NormZ x)
      have hinv_le : ((Real.cosh (v 1)) ^ (l1NormZ x))⁻¹ ≤
          ((Real.cosh (3 * h₀ / 4)) ^ (l1NormZ x))⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) hpow_le
      have hexp_2ν : Real.cosh (3 * h₀ / 4) = Real.exp (2 * ν) := by
        dsimp [ν]
        rw [show 2 * ((1 / 2 : ℝ) * Real.log (Real.cosh (3 * h₀ / 4))) =
              Real.log (Real.cosh (3 * h₀ / 4)) by ring,
          Real.exp_log (by linarith)]
      have hcosh_exp : ((Real.cosh (3 * h₀ / 4)) ^ (l1NormZ x))⁻¹ =
          Real.exp (-2 * ν * (l1NormZ x : ℝ)) := by
        rw [hexp_2ν, ← Real.exp_natCast_mul, ← Real.exp_neg]
        congr 1; ring
      have hexp_mono : Real.exp (-2 * ν * (l1NormZ x : ℝ)) ≤ q := by
        dsimp [q]
        apply Real.exp_le_exp.mpr
        have hl2_le := l2NormR_zToR_le_l1NormZ x
        nlinarith
      calc G_inf d (v 0, v 1) x
          ≤ ((Real.cosh (v 1)) ^ (l1NormZ x))⁻¹ := hG_up
        _ ≤ ((Real.cosh (3 * h₀ / 4)) ^ (l1NormZ x))⁻¹ := hinv_le
        _ = Real.exp (-2 * ν * (l1NormZ x : ℝ)) := hcosh_exp
        _ ≤ q := hexp_mono
        _ = 1 * q := (one_mul q).symm
        _ ≤ C * q := mul_le_mul_of_nonneg_right hC_ge1 hq_pos.le
    have hre_lt : l2NormR (reVec u - u₀_vec) < r / 2 :=
      (l2NormR_reVec_sub_le u u₀_vec).trans_lt (lt_of_lt_of_le hu_ρ hρ_le_half)
    have him_le : l2NormR (imVec u) ≤ δ_tc * r :=
      (l2NormR_imVec_le u u₀_vec).trans (hu_ρ.le.trans hρ_le_δ)
    have hres := htwo u₀_vec hr_pos hC_pos.le hq_pos hq_le1 (G_ext x)
      hg_diff_l2 hg_bdd_l2 hg_real_l2 u hre_lt him_le
    have hq_pow : q ^ (1 - (1 / 2 : ℝ)) = Real.exp (-ν * l2NormR (zToR x)) := by
      dsimp [q]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.exp_mul]
      congr 1; ring
    rwa [hq_pow] at hres

/-- **Proposition 2.3 (`lee:main`, Complex-parameter analyticity and exponential decay of the
truncated two-point function).** -/
theorem prop_2_3_complex_pair_decay {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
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
        ‖G_ext x u‖ ≤ C * Real.exp (-ν * l2NormR (zToR x))) := by
  rcases lt_or_gt_of_ne hu₀.2 with hh_neg | hh_pos
  · -- Negative field h₀ < 0: reduce to (β₀, -h₀) via spin-flip symmetry
    obtain ⟨ρ, C, ν, G_pos, hρ, hC, hν, hG_diff, hG_real, hG_bdd⟩ :=
      prop_2_3_pos hd ext (u₀ := (u₀.1, -u₀.2)) hu₀.1 (by linarith)
    let flipVec : CVec 2 → CVec 2 := fun v => ![v 0, -v 1]
    have hflip_diff : Differentiable ℂ flipVec := by
      have hid0 : ∀ u : CVec 2, DifferentiableAt ℂ (fun v : CVec 2 => v 0) u :=
        fun u => differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℂ id u) 0
      have hid1 : ∀ u : CVec 2, DifferentiableAt ℂ (fun v : CVec 2 => v 1) u :=
        fun u => differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℂ id u) 1
      rw [differentiable_pi]
      intro i
      match i with
      | ⟨0, _⟩ => exact hid0
      | ⟨1, _⟩ =>
        intro u
        change DifferentiableAt ℂ (-(fun v : CVec 2 => v 1)) u
        exact (hid1 u).neg
    have hflip_normC : ∀ u : CVec 2,
        l2NormC (flipVec u - rToC ![u₀.1, -u₀.2]) = l2NormC (u - rToC ![u₀.1, u₀.2]) := by
      intro u
      unfold l2NormC
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      match i with
      | ⟨0, _⟩ => simp [flipVec, rToC]
      | ⟨1, _⟩ =>
        have h1 : (flipVec u - rToC ![u₀.1, -u₀.2]) 1 = -((u - rToC ![u₀.1, u₀.2]) 1) := by
          simp [flipVec, rToC]; ring
        change ‖(flipVec u - rToC ![u₀.1, -u₀.2]) 1‖ ^ 2 = ‖(u - rToC ![u₀.1, u₀.2]) 1‖ ^ 2
        rw [h1, norm_neg]
    have hflip_normR : ∀ u : ℝ × ℝ,
        l2NormR (![u.1, -u.2] - ![u₀.1, -u₀.2]) = l2NormR (![u.1, u.2] - ![u₀.1, u₀.2]) := by
      intro u
      unfold l2NormR
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      match i with
      | ⟨0, _⟩ => simp
      | ⟨1, _⟩ =>
        change ((-u.2) - (-u₀.2)) ^ 2 = (u.2 - u₀.2) ^ 2
        ring
    refine ⟨ρ, C, ν, fun x u => G_pos x (flipVec u), hρ, hC, hν, ?_, ?_, ?_⟩
    · intro x
      exact (hG_diff x).comp hflip_diff.differentiableOn fun u hu => by
        change l2NormC (flipVec u - rToC ![u₀.1, -u₀.2]) < ρ
        rwa [hflip_normC]
    · intro x u hu_norm hu_nz
      have hvec_eq : flipVec (rToC ![u.1, u.2]) = rToC ![u.1, -u.2] := by
        funext i
        match i with
        | ⟨0, _⟩ => simp [flipVec, rToC]
        | ⟨1, _⟩ => simp [flipVec, rToC]
      change G_pos x (flipVec (rToC ![u.1, u.2])) = (G_inf d u x : ℂ)
      rw [hvec_eq]
      have hu'_norm : l2NormR (![u.1, -u.2] - ![u₀.1, -u₀.2]) < ρ := by
        rwa [hflip_normR]
      have hu'_nz : (u.1, -u.2) ∈ nonzeroFieldDomain :=
        ⟨hu_nz.1, neg_ne_zero.mpr hu_nz.2⟩
      rw [hG_real x (u.1, -u.2) hu'_norm hu'_nz, G_inf_neg_field]
    · intro x u hu_norm
      apply hG_bdd x (flipVec u)
      rwa [hflip_normC]
  · -- Positive field h₀ > 0
    exact prop_2_3_pos hd ext hu₀.1 hh_pos

end IsingAnalyticMass
