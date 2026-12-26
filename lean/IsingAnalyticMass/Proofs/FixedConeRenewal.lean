-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import IsingAnalyticMass.Defs.Core
public import IsingAnalyticMass.Proofs.ClusterComparison
public import IsingAnalyticMass.Proofs.FixedConeRenewalCore
import IsingAnalyticMass.External.IsingModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace IsingAnalyticMass

open FixedConeRenewalInternal
open Filter Topology ProbabilityTheory Set
open scoped BigOperators ENNReal

private lemma ite_true {α : Type*} {p : Prop} [Decidable p] (h : p) (a b : α) :
    (if p then a else b) = a := by simp [h]

private lemma ite_false {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) (a b : α) :
    (if p then a else b) = b := by simp [h]

/-! ### Step 3 (Part 2): Memory Configurations, Cut Decomposition Bijection, Renewal
    Factorization (eq. (3.12)), and Uniform Exponential Tails (eq. (3.13)) -/

private def memConfigs : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | r + 1 => (memConfigs r).biUnion fun I => (Finset.range (r + 2)).image (fun m => I ++ [m])

private lemma list_snoc_inj {α : Type*} {I₁ I₂ : List α} {m₁ m₂ : α}
    (h : I₁ ++ [m₁] = I₂ ++ [m₂]) : I₁ = I₂ ∧ m₁ = m₂ := by
  have hrev : m₁ :: I₁.reverse = m₂ :: I₂.reverse := by
    simpa [List.reverse_append] using congrArg List.reverse h
  rcases List.cons.inj hrev with ⟨rfl, hrev_tail⟩
  exact ⟨List.reverse_injective hrev_tail, rfl⟩

private lemma sum_memConfigs_succ {β : Type*} [AddCommMonoid β] (r : ℕ) (f : List ℕ → β) :
    (∑ I ∈ memConfigs (r + 1), f I) =
      ∑ I₀ ∈ memConfigs r, ∑ m ∈ Finset.range (r + 2), f (I₀ ++ [m]) := by
  change (∑ I ∈ (memConfigs r).biUnion (fun I => (Finset.range (r + 2)).image (fun m => I ++ [m])), f I) = _
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun I₀ _ => Finset.sum_image ?_
    intro m₁ _ m₂ _ h
    exact (list_snoc_inj h).2
  · intro I₁ _ I₂ _ hne
    refine Finset.disjoint_left.mpr fun J hJ₁ hJ₂ => ?_
    rcases Finset.mem_image.mp hJ₁ with ⟨m₁, _, rfl⟩
    rcases Finset.mem_image.mp hJ₂ with ⟨m₂, _, h₂⟩
    exact hne (list_snoc_inj h₂.symm).1

private lemma mem_memConfigs_iff (r : ℕ) (I : List ℕ) :
    I ∈ memConfigs r ↔ I.length = r ∧ ∀ k : ℕ, (hk : k < I.length) → I[k]'hk ≤ k + 1 := by
  induction r generalizing I with
  | zero =>
    simp only [memConfigs, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, fun k hk => by subst h; simp at hk⟩, fun h => h.1⟩
  | succ r ih =>
    change I ∈ (memConfigs r).biUnion (fun I₀ => (Finset.range (r + 2)).image (fun m => I₀ ++ [m])) ↔ _
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨I₀, hI₀, m, hm, rfl⟩
      rcases (ih I₀).mp hI₀ with ⟨hlen₀, hb₀⟩
      have hlen : (I₀ ++ [m]).length = r + 1 := by rw [List.length_append, List.length_singleton, hlen₀]
      refine ⟨hlen, fun k hk => ?_⟩
      by_cases hkr : k < r
      · have hk₀ : k < I₀.length := hlen₀.symm ▸ hkr
        rw [List.getElem_append_left hk₀]
        exact hb₀ k hk₀
      · have hk_eq : k = r := by omega
        have hget : (I₀ ++ [m])[k]'hk = m := by
          rw [List.getElem_append_right (by omega)]
          have h0 : k - I₀.length = 0 := by omega
          simp [h0]
        rw [hget]
        omega
    · rintro ⟨hlen, hb⟩
      induction I using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton I₀ m _ =>
        have hlen₀ : I₀.length = r := by simpa using hlen
        refine ⟨I₀, (ih I₀).mpr ⟨hlen₀, fun k hk => ?_⟩, m, ?_, rfl⟩
        · have hk' : k < (I₀ ++ [m]).length := by rw [List.length_append]; omega
          have hget : (I₀ ++ [m])[k]'hk' = I₀[k]'hk := List.getElem_append_left hk
          have := hb k hk'
          rwa [hget] at this
        · have hr' : r < (I₀ ++ [m]).length := by simp [hlen₀]
          have hget : (I₀ ++ [m])[r]'hr' = m := by
            rw [List.getElem_append_right (by omega)]
            simp [hlen₀]
          have := hb r hr'
          rw [hget] at this
          exact Nat.lt_succ_of_le this

private def prodMem (μ : ℕ → ℕ → ℝ) (start : ℕ) : List ℕ → ℝ
  | [] => 1
  | m :: rest => μ start m * prodMem μ (start + 1) rest

private lemma prodMem_append (μ : ℕ → ℕ → ℝ) (start : ℕ) (I₁ I₂ : List ℕ) :
    prodMem μ start (I₁ ++ I₂) = prodMem μ start I₁ * prodMem μ (start + I₁.length) I₂ := by
  induction I₁ generalizing start with
  | nil => simp [prodMem]
  | cons m rest ih =>
    dsimp [prodMem]
    rw [ih (start + 1), ← mul_assoc]
    have hstart : start + 1 + rest.length = start + (rest.length + 1) := by omega
    rw [hstart]

private lemma prodMem_nonneg {μ : ℕ → ℕ → ℝ} (hμ : ∀ r i, 0 ≤ μ r i) (start : ℕ) :
    ∀ I : List ℕ, 0 ≤ prodMem μ start I
  | [] => zero_le_one
  | m :: rest => mul_nonneg (hμ start m) (prodMem_nonneg hμ (start + 1) rest)

private lemma sum_memConfigs_prodMem {μ : ℕ → ℕ → ℝ} (N : ℕ)
    (hsum1 : ∀ r, 1 ≤ r → r ≤ N → (∑ i ∈ Finset.range (r + 1), μ r i) = 1) :
    (∑ I ∈ memConfigs N, prodMem μ 1 I) = 1 := by
  induction N with
  | zero => simp [memConfigs, prodMem]
  | succ N ih =>
    rw [sum_memConfigs_succ]
    have hstep : ∀ I₀ ∈ memConfigs N,
        (∑ m ∈ Finset.range (N + 2), prodMem μ 1 (I₀ ++ [m])) = prodMem μ 1 I₀ := by
      intro I₀ hI₀
      have hlen₀ : I₀.length = N := ((mem_memConfigs_iff N I₀).mp hI₀).1
      have hcongr : ∀ m ∈ Finset.range (N + 2),
          prodMem μ 1 (I₀ ++ [m]) = prodMem μ 1 I₀ * μ (N + 1) m := by
        intro m _
        rw [prodMem_append, hlen₀, show 1 + N = N + 1 by omega]
        simp [prodMem]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
        hsum1 (N + 1) (by omega) le_rfl, mul_one]
    rw [Finset.sum_congr rfl hstep]
    exact ih (fun r hr1 hrN => hsum1 r hr1 (by omega))

private def isCutInList (I : List ℕ) (c : ℕ) : Prop :=
  c < I.length ∧ ∀ k : ℕ, (hk : k < I.length) → c ≤ k → I[k]'hk ≤ k - c

private lemma isCutInList_snoc_last (I₀ : List ℕ) (i : ℕ) :
    isCutInList (I₀ ++ [i]) I₀.length ↔ i = 0 := by
  unfold isCutInList
  have hlen : (I₀ ++ [i]).length = I₀.length + 1 := by simp
  constructor
  · rintro ⟨_, hall⟩
    have hk : I₀.length < (I₀ ++ [i]).length := by omega
    have h1 := hall I₀.length hk le_rfl
    have hget : (I₀ ++ [i])[I₀.length]'hk = i := by
      rw [List.getElem_append_right le_rfl]; simp
    simpa [hget] using h1
  · rintro rfl
    refine ⟨by omega, fun k hk hk_ge => ?_⟩
    have hk_eq : k = I₀.length := by omega
    have hget : (I₀ ++ [0])[k]'hk = 0 := by
      rw [List.getElem_append_right (by omega)]
      have h0 : k - I₀.length = 0 := by omega
      simp [h0]
    rw [hget]; omega

private lemma isCutInList_snoc_lt {I₀ : List ℕ} {i c : ℕ} (hc : c < I₀.length) :
    isCutInList (I₀ ++ [i]) c ↔ (isCutInList I₀ c ∧ i ≤ I₀.length - c) := by
  unfold isCutInList
  have hlen : (I₀ ++ [i]).length = I₀.length + 1 := by simp
  constructor
  · rintro ⟨_, hall⟩
    refine ⟨⟨hc, fun k hk hk_ge => ?_⟩, ?_⟩
    · have hk' : k < (I₀ ++ [i]).length := by omega
      have h1 := hall k hk' hk_ge
      rwa [List.getElem_append_left hk] at h1
    · have hN : I₀.length < (I₀ ++ [i]).length := by omega
      have h1 := hall I₀.length hN hc.le
      have hget : (I₀ ++ [i])[I₀.length]'hN = i := by
        rw [List.getElem_append_right le_rfl]; simp
      rwa [hget] at h1
  · rintro ⟨⟨_, hall₀⟩, hi_le⟩
    refine ⟨by omega, fun k hk hk_ge => ?_⟩
    by_cases hlt : k < I₀.length
    · rw [List.getElem_append_left hlt]
      exact hall₀ k hlt hk_ge
    · have hk_eq : k = I₀.length := by omega
      have hget : (I₀ ++ [i])[k]'hk = i := by
        rw [List.getElem_append_right (by omega)]
        have h0 : k - I₀.length = 0 := by omega
        simp [h0]
      rw [hget, hk_eq]
      exact hi_le

private lemma iterStep_one_eq_sum_memConfigs {μ : ℕ → ℕ → ℝ} (p : ℕ)
    (hsum_pre : ∀ r, 1 ≤ r → r ≤ p → (∑ i ∈ Finset.range (r + 1), μ r i) = 1) :
    open Classical in
    ∀ (len m_in : ℕ),
      iterStep μ p len (fun _ => 1) m_in =
        ∑ I ∈ memConfigs (p + len),
          if ∀ c, p ≤ c → c < p + len → (isCutInList I c → p + len - c ≤ m_in) then
            prodMem μ 1 I
          else 0
  | 0, m_in => by
    classical
    dsimp [iterStep]
    have hcond : ∀ I ∈ memConfigs p,
        (if ∀ c, p ≤ c → c < p → (isCutInList I c → p - c ≤ m_in) then
          prodMem μ 1 I else 0) = prodMem μ 1 I := by
      intro I _
      have htrue : ∀ c, p ≤ c → c < p → (isCutInList I c → p - c ≤ m_in) :=
        fun _ h1 h2 => (by omega : False).elim
      exact ite_eq_left_iff.mpr fun h => (h htrue).elim
    rw [Finset.sum_congr rfl hcond, sum_memConfigs_prodMem p hsum_pre]
  | len + 1, m_in => by
    classical
    let N := p + len
    have hN1 : p + (len + 1) = N + 1 := by omega
    rw [hN1, sum_memConfigs_succ N, Finset.sum_comm]
    dsimp [iterStep, stepOp]
    refine Finset.sum_congr rfl fun i _ => ?_
    change μ (N + 1) i * (if max m_in i = 0 then 0 else iterStep μ p len (fun _ => 1) (max m_in i - 1)) =
      ∑ I₀ ∈ memConfigs N,
        if ∀ c, p ≤ c → c < N + 1 → (isCutInList (I₀ ++ [i]) c → N + 1 - c ≤ m_in) then
          prodMem μ 1 (I₀ ++ [i]) else 0
    split_ifs with h0
    · rw [mul_zero]
      have hm0 : m_in = 0 := by omega
      have hi0 : i = 0 := by omega
      subst hm0; subst hi0
      symm
      refine Finset.sum_eq_zero fun I₀ hI₀ => ?_
      have hlen₀ : I₀.length = N := ((mem_memConfigs_iff N I₀).mp hI₀).1
      have hfalse : ¬ (∀ c, p ≤ c → c < N + 1 → (isCutInList (I₀ ++ [0]) c → N + 1 - c ≤ 0)) := by
        intro hall
        have hcutN : isCutInList (I₀ ++ [0]) N := by
          rw [← hlen₀, isCutInList_snoc_last]
        have := hall N (by omega) (by omega) hcutN
        omega
      exact ite_eq_right_iff.mpr fun h => (hfalse h).elim
    · rw [iterStep_one_eq_sum_memConfigs p hsum_pre len (max m_in i - 1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun I₀ hI₀ => ?_
      have hlen₀ : I₀.length = N := ((mem_memConfigs_iff N I₀).mp hI₀).1
      have hprod : μ (N + 1) i * prodMem μ 1 I₀ = prodMem μ 1 (I₀ ++ [i]) := by
        rw [prodMem_append, hlen₀, show 1 + N = N + 1 by omega]
        dsimp [prodMem]; ring
      have hiff :
          (∀ c, p ≤ c → c < N → (isCutInList I₀ c → N - c ≤ max m_in i - 1)) ↔
          (∀ c, p ≤ c → c < N + 1 → (isCutInList (I₀ ++ [i]) c → N + 1 - c ≤ m_in)) := by
        constructor
        · intro hall c hpc hcN1 hcut
          by_cases hcN : c < N
          · rw [← hlen₀] at hcN
            rcases (isCutInList_snoc_lt hcN).mp hcut with ⟨hcut₀, hi_le⟩
            rw [hlen₀] at hcN hi_le
            have h1 := hall c hpc hcN hcut₀
            omega
          · have hceq : c = N := by omega
            subst hceq
            have hi_eq0 : i = 0 := (isCutInList_snoc_last I₀ i).mp (hlen₀ ▸ hcut)
            omega
        · intro hall c hpc hcN hcut₀
          by_cases hi_le : i ≤ N - c
          · have hcut : isCutInList (I₀ ++ [i]) c :=
              (isCutInList_snoc_lt (hlen₀.symm ▸ hcN)).mpr ⟨hcut₀, hlen₀.symm ▸ hi_le⟩
            have h1 := hall c hpc (by omega) hcut
            omega
          · omega
      split_ifs with hc1 hc2 hc2'
      · exact hprod
      · exfalso; exact hc2 (hiff.mp hc1)
      · exfalso; exact hc1 (hiff.mpr hc2')
      · exact mul_zero _

private lemma survProb_eq_sum_memConfigs {μ : ℕ → ℕ → ℝ} {p N' : ℕ} (hp : p ≤ N')
    (hsum_pre : ∀ r, 1 ≤ r → r ≤ p → (∑ i ∈ Finset.range (r + 1), μ r i) = 1) :
    open Classical in
    survProb μ p (N' - p) 0 =
      ∑ I ∈ memConfigs N',
        if ∀ c, p ≤ c → c < N' → ¬ isCutInList I c then prodMem μ 1 I else 0 := by
  classical
  unfold survProb
  rw [iterStep_one_eq_sum_memConfigs p hsum_pre (N' - p) 0, Nat.add_sub_of_le hp]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hiff :
      (∀ c, p ≤ c → c < N' → (isCutInList I c → N' - c ≤ 0)) ↔
      (∀ c, p ≤ c → c < N' → ¬ isCutInList I c) := by
    refine forall_congr' fun c => imp_congr_right fun _ => imp_congr_right fun hc => ?_
    exact ⟨fun h hcut => by have := h hcut; omega, fun hnot hcut => (hnot hcut).elim⟩
  split_ifs with h1 h2 h2'
  · rfl
  · exfalso; exact h2 (hiff.mp h1)
  · exfalso; exact h1 (hiff.mpr h2')
  · rfl

/-! ### List-Based Words `LWord Y`, Recursive Kernel Products, and Memory Configuration Bijections -/

private def tupleToList {α : Type*} : ∀ {n : ℕ}, (Fin n → α) → List α
  | 0, _ => []
  | _ + 1, f => f 0 :: tupleToList (fun i => f i.succ)

private def listToTuple {α : Type*} : ∀ (L : List α), Fin L.length → α
  | [], i => Fin.elim0 i
  | a :: rest, i => Fin.cases a (listToTuple rest) i

private def sigmaTupleCons {α : Type*} (a : α) (p : Σ n : ℕ, Fin n → α) :
    Σ n : ℕ, Fin n → α :=
  ⟨p.1 + 1, Fin.cases a p.2⟩

private def sigmaTupleEquivList (α : Type*) : (Σ n : ℕ, Fin n → α) ≃ List α where
  toFun p := tupleToList p.2
  invFun L := ⟨L.length, listToTuple L⟩
  left_inv := by
    rintro ⟨n, f⟩
    induction n with
    | zero =>
      dsimp [tupleToList, listToTuple]
      exact congrArg (Sigma.mk 0) (funext fun i => Fin.elim0 i)
    | succ n ih =>
      dsimp at ih
      change sigmaTupleCons (f 0)
        ⟨(tupleToList (fun i => f i.succ)).length, listToTuple (tupleToList (fun i => f i.succ))⟩ =
        ⟨n + 1, f⟩
      rw [ih (fun i => f i.succ)]
      dsimp [sigmaTupleCons]
      exact congrArg (Sigma.mk (n + 1)) (funext fun i => Fin.cases rfl (fun _ => rfl) i)
  right_inv := by
    intro L
    induction L with
    | nil => rfl
    | cons a rest ih =>
      dsimp [listToTuple, tupleToList]
      exact congrArg (List.cons a) ih

private abbrev LWord {d : ℕ} (Y : Set (RVec d)) : Type :=
  BLIrr Y × List (AIrr Y) × BRIrr Y

private def sigmaWordEquivLWord {d : ℕ} (Y : Set (RVec d)) :
    (Σ n : ℕ, Word Y n) ≃ LWord Y where
  toFun p := (p.2.1, tupleToList p.2.2.1, p.2.2.2)
  invFun lw := ⟨lw.2.1.length, (lw.1, listToTuple lw.2.1, lw.2.2)⟩
  left_inv := by
    rintro ⟨n, bL, γ, bR⟩
    let liftW : (Σ k : ℕ, Fin k → AIrr Y) → Σ k : ℕ, Word Y k :=
      fun q => ⟨q.1, (bL, q.2, bR)⟩
    exact congrArg liftW ((sigmaTupleEquivList (AIrr Y)).left_inv ⟨n, γ⟩)
  right_inv := by
    rintro ⟨bL, L, bR⟩
    have hr := (sigmaTupleEquivList (AIrr Y)).right_inv L
    dsimp [sigmaTupleEquivList] at hr
    dsimp
    rw [hr]

private def lwordDisp {d : ℕ} {Y : Set (RVec d)} (lw : LWord Y) : ZLat d :=
  lw.1.y + sufDisp lw.2.1 + lw.2.2.y

private lemma sufDisp_append {d : ℕ} {Y : Set (RVec d)} (L₁ L₂ : List (AIrr Y)) :
    sufDisp (L₁ ++ L₂) = sufDisp L₁ + sufDisp L₂ := by
  induction L₁ with
  | nil => simp [sufDisp]
  | cons γ rest ih =>
    dsimp [sufDisp]
    rw [ih, add_assoc]

private lemma tupleToList_disp {d : ℕ} {Y : Set (RVec d)} :
    ∀ {n : ℕ} (γ : Fin n → AIrr Y), (∑ i : Fin n, (γ i).y) = sufDisp (tupleToList γ)
  | 0, _ => by simp [tupleToList, sufDisp]
  | _ + 1, γ => by
    rw [Fin.sum_univ_succ, tupleToList_disp (fun i => γ i.succ)]
    rfl

private noncomputable def listMidProdA (d : ℕ) (β : ℝ) {Y : Set (RVec d)} :
    List (AIrr Y) → ℝ
  | [] => 1
  | γ :: rest => a_cluster d β γ.C γ.y * listMidProdA d β rest

private lemma listMidProdA_append (d : ℕ) (β : ℝ) {Y : Set (RVec d)}
    (L₁ L₂ : List (AIrr Y)) :
    listMidProdA d β (L₁ ++ L₂) = listMidProdA d β L₁ * listMidProdA d β L₂ := by
  induction L₁ with
  | nil => simp [listMidProdA]
  | cons γ rest ih =>
    dsimp [listMidProdA]
    rw [ih, mul_assoc]

private lemma listMidProdA_nonneg {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) {Y : Set (RVec d)} :
    ∀ L : List (AIrr Y), 0 ≤ listMidProdA d β L
  | [] => zero_le_one
  | γ :: rest => mul_nonneg (a_cluster_nonneg hβ γ.C γ.y) (listMidProdA_nonneg hβ rest)

private noncomputable def listMidProdPhi (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)} :
    Hist Y → List (AIrr Y) → ℝ
  | _h, [] => 1
  | h, γ :: rest => phiTrans d u γ.C.verts h * listMidProdPhi d u (h.snoc γ) rest

private lemma tupleToList_prodA_and_phi {d : ℕ} (u : ℝ × ℝ) {Y : Set (RVec d)} :
    ∀ {n : ℕ} (h : Hist Y) (γ : Fin n → AIrr Y),
      (∏ i : Fin n, a_cluster d u.1 (γ i).C (γ i).y) = listMidProdA d u.1 (tupleToList γ) ∧
      (∏ i : Fin n, phiTrans d u (γ i).C.verts (histPrefix h γ i.castSucc)) =
        listMidProdPhi d u h (tupleToList γ) ∧
      histPrefix h γ (Fin.last n) = h.appendList (tupleToList γ)
  | 0, _h, _γ => ⟨by simp [tupleToList, listMidProdA],
      by simp [tupleToList, listMidProdPhi], rfl⟩
  | n + 1, h, γ => by
    rcases tupleToList_prodA_and_phi u (h.snoc (γ 0)) (fun i => γ i.succ) with ⟨hA, hP, hlast⟩
    refine ⟨?_, ?_, hlast⟩
    · rw [Fin.prod_univ_succ, hA]; rfl
    · rw [Fin.prod_univ_succ]
      change phiTrans d u (γ 0).C.verts h *
          (∏ i : Fin n, phiTrans d u (γ i.succ).C.verts
            (histPrefix (h.snoc (γ 0)) (fun j => γ j.succ) i.castSucc)) =
        phiTrans d u (γ 0).C.verts h * listMidProdPhi d u (h.snoc (γ 0)) (tupleToList fun i => γ i.succ)
      rw [hP]

private noncomputable def midDeltaProd (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (bL : BLIrr Y) (L_pref : List (AIrr Y)) : List (AIrr Y) → List ℕ → ℝ
  | [], [] => 1
  | γ :: L_rest, m :: I_rest =>
      deltaStep d u γ.C.verts bL L_pref m *
        midDeltaProd d u bL (L_pref ++ [γ]) L_rest I_rest
  | _, _ => 0

private noncomputable def tailDeltaProd (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (bL : BLIrr Y) (L_pref : List (AIrr Y)) (bR : BRIrr Y) : List (AIrr Y) → List ℕ → ℝ
  | [], [m] => deltaStep d u bR.C.verts bL L_pref m
  | γ :: L_rest, m :: I_rest =>
      deltaStep d u γ.C.verts bL L_pref m *
        tailDeltaProd d u bL (L_pref ++ [γ]) bR L_rest I_rest
  | _, _ => 0

private lemma midDeltaProd_append (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (bL : BLIrr Y) (L_pref L₁ L₂ : List (AIrr Y)) (I₁ I₂ : List ℕ)
    (hlen₁ : I₁.length = L₁.length) :
    midDeltaProd d u bL L_pref (L₁ ++ L₂) (I₁ ++ I₂) =
      midDeltaProd d u bL L_pref L₁ I₁ *
        midDeltaProd d u bL (L_pref ++ L₁) L₂ I₂ := by
  induction L₁ generalizing L_pref I₁ with
  | nil =>
    obtain rfl : I₁ = [] := List.length_eq_zero_iff.mp hlen₁
    simp [midDeltaProd]
  | cons γ rest ih =>
    cases I₁ with
    | nil => simp at hlen₁
    | cons m I_rest =>
      have hlen' : I_rest.length = rest.length := Nat.succ.inj hlen₁
      dsimp [midDeltaProd]
      rw [ih (L_pref ++ [γ]) I_rest hlen', mul_assoc]
      have hassoc : (L_pref ++ [γ]) ++ rest = L_pref ++ (γ :: rest) := by simp
      rw [hassoc]

private lemma tailDeltaProd_append (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (bL : BLIrr Y) (L_pref L₁ L₂ : List (AIrr Y)) (bR : BRIrr Y) (I₁ I₂ : List ℕ)
    (hlen₁ : I₁.length = L₁.length) :
    tailDeltaProd d u bL L_pref bR (L₁ ++ L₂) (I₁ ++ I₂) =
      midDeltaProd d u bL L_pref L₁ I₁ *
        tailDeltaProd d u bL (L_pref ++ L₁) bR L₂ I₂ := by
  induction L₁ generalizing L_pref I₁ with
  | nil =>
    obtain rfl : I₁ = [] := List.length_eq_zero_iff.mp hlen₁
    simp [midDeltaProd]
  | cons γ rest ih =>
    cases I₁ with
    | nil => simp at hlen₁
    | cons m I_rest =>
      have hlen' : I_rest.length = rest.length := Nat.succ.inj hlen₁
      dsimp [tailDeltaProd, midDeltaProd]
      rw [ih (L_pref ++ [γ]) I_rest hlen', mul_assoc]
      have hassoc : (L_pref ++ [γ]) ++ rest = L_pref ++ (γ :: rest) := by simp
      rw [hassoc]

private def pieceVerts {d : ℕ} {Y : Set (RVec d)} (L : List (AIrr Y)) (bR : BRIrr Y)
    (k : ℕ) : Finset (ZLat d) :=
  match L[k]? with
  | some γ => γ.C.verts
  | none => bR.C.verts

private lemma pieceVerts_valid {d : ℕ} {Y : Set (RVec d)} (L : List (AIrr Y)) (bR : BRIrr Y)
    (k : ℕ) :
    (0 : ZLat d) ∈ pieceVerts L bR k ∧
    ∀ y ∈ pieceVerts L bR k, y = 0 ∨ zToR y ∈ Y := by
  unfold pieceVerts
  cases L[k]? with
  | none => exact ⟨bR.zero_mem, bR.verts_right⟩
  | some γ => exact ⟨γ.zero_mem, fun y hy => (γ.verts_mid y hy).1⟩

private noncomputable def rawKernel (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (bL : BLIrr Y) (L : List (AIrr Y)) (bR : BRIrr Y) (r m : ℕ) : ℝ :=
  deltaStep d u (pieceVerts L bR (r - 1)) bL (L.take (r - 1)) m

private lemma tailDeltaProd_eq_prodMem (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (bL : BLIrr Y) (L_pref L_rem : List (AIrr Y)) (bR : BRIrr Y) (I_rem : List ℕ)
    (hlen : I_rem.length = L_rem.length + 1) :
    tailDeltaProd d u bL L_pref bR L_rem I_rem =
      prodMem (rawKernel d u bL (L_pref ++ L_rem) bR) (L_pref.length + 1) I_rem := by
  induction L_rem generalizing L_pref I_rem with
  | nil =>
    cases I_rem with
    | nil => simp at hlen
    | cons m rest =>
      obtain rfl : rest = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hlen)
      dsimp [tailDeltaProd, prodMem, rawKernel, pieceVerts]
      rw [List.append_nil, mul_one, List.getElem?_eq_none le_rfl, List.take_length]
  | cons γ L_rest ih =>
    cases I_rem with
    | nil => simp at hlen
    | cons m I_rest =>
      have hlen' : I_rest.length = L_rest.length + 1 := Nat.succ.inj hlen
      dsimp [tailDeltaProd, prodMem]
      have hassoc : (L_pref ++ [γ]) ++ L_rest = L_pref ++ (γ :: L_rest) := by simp
      have hlen_p : (L_pref ++ [γ]).length + 1 = L_pref.length + 1 + 1 := by simp
      rw [ih (L_pref ++ [γ]) I_rest hlen', hassoc, hlen_p]
      congr 1
      dsimp [rawKernel, pieceVerts]
      have hget : (L_pref ++ (γ :: L_rest))[L_pref.length]? = some γ := by
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have htake : (L_pref ++ (γ :: L_rest)).take L_pref.length = L_pref := List.take_left
      rw [hget, htake]

private lemma midDeltaProd_eq_prodMem (d : ℕ) (u : ℝ × ℝ) {Y : Set (RVec d)}
    (bL : BLIrr Y) (L_pref L_rem : List (AIrr Y)) (bR : BRIrr Y) (I_rem : List ℕ)
    (hlen : I_rem.length = L_rem.length) :
    midDeltaProd d u bL L_pref L_rem I_rem =
      prodMem (rawKernel d u bL (L_pref ++ L_rem) bR) (L_pref.length + 1) I_rem := by
  induction L_rem generalizing L_pref I_rem with
  | nil =>
    obtain rfl : I_rem = [] := List.length_eq_zero_iff.mp hlen
    rfl
  | cons γ L_rest ih =>
    cases I_rem with
    | nil => simp at hlen
    | cons m I_rest =>
      have hlen' : I_rest.length = L_rest.length := Nat.succ.inj hlen
      dsimp [midDeltaProd, prodMem]
      have hassoc : (L_pref ++ [γ]) ++ L_rest = L_pref ++ (γ :: L_rest) := by simp
      have hlen_p : (L_pref ++ [γ]).length + 1 = L_pref.length + 1 + 1 := by simp
      rw [ih (L_pref ++ [γ]) I_rest hlen', hassoc, hlen_p]
      congr 1
      dsimp [rawKernel, pieceVerts]
      have hget : (L_pref ++ (γ :: L_rest))[L_pref.length]? = some γ := by
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have htake : (L_pref ++ (γ :: L_rest)).take L_pref.length = L_pref := List.take_left
      rw [hget, htake]

private lemma mid_and_tail_suffix_local {d : ℕ} {u : ℝ × ℝ} {Y : Set (RVec d)}
    (hloc : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL₁ bL₂ : BLIrr Y) (L_pre L_loc : List (AIrr Y)) (m : ℕ),
        m ≤ L_loc.length →
          deltaStep d u S_piece bL₁ (L_pre ++ L_loc) m =
          deltaStep d u S_piece bL₂ L_loc m)
    (bL₁ bL₂ : BLIrr Y) (L_pre : List (AIrr Y)) (bR : BRIrr Y) :
    (∀ (L_loc L_rem : List (AIrr Y)) (I_rem : List ℕ),
      I_rem.length = L_rem.length →
      (∀ k : ℕ, (hk : k < I_rem.length) → I_rem[k]'hk ≤ L_loc.length + k) →
      midDeltaProd d u bL₁ (L_pre ++ L_loc) L_rem I_rem =
        midDeltaProd d u bL₂ L_loc L_rem I_rem) ∧
    (∀ (L_loc L_rem : List (AIrr Y)) (I_rem : List ℕ),
      I_rem.length = L_rem.length + 1 →
      (∀ k : ℕ, (hk : k < I_rem.length) → I_rem[k]'hk ≤ L_loc.length + k) →
      tailDeltaProd d u bL₁ (L_pre ++ L_loc) bR L_rem I_rem =
        tailDeltaProd d u bL₂ L_loc bR L_rem I_rem) := by
  constructor
  · intro L_loc L_rem
    induction L_rem generalizing L_loc with
    | nil =>
      intro I_rem hlen _
      obtain rfl : I_rem = [] := List.length_eq_zero_iff.mp hlen
      rfl
    | cons γ L_rest ih =>
      intro I_rem hlen hb
      cases I_rem with
      | nil => simp at hlen
      | cons m I_rest =>
        dsimp [midDeltaProd]
        have hm : m ≤ L_loc.length := by simpa using hb 0 (Nat.zero_lt_succ _)
        have hhead := hloc γ.C.verts γ.zero_mem (fun y hy => (γ.verts_mid y hy).1)
          bL₁ bL₂ L_pre L_loc m hm
        have hassoc : (L_pre ++ L_loc) ++ [γ] = L_pre ++ (L_loc ++ [γ]) := by simp
        rw [hhead, hassoc, ih (L_loc ++ [γ]) I_rest (Nat.succ.inj hlen)]
        intro k hk
        have hk1 := hb (k + 1) (Nat.succ_lt_succ hk)
        have hlen_loc : (L_loc ++ [γ]).length = L_loc.length + 1 := by simp
        change I_rest[k]'hk ≤ L_loc.length + (k + 1) at hk1
        omega
  · intro L_loc L_rem
    induction L_rem generalizing L_loc with
    | nil =>
      intro I_rem hlen hb
      cases I_rem with
      | nil => simp at hlen
      | cons m rest =>
        obtain rfl : rest = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hlen)
        dsimp [tailDeltaProd]
        have hm : m ≤ L_loc.length := by simpa using hb 0 (Nat.zero_lt_succ _)
        exact hloc bR.C.verts bR.zero_mem bR.verts_right bL₁ bL₂ L_pre L_loc m hm
    | cons γ L_rest ih =>
      intro I_rem hlen hb
      cases I_rem with
      | nil => simp at hlen
      | cons m I_rest =>
        dsimp [tailDeltaProd]
        have hm : m ≤ L_loc.length := by simpa using hb 0 (Nat.zero_lt_succ _)
        have hhead := hloc γ.C.verts γ.zero_mem (fun y hy => (γ.verts_mid y hy).1)
          bL₁ bL₂ L_pre L_loc m hm
        have hassoc : (L_pre ++ L_loc) ++ [γ] = L_pre ++ (L_loc ++ [γ]) := by simp
        rw [hhead, hassoc, ih (L_loc ++ [γ]) I_rest (Nat.succ.inj hlen)]
        intro k hk
        have hk1 := hb (k + 1) (Nat.succ_lt_succ hk)
        have hlen_loc : (L_loc ++ [γ]).length = L_loc.length + 1 := by simp
        change I_rest[k]'hk ≤ L_loc.length + (k + 1) at hk1
        omega

private lemma sum_memConfigs_tailDeltaProd {d : ℕ} {u : ℝ × ℝ} {Y : Set (RVec d)}
    (htele_step : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)),
        (∑ m ∈ Finset.range (L_pref.length + 2), deltaStep d u S_piece bL L_pref m) =
          phiTrans d u S_piece ((Hist.base bL).appendList L_pref))
    (bL : BLIrr Y) (L : List (AIrr Y)) (bR : BRIrr Y) :
    (∑ I ∈ memConfigs (L.length + 1), tailDeltaProd d u bL [] bR L I) =
      listMidProdPhi d u (Hist.base bL) L *
        phiTrans d u bR.C.verts ((Hist.base bL).appendList L) := by
  have hmid_prod : ∀ (L_rem L_pref : List (AIrr Y)),
      (∏ r ∈ Finset.range L_rem.length,
        phiTrans d u (pieceVerts (L_pref ++ L_rem) bR (L_pref.length + r))
          ((Hist.base bL).appendList ((L_pref ++ L_rem).take (L_pref.length + r)))) =
      listMidProdPhi d u ((Hist.base bL).appendList L_pref) L_rem := by
    intro L_rem
    induction L_rem with
    | nil => intro _; simp [listMidProdPhi]
    | cons γ L_rest ih =>
      intro L_pref
      rw [List.length_cons, Finset.prod_range_succ']
      dsimp [listMidProdPhi]
      have h0_S : pieceVerts (L_pref ++ (γ :: L_rest)) bR L_pref.length = γ.C.verts := by
        dsimp [pieceVerts]
        rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      have h0_take : (L_pref ++ (γ :: L_rest)).take L_pref.length = L_pref := List.take_left
      rw [h0_S, h0_take, mul_comm _ (phiTrans d u γ.C.verts _)]
      congr 1
      have hsnoc : ((Hist.base bL).appendList L_pref).snoc γ =
          (Hist.base bL).appendList (L_pref ++ [γ]) := by
        rw [Hist.appendList_append]; rfl
      rw [hsnoc, ← ih (L_pref ++ [γ])]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hassoc : (L_pref ++ [γ]) ++ L_rest = L_pref ++ (γ :: L_rest) := by simp
      have hlen_p : (L_pref ++ [γ]).length + r = L_pref.length + (r + 1) := by simp; omega
      rw [hassoc, hlen_p]
  -- Evaluate sum over memConfigs (K) of prodMem (rawKernel d u bL L bR) 1
  have hsum_K : ∀ K ≤ L.length + 1,
      (∑ I ∈ memConfigs K, prodMem (rawKernel d u bL L bR) 1 I) =
        ∏ r ∈ Finset.range K,
          phiTrans d u (pieceVerts L bR r) ((Hist.base bL).appendList (L.take r)) := by
    intro K
    induction K with
    | zero => intro _; simp [memConfigs, prodMem]
    | succ K ih =>
      intro hK
      rw [sum_memConfigs_succ, Finset.prod_range_succ, ← ih (by omega)]
      have hstep : ∀ I₀ ∈ memConfigs K,
          (∑ m ∈ Finset.range (K + 2), prodMem (rawKernel d u bL L bR) 1 (I₀ ++ [m])) =
            prodMem (rawKernel d u bL L bR) 1 I₀ *
              phiTrans d u (pieceVerts L bR K) ((Hist.base bL).appendList (L.take K)) := by
        intro I₀ hI₀
        have hlen₀ : I₀.length = K := ((mem_memConfigs_iff K I₀).mp hI₀).1
        have hcongr : ∀ m ∈ Finset.range (K + 2),
            prodMem (rawKernel d u bL L bR) 1 (I₀ ++ [m]) =
              prodMem (rawKernel d u bL L bR) 1 I₀ * rawKernel d u bL L bR (K + 1) m := by
          intro m _
          rw [prodMem_append, hlen₀, show 1 + K = K + 1 by omega]
          simp [prodMem]
        rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
        congr 1
        dsimp [rawKernel]
        have htake_len : (L.take K).length = K := List.length_take_of_le (by omega)
        have hrange : Finset.range (K + 2) = Finset.range ((L.take K).length + 2) := by
          rw [htake_len]
        rcases pieceVerts_valid L bR K with ⟨h0S, hS_cone⟩
        rw [hrange]
        exact htele_step (pieceVerts L bR K) h0S hS_cone bL (L.take K)
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
  have hcongr_top : ∀ I ∈ memConfigs (L.length + 1),
      tailDeltaProd d u bL [] bR L I = prodMem (rawKernel d u bL L bR) 1 I := by
    intro I hI
    have hlen : I.length = L.length + 1 := ((mem_memConfigs_iff _ I).mp hI).1
    simpa using tailDeltaProd_eq_prodMem d u bL [] L bR I hlen
  rw [Finset.sum_congr rfl hcongr_top, hsum_K (L.length + 1) le_rfl, Finset.prod_range_succ]
  have hlast_S : pieceVerts L bR L.length = bR.C.verts := by
    dsimp [pieceVerts]; rw [List.getElem?_eq_none le_rfl]
  have hlast_take : L.take L.length = L := List.take_length
  rw [hlast_S, hlast_take]
  congr 1
  have hm0 := hmid_prod L []
  simpa only [List.nil_append, List.length_nil, zero_add, Hist.appendList] using hm0

/-! ### Cut-Free Block Structures and Unique Cut Decomposition Bijection -/

private structure ValidFullConfig {d : ℕ} (Y : Set (RVec d)) where
  bL : BLIrr Y
  L : List (AIrr Y)
  bR : BRIrr Y
  I : List ℕ
  len_eq : I.length = L.length + 1
  bound : ∀ k : ℕ, (hk : k < I.length) → I[k]'hk ≤ k + 1

private lemma validFullConfig_ext {d : ℕ} {Y : Set (RVec d)} {a b : ValidFullConfig Y}
    (hbL : a.bL = b.bL) (hL : a.L = b.L) (hbR : a.bR = b.bR) (hI : a.I = b.I) : a = b := by
  cases a; cases b; cases hbL; cases hL; cases hbR; cases hI; rfl

private structure CutFreeLeft {d : ℕ} (Y : Set (RVec d)) where
  bL : BLIrr Y
  L : List (AIrr Y)
  I : List ℕ
  len_eq : I.length = L.length
  bound : ∀ k : ℕ, (hk : k < I.length) → I[k]'hk ≤ k + 1
  no_cut : ∀ c < I.length, ¬ isCutInList I c

private lemma cutFreeLeft_ext {d : ℕ} {Y : Set (RVec d)} {a b : CutFreeLeft Y}
    (hbL : a.bL = b.bL) (hL : a.L = b.L) (hI : a.I = b.I) : a = b := by
  cases a; cases b; cases hbL; cases hL; cases hI; rfl

private structure CutFreeMid {d : ℕ} (Y : Set (RVec d)) where
  L : List (AIrr Y)
  I : List ℕ
  L_pos : 1 ≤ L.length
  len_eq : I.length = L.length
  bound : ∀ k : ℕ, (hk : k < I.length) → I[k]'hk ≤ k
  no_cut : ∀ c, 1 ≤ c → c < I.length → ¬ isCutInList I c

private lemma cutFreeMid_ext {d : ℕ} {Y : Set (RVec d)} {a b : CutFreeMid Y}
    (hL : a.L = b.L) (hI : a.I = b.I) : a = b := by
  cases a; cases b; cases hL; cases hI; rfl

private structure CutFreeRight {d : ℕ} (Y : Set (RVec d)) where
  L : List (AIrr Y)
  bR : BRIrr Y
  I : List ℕ
  len_eq : I.length = L.length + 1
  bound : ∀ k : ℕ, (hk : k < I.length) → I[k]'hk ≤ k
  no_cut : ∀ c, 1 ≤ c → c < I.length → ¬ isCutInList I c

private lemma cutFreeRight_ext {d : ℕ} {Y : Set (RVec d)} {a b : CutFreeRight Y}
    (hL : a.L = b.L) (hbR : a.bR = b.bR) (hI : a.I = b.I) : a = b := by
  cases a; cases b; cases hL; cases hbR; cases hI; rfl

private structure PostCutConfig {d : ℕ} (Y : Set (RVec d)) where
  L : List (AIrr Y)
  bR : BRIrr Y
  I : List ℕ
  len_eq : I.length = L.length + 1
  bound : ∀ k : ℕ, (hk : k < I.length) → I[k]'hk ≤ k

private lemma postCutConfig_ext {d : ℕ} {Y : Set (RVec d)} {a b : PostCutConfig Y}
    (hL : a.L = b.L) (hbR : a.bR = b.bR) (hI : a.I = b.I) : a = b := by
  cases a; cases b; cases hL; cases hbR; cases hI; rfl

private lemma isCutInList_append_iff_before {I₁ I₂ : List ℕ}
    (hI₂_nonempty : 1 ≤ I₂.length)
    (hI₂_cut : ∀ s : ℕ, (hs : s < I₂.length) → I₂[s]'hs ≤ s)
    {c : ℕ} (hc : c ≤ I₁.length) :
    isCutInList (I₁ ++ I₂) c ↔ (c = I₁.length ∨ isCutInList I₁ c) := by
  by_cases hceq : c = I₁.length
  · subst hceq
    simp only [true_or, iff_true]
    refine ⟨by rw [List.length_append]; omega, fun k hk hk_ge => ?_⟩
    have hk_sub : k - I₁.length < I₂.length := by
      rw [List.length_append] at hk; omega
    rw [List.getElem_append_right hk_ge]
    exact hI₂_cut (k - I₁.length) hk_sub
  · have hclt : c < I₁.length := Nat.lt_of_le_of_ne hc hceq
    simp only [hceq, false_or]
    unfold isCutInList
    constructor
    · rintro ⟨_, hall⟩
      refine ⟨hclt, fun k hk hk_ge => ?_⟩
      have hk' : k < (I₁ ++ I₂).length := by rw [List.length_append]; omega
      have h1 := hall k hk' hk_ge
      rwa [List.getElem_append_left hk] at h1
    · rintro ⟨_, hall₁⟩
      refine ⟨by rw [List.length_append]; omega, fun k hk hk_ge => ?_⟩
      by_cases hlt : k < I₁.length
      · rw [List.getElem_append_left hlt]
        exact hall₁ k hlt hk_ge
      · have hk_ge₁ : I₁.length ≤ k := not_lt.mp hlt
        have hk_sub : k - I₁.length < I₂.length := by
          rw [List.length_append] at hk; omega
        rw [List.getElem_append_right hk_ge₁]
        have := hI₂_cut (k - I₁.length) hk_sub
        omega

private lemma isCutInList_append_iff_after (I₁ I₂ : List ℕ) (s : ℕ) :
    isCutInList (I₁ ++ I₂) (I₁.length + s) ↔ isCutInList I₂ s := by
  unfold isCutInList
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨by rw [List.length_append] at hlen; omega, fun k hk hk_ge => ?_⟩
    have hk' : I₁.length + k < (I₁ ++ I₂).length := by
      rw [List.length_append]; exact Nat.add_lt_add_left hk _
    have h1 := hall (I₁.length + k) hk' (Nat.add_le_add_left hk_ge _)
    have hget : (I₁ ++ I₂)[I₁.length + k]'hk' = I₂[k]'hk := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    simpa [hget, Nat.add_sub_add_left] using h1
  · rintro ⟨hs_lt, hall₂⟩
    refine ⟨by rw [List.length_append]; omega, fun k hk hk_ge => ?_⟩
    have hk_ge₁ : I₁.length ≤ k := by omega
    have hk_sub : k - I₁.length < I₂.length := by
      rw [List.length_append] at hk; omega
    rw [List.getElem_append_right hk_ge₁]
    have h1 := hall₂ (k - I₁.length) hk_sub (by omega)
    have hsub : k - I₁.length - s = k - (I₁.length + s) := by omega
    rwa [hsub] at h1

private noncomputable def firstCutSplitEquiv {d : ℕ} (Y : Set (RVec d)) :
    {cfg : ValidFullConfig Y // ∃ c < cfg.I.length, isCutInList cfg.I c} ≃
      CutFreeLeft Y × PostCutConfig Y where
  toFun := fun ⟨cfg, hex⟩ =>
    letI := Classical.decPred (fun c => c < cfg.I.length ∧ isCutInList cfg.I c)
    let c₀ := Nat.find hex
    have hc₀_spec := Nat.find_spec hex
    have hc₀_le_L : c₀ ≤ cfg.L.length := by have := cfg.len_eq; omega
    have hI_split : cfg.I = cfg.I.take c₀ ++ cfg.I.drop c₀ := (List.take_append_drop c₀ cfg.I).symm
    have hdrop_len : (cfg.I.drop c₀).length = (cfg.L.drop c₀).length + 1 := by
      rw [List.length_drop, List.length_drop, cfg.len_eq]; omega
    have hdrop_bound : ∀ s : ℕ, (hs : s < (cfg.I.drop c₀).length) → (cfg.I.drop c₀)[s]'hs ≤ s := by
      intro s hs
      have hs_tot : c₀ + s < cfg.I.length := by
        rw [List.length_drop] at hs; omega
      have hget : (cfg.I.drop c₀)[s]'hs = cfg.I[c₀ + s]'hs_tot := by simp
      rw [hget]
      have h1 := hc₀_spec.2.2 (c₀ + s) hs_tot (Nat.le_add_right c₀ s)
      dsimp [c₀] at h1 ⊢
      omega
    have htake_len : (cfg.I.take c₀).length = (cfg.L.take c₀).length := by
      rw [List.length_take_of_le hc₀_spec.1.le, List.length_take_of_le hc₀_le_L]
    have htake_bound : ∀ k : ℕ, (hk : k < (cfg.I.take c₀).length) → (cfg.I.take c₀)[k]'hk ≤ k + 1 := by
      intro k hk
      have hk_tot : k < cfg.I.length := by
        rw [List.length_take] at hk; omega
      have hget : (cfg.I.take c₀)[k]'hk = cfg.I[k]'hk_tot := by simp
      rw [hget]
      exact cfg.bound k hk_tot
    have htake_nocut : ∀ c < (cfg.I.take c₀).length, ¬ isCutInList (cfg.I.take c₀) c := by
      intro c hc hcut_take
      have hc_lt_c0 : c < c₀ := by
        rwa [List.length_take_of_le hc₀_spec.1.le] at hc
      have hcut_full : isCutInList cfg.I c := by
        rw [hI_split]
        have hlen1 : (cfg.I.take c₀).length = c₀ := List.length_take_of_le hc₀_spec.1.le
        exact (isCutInList_append_iff_before (by omega) hdrop_bound
          (by rw [hlen1]; exact hc_lt_c0.le)).mpr (Or.inr hcut_take)
      exact Nat.find_min hex hc_lt_c0 ⟨lt_trans hc_lt_c0 hc₀_spec.1, hcut_full⟩
    (⟨cfg.bL, cfg.L.take c₀, cfg.I.take c₀, htake_len, htake_bound, htake_nocut⟩,
     ⟨cfg.L.drop c₀, cfg.bR, cfg.I.drop c₀, hdrop_len, hdrop_bound⟩)
  invFun := fun ⟨blkL, post⟩ =>
    have hlen : (blkL.I ++ post.I).length = (blkL.L ++ post.L).length + 1 := by
      rw [List.length_append, List.length_append, blkL.len_eq, post.len_eq, add_assoc]
    have hbound : ∀ k : ℕ, (hk : k < (blkL.I ++ post.I).length) → (blkL.I ++ post.I)[k]'hk ≤ k + 1 := by
      intro k hk
      by_cases hlt : k < blkL.I.length
      · rw [List.getElem_append_left hlt]
        exact blkL.bound k hlt
      · have hge : blkL.I.length ≤ k := not_lt.mp hlt
        have hsub : k - blkL.I.length < post.I.length := by
          rw [List.length_append] at hk; omega
        rw [List.getElem_append_right hge]
        have := post.bound (k - blkL.I.length) hsub
        omega
    have hcut_c0 : isCutInList (blkL.I ++ post.I) blkL.I.length :=
      (isCutInList_append_iff_before (by have := post.len_eq; omega) post.bound le_rfl).mpr
        (Or.inl rfl)
    ⟨⟨blkL.bL, blkL.L ++ post.L, post.bR, blkL.I ++ post.I, hlen, hbound⟩,
      ⟨blkL.I.length, hcut_c0.1, hcut_c0⟩⟩
  left_inv := by
    rintro ⟨cfg, hex⟩
    apply Subtype.ext
    dsimp only
    exact validFullConfig_ext rfl (List.take_append_drop _ _) rfl (List.take_append_drop _ _)
  right_inv := by
    rintro ⟨blkL, post⟩
    dsimp only
    have hpost_pos : 1 ≤ post.I.length := by have := post.len_eq; omega
    have hcut_at : isCutInList (blkL.I ++ post.I) blkL.I.length :=
      (isCutInList_append_iff_before hpost_pos post.bound le_rfl).mpr (Or.inl rfl)
    have hfind_eq : ∀ (inst : DecidablePred (fun c => c < (blkL.I ++ post.I).length ∧ isCutInList (blkL.I ++ post.I) c))
        (hex : ∃ c < (blkL.I ++ post.I).length, isCutInList (blkL.I ++ post.I) c),
        @Nat.find _ inst hex = blkL.I.length := by
      intro inst hex
      apply le_antisymm (@Nat.find_min' _ inst hex _ ⟨hcut_at.1, hcut_at⟩)
      by_contra hlt
      push Not at hlt
      have hspec := (@Nat.find_spec _ inst hex).2
      rcases (isCutInList_append_iff_before hpost_pos post.bound hlt.le).mp hspec with heq | hcutL
      · omega
      · exact blkL.no_cut _ hlt hcutL
    apply Prod.ext
    · refine cutFreeLeft_ext rfl ?_ ?_
      · dsimp only; rw [hfind_eq, blkL.len_eq]; exact List.take_left
      · dsimp only; rw [hfind_eq]; exact List.take_left
    · refine postCutConfig_ext ?_ rfl ?_
      · dsimp only; rw [hfind_eq, blkL.len_eq]; exact List.drop_left
      · dsimp only; rw [hfind_eq]; exact List.drop_left

private noncomputable def postCutCount {d : ℕ} {Y : Set (RVec d)} (p : PostCutConfig Y) : ℕ :=
  open Classical in ((Finset.Ico 1 p.I.length).filter (fun c => isCutInList p.I c)).card

private noncomputable def postCutZeroEquiv {d : ℕ} (Y : Set (RVec d)) :
    {p : PostCutConfig Y // postCutCount p = 0} ≃ CutFreeRight Y where
  toFun := fun ⟨p, h0⟩ =>
    ⟨p.L, p.bR, p.I, p.len_eq, p.bound, fun c hc1 hc_lt hcut => by
      classical
      have hmem : c ∈ (Finset.Ico 1 p.I.length).filter (fun x => isCutInList p.I x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hc1, hc_lt⟩, hcut⟩
      unfold postCutCount at h0
      rw [Finset.card_eq_zero.mp h0] at hmem
      exact Finset.notMem_empty c hmem⟩
  invFun := fun blkR =>
    ⟨⟨blkR.L, blkR.bR, blkR.I, blkR.len_eq, blkR.bound⟩, by
      classical
      unfold postCutCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c hc
      rcases Finset.mem_Ico.mp hc with ⟨hc1, hc_lt⟩
      exact blkR.no_cut c hc1 hc_lt⟩
  left_inv := fun ⟨_p, _⟩ => Subtype.ext (postCutConfig_ext rfl rfl rfl)
  right_inv := fun _blkR => cutFreeRight_ext rfl rfl rfl

private lemma postCutCount_append_mid {d : ℕ} {Y : Set (RVec d)}
    (blkM : CutFreeMid Y) (p' : PostCutConfig Y)
    (hlen : (blkM.I ++ p'.I).length = (blkM.L ++ p'.L).length + 1)
    (hbound : ∀ k : ℕ, (hk : k < (blkM.I ++ p'.I).length) → (blkM.I ++ p'.I)[k]'hk ≤ k) :
    postCutCount ⟨blkM.L ++ p'.L, p'.bR, blkM.I ++ p'.I, hlen, hbound⟩ =
      postCutCount p' + 1 := by
  classical
  let c₁ := blkM.I.length
  have hc₁_ge1 : 1 ≤ c₁ := by dsimp [c₁]; rw [blkM.len_eq]; exact blkM.L_pos
  have hp'_pos : 1 ≤ p'.I.length := by have := p'.len_eq; omega
  let S_tot := (Finset.Ico 1 (blkM.I ++ p'.I).length).filter
    (fun c => isCutInList (blkM.I ++ p'.I) c)
  let S_tail := (Finset.Ico 1 p'.I.length).filter (fun s => isCutInList p'.I s)
  have hset : S_tot = insert c₁ (S_tail.image (· + c₁)) := by
    ext c
    simp only [S_tot, S_tail, Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hc1, hc_lt⟩, hcut⟩
      by_cases hle : c ≤ c₁
      · rcases (isCutInList_append_iff_before hp'_pos p'.bound hle).mp hcut with rfl | hcutM
        · exact Or.inl rfl
        · exfalso
          exact blkM.no_cut c hc1 (Nat.lt_of_le_of_ne hle (by
            intro heq; subst heq; exact Nat.lt_irrefl _ hcutM.1)) hcutM
      · right
        have hgt : c₁ < c := not_le.mp hle
        refine ⟨c - c₁, ⟨⟨by omega, ?_⟩, ?_⟩, by omega⟩
        · rw [List.length_append] at hc_lt; dsimp [c₁] at *; omega
        · have hceq : c = blkM.I.length + (c - c₁) := by dsimp [c₁]; omega
          rw [hceq] at hcut
          exact (isCutInList_append_iff_after blkM.I p'.I (c - c₁)).mp hcut
    · rintro (rfl | ⟨s, ⟨⟨hs1, hs_lt⟩, hcut_s⟩, rfl⟩)
      · refine ⟨⟨hc₁_ge1, by rw [List.length_append]; dsimp [c₁]; omega⟩, ?_⟩
        exact (isCutInList_append_iff_before hp'_pos p'.bound le_rfl).mpr (Or.inl rfl)
      · refine ⟨⟨by omega, by rw [List.length_append]; dsimp [c₁]; omega⟩, ?_⟩
        rw [add_comm s c₁]
        exact (isCutInList_append_iff_after blkM.I p'.I s).mpr hcut_s
  have hnot : c₁ ∉ S_tail.image (· + c₁) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨s, hs, heq⟩
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp (Finset.mem_filter.mp hs).1).1
    omega
  unfold postCutCount
  change S_tot.card = S_tail.card + 1
  rw [hset, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (add_left_injective c₁)]

set_option maxHeartbeats 400000 in
private noncomputable def postCutStepEquiv {d : ℕ} (Y : Set (RVec d)) (M : ℕ) :
    {p : PostCutConfig Y // postCutCount p = M + 1} ≃
      CutFreeMid Y × {p' : PostCutConfig Y // postCutCount p' = M} where
  toFun := fun ⟨p, hcnt⟩ =>
    letI := Classical.decPred (fun c => 1 ≤ c ∧ c < p.I.length ∧ isCutInList p.I c)
    have hex : ∃ c, 1 ≤ c ∧ c < p.I.length ∧ isCutInList p.I c := by
      classical
      have hne : ((Finset.Ico 1 p.I.length).filter (fun c => isCutInList p.I c)).Nonempty :=
        Finset.card_pos.mp (by unfold postCutCount at hcnt; omega)
      rcases hne with ⟨c, hc⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_ico, hcut⟩
      rcases Finset.mem_Ico.mp hc_ico with ⟨hc1, hc_lt⟩
      exact ⟨c, hc1, hc_lt, hcut⟩
    let c₁ := Nat.find hex
    have hc₁_spec := Nat.find_spec hex
    have hc₁_le_L : c₁ ≤ p.L.length := by have := p.len_eq; omega
    have hI_split : p.I = p.I.take c₁ ++ p.I.drop c₁ := (List.take_append_drop c₁ p.I).symm
    have hdrop_len : (p.I.drop c₁).length = (p.L.drop c₁).length + 1 := by
      rw [List.length_drop, List.length_drop, p.len_eq]; omega
    have hdrop_bound : ∀ s : ℕ, (hs : s < (p.I.drop c₁).length) → (p.I.drop c₁)[s]'hs ≤ s := by
      intro s hs
      have hs_tot : c₁ + s < p.I.length := by
        rw [List.length_drop] at hs; omega
      have hget : (p.I.drop c₁)[s]'hs = p.I[c₁ + s]'hs_tot := by simp
      rw [hget]
      have h1 := hc₁_spec.2.2.2 (c₁ + s) hs_tot (Nat.le_add_right c₁ s)
      dsimp [c₁] at h1 ⊢
      omega
    have htake_L_pos : 1 ≤ (p.L.take c₁).length := by
      rw [List.length_take_of_le hc₁_le_L]; exact hc₁_spec.1
    have htake_len : (p.I.take c₁).length = (p.L.take c₁).length := by
      rw [List.length_take_of_le hc₁_spec.2.1.le, List.length_take_of_le hc₁_le_L]
    have htake_bound : ∀ k : ℕ, (hk : k < (p.I.take c₁).length) → (p.I.take c₁)[k]'hk ≤ k := by
      intro k hk
      have hk_tot : k < p.I.length := by
        rw [List.length_take] at hk; omega
      have hget : (p.I.take c₁)[k]'hk = p.I[k]'hk_tot := by simp
      rw [hget]
      exact p.bound k hk_tot
    have htake_nocut : ∀ c, 1 ≤ c → c < (p.I.take c₁).length → ¬ isCutInList (p.I.take c₁) c := by
      intro c hc1 hc_lt hcut_take
      have hc_lt_c1 : c < c₁ := by
        rwa [List.length_take_of_le hc₁_spec.2.1.le] at hc_lt
      have hcut_full : isCutInList p.I c := by
        rw [hI_split]
        have hlen1 : (p.I.take c₁).length = c₁ := List.length_take_of_le hc₁_spec.2.1.le
        exact (isCutInList_append_iff_before (by omega) hdrop_bound
          (by rw [hlen1]; exact hc_lt_c1.le)).mpr (Or.inr hcut_take)
      exact Nat.find_min hex hc_lt_c1 ⟨hc1, lt_trans hc_lt_c1 hc₁_spec.2.1, hcut_full⟩
    let blkM : CutFreeMid Y :=
      ⟨p.L.take c₁, p.I.take c₁, htake_L_pos, htake_len, htake_bound, htake_nocut⟩
    let p' : PostCutConfig Y :=
      ⟨p.L.drop c₁, p.bR, p.I.drop c₁, hdrop_len, hdrop_bound⟩
    have hlen_app : (blkM.I ++ p'.I).length = (blkM.L ++ p'.L).length + 1 := by
      dsimp [blkM, p']; rw [List.take_append_drop, List.take_append_drop]; exact p.len_eq
    have hbound_app : ∀ k : ℕ, (hk : k < (blkM.I ++ p'.I).length) → (blkM.I ++ p'.I)[k]'hk ≤ k := by
      intro k hk
      have hk' : k < p.I.length := by
        dsimp [blkM, p'] at hk; rwa [List.take_append_drop] at hk
      have hget : (blkM.I ++ p'.I)[k]'hk = p.I[k]'hk' := by
        congr 1; exact List.take_append_drop c₁ p.I
      rw [hget]
      exact p.bound k hk'
    have hp_eq : p = ⟨blkM.L ++ p'.L, p'.bR, blkM.I ++ p'.I, hlen_app, hbound_app⟩ :=
      postCutConfig_ext (List.take_append_drop _ _).symm rfl (List.take_append_drop _ _).symm
    have hcnt' : postCutCount p' = M := by
      have h1 := postCutCount_append_mid blkM p' hlen_app hbound_app
      rw [← hp_eq, hcnt] at h1
      omega
    (blkM, ⟨p', hcnt'⟩)
  invFun := fun ⟨blkM, ⟨p', hcnt'⟩⟩ =>
    have hlen : (blkM.I ++ p'.I).length = (blkM.L ++ p'.L).length + 1 := by
      rw [List.length_append, List.length_append, blkM.len_eq, p'.len_eq, add_assoc]
    have hbound : ∀ k : ℕ, (hk : k < (blkM.I ++ p'.I).length) → (blkM.I ++ p'.I)[k]'hk ≤ k := by
      intro k hk
      by_cases hlt : k < blkM.I.length
      · rw [List.getElem_append_left hlt]; exact blkM.bound k hlt
      · have hge : blkM.I.length ≤ k := not_lt.mp hlt
        have hsub : k - blkM.I.length < p'.I.length := by
          rw [List.length_append] at hk; omega
        rw [List.getElem_append_right hge]
        have := p'.bound (k - blkM.I.length) hsub
        omega
    ⟨⟨blkM.L ++ p'.L, p'.bR, blkM.I ++ p'.I, hlen, hbound⟩,
      by rw [postCutCount_append_mid blkM p' hlen hbound, hcnt']⟩
  left_inv := by
    rintro ⟨p, _⟩
    apply Subtype.ext
    dsimp only
    exact postCutConfig_ext (List.take_append_drop _ _) rfl (List.take_append_drop _ _)
  right_inv := by
    rintro ⟨blkM, ⟨p', _⟩⟩
    dsimp only
    have hp'_pos : 1 ≤ p'.I.length := by have := p'.len_eq; omega
    have hc₁_ge1 : 1 ≤ blkM.I.length := by rw [blkM.len_eq]; exact blkM.L_pos
    have hcut_at : isCutInList (blkM.I ++ p'.I) blkM.I.length :=
      (isCutInList_append_iff_before hp'_pos p'.bound le_rfl).mpr (Or.inl rfl)
    have hfind_eq : ∀ (inst : DecidablePred (fun c => 1 ≤ c ∧ c < (blkM.I ++ p'.I).length ∧ isCutInList (blkM.I ++ p'.I) c))
        (hex : ∃ c, 1 ≤ c ∧ c < (blkM.I ++ p'.I).length ∧ isCutInList (blkM.I ++ p'.I) c),
        @Nat.find _ inst hex = blkM.I.length := by
      intro inst hex
      apply le_antisymm (@Nat.find_min' _ inst hex _ ⟨hc₁_ge1, hcut_at.1, hcut_at⟩)
      by_contra hlt
      push Not at hlt
      rcases @Nat.find_spec _ inst hex with ⟨h1, _, hspec⟩
      rcases (isCutInList_append_iff_before hp'_pos p'.bound hlt.le).mp hspec with heq | hcutM
      · omega
      · exact blkM.no_cut _ h1 hlt hcutM
    apply Prod.ext
    · refine cutFreeMid_ext ?_ ?_
      · dsimp only; rw [hfind_eq, blkM.len_eq]; exact List.take_left
      · dsimp only; rw [hfind_eq]; exact List.take_left
    · apply Subtype.ext
      refine postCutConfig_ext ?_ rfl ?_
      · dsimp only; rw [hfind_eq, blkM.len_eq]; exact List.drop_left
      · dsimp only; rw [hfind_eq]; exact List.drop_left

private noncomputable def postCutTupleEquiv {d : ℕ} (Y : Set (RVec d)) :
    ∀ (M : ℕ), {p : PostCutConfig Y // postCutCount p = M} ≃
      (Fin M → CutFreeMid Y) × CutFreeRight Y
  | 0 =>
    (postCutZeroEquiv Y).trans
      { toFun := fun r => (Fin.elim0, r)
        invFun := fun q => q.2
        left_inv := fun _ => rfl
        right_inv := fun ⟨f, _⟩ => Prod.ext (funext fun i => Fin.elim0 i) rfl }
  | M + 1 =>
    (postCutStepEquiv Y M).trans
      ((Equiv.prodCongr (Equiv.refl (CutFreeMid Y)) (postCutTupleEquiv Y M)).trans
        (consTupleEquiv (CutFreeMid Y) (CutFreeRight Y) M).symm)

private noncomputable def fullCutDecompEquiv {d : ℕ} (Y : Set (RVec d)) :
    {cfg : ValidFullConfig Y // ∃ c < cfg.I.length, isCutInList cfg.I c} ≃
      Σ M : ℕ, (CutFreeLeft Y × CutFreeRight Y) × (Fin M → CutFreeMid Y) :=
  (firstCutSplitEquiv Y).trans
    ((Equiv.prodCongr (Equiv.refl (CutFreeLeft Y))
      ((Equiv.sigmaFiberEquiv (@postCutCount d Y)).symm.trans
        (Equiv.sigmaCongrRight (postCutTupleEquiv Y)))).trans
      { toFun := fun ⟨bL, ⟨M, mids, bR⟩⟩ => ⟨M, (bL, bR), mids⟩
        invFun := fun ⟨M, ⟨bL, bR⟩, mids⟩ => ⟨bL, ⟨M, mids, bR⟩⟩
        left_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl })

/-! ### Block Displacements, Tilted Weights, Multiplicativity, Embeddings, and Renewal Bounds -/

private def dispFull {d : ℕ} {Y : Set (RVec d)} (cfg : ValidFullConfig Y) : ZLat d :=
  cfg.bL.y + sufDisp cfg.L + cfg.bR.y

private def dispLeft {d : ℕ} {Y : Set (RVec d)} (blk : CutFreeLeft Y) : ZLat d :=
  blk.bL.y + sufDisp blk.L

private def dispMid {d : ℕ} {Y : Set (RVec d)} (blk : CutFreeMid Y) : ZLat d :=
  sufDisp blk.L

private def dispRight {d : ℕ} {Y : Set (RVec d)} (blk : CutFreeRight Y) : ZLat d :=
  sufDisp blk.L + blk.bR.y

private def dispPost {d : ℕ} {Y : Set (RVec d)} (p : PostCutConfig Y) : ZLat d :=
  sufDisp p.L + p.bR.y

private noncomputable def weightFull (d : ℕ) (u : ℝ × ℝ) (t : RVec d) {Y : Set (RVec d)}
    (cfg : ValidFullConfig Y) : ℝ :=
  Real.exp (dotR t (zToR (dispFull cfg))) *
    ((a_cluster d u.1 cfg.bL.C cfg.bL.y * phiInit d u cfg.bL) *
      (listMidProdA d u.1 cfg.L * a_cluster d u.1 cfg.bR.C cfg.bR.y) *
      tailDeltaProd d u cfg.bL [] cfg.bR cfg.L cfg.I)

private noncomputable def weightLeft (d : ℕ) (u : ℝ × ℝ) (t : RVec d) {Y : Set (RVec d)}
    (blk : CutFreeLeft Y) : ℝ :=
  Real.exp (dotR t (zToR (dispLeft blk))) *
    ((a_cluster d u.1 blk.bL.C blk.bL.y * phiInit d u blk.bL) *
      listMidProdA d u.1 blk.L *
      midDeltaProd d u blk.bL [] blk.L blk.I)

private noncomputable def weightMid (d : ℕ) (u : ℝ × ℝ) (t : RVec d) {Y : Set (RVec d)}
    (blk : CutFreeMid Y) : ℝ :=
  Real.exp (dotR t (zToR (dispMid blk))) *
    (listMidProdA d u.1 blk.L *
      midDeltaProd d u (emptyBL Y) [] blk.L blk.I)

private noncomputable def weightRight (d : ℕ) (u : ℝ × ℝ) (t : RVec d) {Y : Set (RVec d)}
    (blk : CutFreeRight Y) : ℝ :=
  Real.exp (dotR t (zToR (dispRight blk))) *
    ((listMidProdA d u.1 blk.L * a_cluster d u.1 blk.bR.C blk.bR.y) *
      tailDeltaProd d u (emptyBL Y) [] blk.bR blk.L blk.I)

private noncomputable def weightPost (d : ℕ) (u : ℝ × ℝ) (t : RVec d) {Y : Set (RVec d)}
    (p : PostCutConfig Y) : ℝ :=
  Real.exp (dotR t (zToR (dispPost p))) *
    ((listMidProdA d u.1 p.L * a_cluster d u.1 p.bR.C p.bR.y) *
      tailDeltaProd d u (emptyBL Y) [] p.bR p.L p.I)

private lemma fullCutDecompEquiv_disp_and_weight {d : ℕ} {u : ℝ × ℝ} {t : RVec d}
    {Y : Set (RVec d)}
    (hloc : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL₁ bL₂ : BLIrr Y) (L_pre L_loc : List (AIrr Y)) (m : ℕ),
        m ≤ L_loc.length →
          deltaStep d u S_piece bL₁ (L_pre ++ L_loc) m =
          deltaStep d u S_piece bL₂ L_loc m)
    (q : Σ M : ℕ, (CutFreeLeft Y × CutFreeRight Y) × (Fin M → CutFreeMid Y)) :
    let cfg := ((fullCutDecompEquiv Y).symm q).1
    dispFull cfg =
      (dispLeft q.2.1.1 + dispRight q.2.1.2) + (∑ j : Fin q.1, dispMid (q.2.2 j)) ∧
    weightFull d u t cfg =
      (weightLeft d u t q.2.1.1 * weightRight d u t q.2.1.2) *
        (∏ j : Fin q.1, weightMid d u t (q.2.2 j)) := by
  rcases q with ⟨M, ⟨blkL, blkR⟩, mids⟩
  have hfirst : ∀ (bL₀ : CutFreeLeft Y) (p₀ : PostCutConfig Y),
      let cfg₀ := ((firstCutSplitEquiv Y).symm (bL₀, p₀)).1
      dispFull cfg₀ = dispLeft bL₀ + dispPost p₀ ∧
      weightFull d u t cfg₀ = weightLeft d u t bL₀ * weightPost d u t p₀ := by
    intro bL₀ p₀
    have hdisp : bL₀.bL.y + sufDisp (bL₀.L ++ p₀.L) + p₀.bR.y =
        (bL₀.bL.y + sufDisp bL₀.L) + (sufDisp p₀.L + p₀.bR.y) := by
      rw [sufDisp_append]; abel
    refine ⟨hdisp, ?_⟩
    change Real.exp (dotR t (zToR (bL₀.bL.y + sufDisp (bL₀.L ++ p₀.L) + p₀.bR.y))) *
        ((a_cluster d u.1 bL₀.bL.C bL₀.bL.y * phiInit d u bL₀.bL) *
          (listMidProdA d u.1 (bL₀.L ++ p₀.L) * a_cluster d u.1 p₀.bR.C p₀.bR.y) *
          tailDeltaProd d u bL₀.bL [] p₀.bR (bL₀.L ++ p₀.L) (bL₀.I ++ p₀.I)) = _
    rw [hdisp, zToR_add, dotR_add_right, Real.exp_add, listMidProdA_append,
      tailDeltaProd_append d u bL₀.bL [] bL₀.L p₀.L p₀.bR bL₀.I p₀.I bL₀.len_eq,
      List.nil_append]
    have htail_loc : tailDeltaProd d u bL₀.bL bL₀.L p₀.bR p₀.L p₀.I =
        tailDeltaProd d u (emptyBL Y) [] p₀.bR p₀.L p₀.I := by
      have := (mid_and_tail_suffix_local hloc bL₀.bL (emptyBL Y) bL₀.L p₀.bR).2
        [] p₀.L p₀.I p₀.len_eq (fun k hk => by simpa using p₀.bound k hk)
      simpa using this
    rw [htail_loc]
    unfold weightLeft weightPost dispLeft dispPost
    ring
  have hpost : ∀ (K : ℕ) (midsK : Fin K → CutFreeMid Y),
      let pK := ((postCutTupleEquiv Y K).symm (midsK, blkR)).1
      dispPost pK = (∑ j : Fin K, dispMid (midsK j)) + dispRight blkR ∧
      weightPost d u t pK =
        (∏ j : Fin K, weightMid d u t (midsK j)) * weightRight d u t blkR := by
    intro K
    induction K with
    | zero =>
      intro midsK
      have h0 : ((postCutTupleEquiv Y 0).symm (midsK, blkR)).1 =
          ⟨blkR.L, blkR.bR, blkR.I, blkR.len_eq, blkR.bound⟩ := rfl
      rw [h0]
      simp [dispPost, dispRight, weightPost, weightRight]
    | succ K ih =>
      intro midsK
      let m0 := midsK 0
      let mids' : Fin K → CutFreeMid Y := fun i => midsK i.succ
      let p'_sub := (postCutTupleEquiv Y K).symm (mids', blkR)
      let p' := p'_sub.1
      have hcons : (consTupleEquiv (CutFreeMid Y) (CutFreeRight Y) K) (midsK, blkR) =
          (m0, (mids', blkR)) := rfl
      have hstep_eq : ((postCutTupleEquiv Y (K + 1)).symm (midsK, blkR)).1 =
          ((postCutStepEquiv Y K).symm (m0, p'_sub)).1 := by
        dsimp [postCutTupleEquiv]
        rfl
      rw [hstep_eq]
      rcases ih mids' with ⟨hd', hw'⟩
      have hdisp_step : dispPost ((postCutStepEquiv Y K).symm (m0, p'_sub)).1 =
          dispMid m0 + dispPost p' := by
        change sufDisp (m0.L ++ p'.L) + p'.bR.y = sufDisp m0.L + (sufDisp p'.L + p'.bR.y)
        rw [sufDisp_append]; abel
      have hw_step : weightPost d u t ((postCutStepEquiv Y K).symm (m0, p'_sub)).1 =
          weightMid d u t m0 * weightPost d u t p' := by
        change Real.exp (dotR t (zToR (dispPost ((postCutStepEquiv Y K).symm (m0, p'_sub)).1))) *
            ((listMidProdA d u.1 (m0.L ++ p'.L) * a_cluster d u.1 p'.bR.C p'.bR.y) *
              tailDeltaProd d u (emptyBL Y) [] p'.bR (m0.L ++ p'.L) (m0.I ++ p'.I)) = _
        rw [hdisp_step, zToR_add, dotR_add_right, Real.exp_add, listMidProdA_append,
          tailDeltaProd_append d u (emptyBL Y) [] m0.L p'.L p'.bR m0.I p'.I m0.len_eq,
          List.nil_append]
        have htail_loc : tailDeltaProd d u (emptyBL Y) m0.L p'.bR p'.L p'.I =
            tailDeltaProd d u (emptyBL Y) [] p'.bR p'.L p'.I := by
          have := (mid_and_tail_suffix_local hloc (emptyBL Y) (emptyBL Y) m0.L p'.bR).2
            [] p'.L p'.I p'.len_eq (fun k hk => by simpa using p'.bound k hk)
          simpa using this
        rw [htail_loc]
        unfold weightMid weightPost
        ring
      refine ⟨?_, ?_⟩
      · rw [hdisp_step, hd', Fin.sum_univ_succ]; abel
      · rw [hw_step, hw', Fin.prod_univ_succ, mul_assoc]
  let pM := ((postCutTupleEquiv Y M).symm (mids, blkR)).1
  have hsymm_eq : ((fullCutDecompEquiv Y).symm ⟨M, (blkL, blkR), mids⟩).1 =
      ((firstCutSplitEquiv Y).symm (blkL, pM)).1 := rfl
  dsimp only
  rw [hsymm_eq]
  rcases hfirst blkL pM with ⟨hd1, hw1⟩
  rcases hpost M mids with ⟨hd2, hw2⟩
  refine ⟨?_, ?_⟩
  · rw [hd1, hd2]; abel
  · rw [hw1, hw2]; ring

private def embLeft {d : ℕ} {Y : Set (RVec d)} (blk : CutFreeLeft Y) : ValidFullConfig Y where
  bL := blk.bL
  L := blk.L
  bR := emptyBR Y
  I := blk.I ++ [0]
  len_eq := by rw [List.length_append, List.length_singleton, blk.len_eq]
  bound := fun k hk => by
    by_cases hlt : k < blk.I.length
    · rw [List.getElem_append_left hlt]; exact blk.bound k hlt
    · have hge : blk.I.length ≤ k := not_lt.mp hlt
      have h0 : k - blk.I.length = 0 := by
        rw [List.length_append, List.length_singleton] at hk; omega
      have hget : (blk.I ++ [0])[k]'hk = 0 := by
        rw [List.getElem_append_right hge]; simp [h0]
      rw [hget]; omega

private lemma embLeft_inj {d : ℕ} {Y : Set (RVec d)} :
    Function.Injective (@embLeft d Y) := by
  intro a b h
  have hbL : a.bL = b.bL := congrArg ValidFullConfig.bL h
  have hL : a.L = b.L := congrArg ValidFullConfig.L h
  have hI : a.I = b.I := (list_snoc_inj (congrArg ValidFullConfig.I h)).1
  exact cutFreeLeft_ext hbL hL hI

private def embMid {d : ℕ} {Y : Set (RVec d)} (blk : CutFreeMid Y) : ValidFullConfig Y where
  bL := emptyBL Y
  L := blk.L
  bR := emptyBR Y
  I := blk.I ++ [0]
  len_eq := by rw [List.length_append, List.length_singleton, blk.len_eq]
  bound := fun k hk => by
    by_cases hlt : k < blk.I.length
    · rw [List.getElem_append_left hlt]; have := blk.bound k hlt; omega
    · have hge : blk.I.length ≤ k := not_lt.mp hlt
      have h0 : k - blk.I.length = 0 := by
        rw [List.length_append, List.length_singleton] at hk; omega
      have hget : (blk.I ++ [0])[k]'hk = 0 := by
        rw [List.getElem_append_right hge]; simp [h0]
      rw [hget]; omega

private lemma embMid_inj {d : ℕ} {Y : Set (RVec d)} :
    Function.Injective (@embMid d Y) := by
  intro a b h
  have hL : a.L = b.L := congrArg ValidFullConfig.L h
  have hI : a.I = b.I := (list_snoc_inj (congrArg ValidFullConfig.I h)).1
  exact cutFreeMid_ext hL hI

private def embRight {d : ℕ} {Y : Set (RVec d)} (blk : CutFreeRight Y) : ValidFullConfig Y where
  bL := emptyBL Y
  L := blk.L
  bR := blk.bR
  I := blk.I
  len_eq := blk.len_eq
  bound := fun k hk => by have := blk.bound k hk; omega

private lemma embRight_inj {d : ℕ} {Y : Set (RVec d)} :
    Function.Injective (@embRight d Y) := by
  intro a b h
  exact cutFreeRight_ext (congrArg ValidFullConfig.L h) (congrArg ValidFullConfig.bR h)
    (congrArg ValidFullConfig.I h)

private lemma emb_disp_and_weight {d : ℕ} {u : ℝ × ℝ} (t : RVec d) {Y : Set (RVec d)}
    (_hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S)
    (hemptyBR_delta0 : ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)),
      deltaStep d u (emptyBR Y).C.verts bL L_pref 0 = 1) :
    (∀ blk : CutFreeLeft Y,
      dispFull (embLeft blk) = dispLeft blk ∧
      weightFull d u t (embLeft blk) = weightLeft d u t blk ∧
      ∀ c < blk.L.length, ¬ isCutInList (embLeft blk).I c) ∧
    (∀ blk : CutFreeMid Y,
      dispFull (embMid blk) = dispMid blk ∧
      weightFull d u t (embMid blk) = q_inf d u {(0 : ZLat d)} * weightMid d u t blk ∧
      1 ≤ blk.L.length ∧
      ∀ c, 1 ≤ c → c < blk.L.length → ¬ isCutInList (embMid blk).I c) ∧
    (∀ blk : CutFreeRight Y,
      dispFull (embRight blk) = dispRight blk ∧
      weightFull d u t (embRight blk) = q_inf d u {(0 : ZLat d)} * weightRight d u t blk ∧
      ∀ c, 1 ≤ c → c < blk.L.length + 1 → ¬ isCutInList (embRight blk).I c) := by
  have ha0 : a_cluster d u.1 (singletonOriginCluster d) (0 : ZLat d) = 1 :=
    a_cluster_singletonOrigin u.1
  have hphi0 : phiInit d u (emptyBL Y) = q_inf d u {(0 : ZLat d)} := phiInit_emptyBL d u Y
  refine ⟨?_, ?_, ?_⟩
  · intro blk
    have hd : dispFull (embLeft blk) = dispLeft blk := by
      dsimp [dispFull, dispLeft, embLeft, emptyBR]; simp
    have hw : weightFull d u t (embLeft blk) = weightLeft d u t blk := by
      unfold weightFull weightLeft
      rw [hd]
      dsimp [embLeft]
      have htail := tailDeltaProd_append d u blk.bL [] blk.L [] (emptyBR Y) blk.I [0] blk.len_eq
      rw [List.append_nil, List.nil_append] at htail
      rw [htail]
      dsimp [tailDeltaProd]
      rw [hemptyBR_delta0 blk.bL blk.L]
      have haR : a_cluster d u.1 (emptyBR Y).C (emptyBR Y).y = 1 := ha0
      rw [haR]; ring
    refine ⟨hd, hw, fun c hc hcut => ?_⟩
    have hc' : c < blk.I.length := blk.len_eq.symm ▸ hc
    rcases (isCutInList_snoc_lt hc').mp hcut with ⟨hcut₀, _⟩
    exact blk.no_cut c hc' hcut₀
  · intro blk
    have hd : dispFull (embMid blk) = dispMid blk := by
      dsimp [dispFull, dispMid, embMid, emptyBL, emptyBR]; simp
    have hw : weightFull d u t (embMid blk) = q_inf d u {(0 : ZLat d)} * weightMid d u t blk := by
      unfold weightFull weightMid
      rw [hd]
      dsimp [embMid]
      have htail := tailDeltaProd_append d u (emptyBL Y) [] blk.L [] (emptyBR Y) blk.I [0] blk.len_eq
      rw [List.append_nil, List.nil_append] at htail
      rw [htail]
      dsimp [tailDeltaProd]
      rw [hemptyBR_delta0 (emptyBL Y) blk.L, hphi0]
      have haL : a_cluster d u.1 (emptyBL Y).C (emptyBL Y).y = 1 := ha0
      have haR : a_cluster d u.1 (emptyBR Y).C (emptyBR Y).y = 1 := ha0
      rw [haL, haR]; ring
    refine ⟨hd, hw, blk.L_pos, fun c hc1 hc hcut => ?_⟩
    have hc' : c < blk.I.length := blk.len_eq.symm ▸ hc
    rcases (isCutInList_snoc_lt hc').mp hcut with ⟨hcut₀, _⟩
    exact blk.no_cut c hc1 hc' hcut₀
  · intro blk
    have hd : dispFull (embRight blk) = dispRight blk := by
      dsimp [dispFull, dispRight, embRight, emptyBL]; simp
    have hw : weightFull d u t (embRight blk) = q_inf d u {(0 : ZLat d)} * weightRight d u t blk := by
      unfold weightFull weightRight
      rw [hd]
      dsimp [embRight]
      rw [hphi0]
      have haL : a_cluster d u.1 (emptyBL Y).C (emptyBL Y).y = 1 := ha0
      rw [haL]; ring
    exact ⟨hd, hw, fun c hc1 hc => blk.no_cut c hc1 (blk.len_eq.symm ▸ hc)⟩

private def validFullEquivSigmaLWord {d : ℕ} (Y : Set (RVec d)) :
    ValidFullConfig Y ≃ Σ lw : LWord Y, {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)} where
  toFun cfg := ⟨(cfg.bL, cfg.L, cfg.bR), ⟨cfg.I, (mem_memConfigs_iff _ _).mpr ⟨cfg.len_eq, cfg.bound⟩⟩⟩
  invFun := fun ⟨⟨bL, L, bR⟩, ⟨I, hI⟩⟩ =>
    let h := (mem_memConfigs_iff _ _).mp hI
    ⟨bL, L, bR, I, h.1, h.2⟩
  left_inv _cfg := validFullConfig_ext rfl rfl rfl rfl
  right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl

/-! ### Step 3 (Part 3): Fiberwise Cluster Correspondence, Master No-Cut Tail Bound,
    and Convolution Character Helpers -/

private lemma tsum_finset_sum {α β : Type*} (s : Finset α) (f : α → β → ℝ)
    (hf : ∀ a ∈ s, Summable (f a)) :
    (∑' b : β, ∑ a ∈ s, f a b) = ∑ a ∈ s, ∑' b : β, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a₀ s ha₀ ih =>
    have h1 : Summable (f a₀) := hf a₀ (Finset.mem_insert_self a₀ s)
    have hs_sum : ∀ a ∈ s, Summable (f a) := fun a ha => hf a (Finset.mem_insert_of_mem ha)
    have h2 : Summable (fun b : β => ∑ a ∈ s, f a b) :=
      summable_sum fun a ha => hs_sum a ha
    have hcongr : (fun b : β => ∑ a ∈ insert a₀ s, f a b) =
        fun b : β => f a₀ b + ∑ a ∈ s, f a b := by
      funext b; exact Finset.sum_insert ha₀
    rw [hcongr, Summable.tsum_add h1 h2, ih hs_sum, Finset.sum_insert ha₀]

private lemma summable_and_tsum_le_of_injective {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (ι : α → β) (hι : Function.Injective ι)
    (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ b, 0 ≤ g b)
    (hle : ∀ a, f a ≤ g (ι a)) (hg : Summable g) :
    Summable f ∧ (∑' a : α, f a) ≤ ∑' b : β, g b := by
  classical
  have hfin : ∀ s : Finset α, ∑ a ∈ s, f a ≤ ∑' b : β, g b := by
    intro s
    calc ∑ a ∈ s, f a
        ≤ ∑ a ∈ s, g (ι a) := Finset.sum_le_sum fun a _ => hle a
      _ = ∑ b ∈ s.image ι, g b :=
          (Finset.sum_image (fun x _ y _ h => hι h)).symm
      _ ≤ ∑' b : β, g b := hg.sum_le_tsum (s.image ι) (fun b _ => hg_nn b)
  exact ⟨summable_of_sum_le hf_nn hfin, Real.tsum_le_of_sum_le hf_nn hfin⟩

private lemma summable_and_tsum_eq_of_injective {α β : Type*} {g : β → ℝ}
    (ι : α → β) (hι : Function.Injective ι)
    (hg_nn : ∀ b, 0 ≤ g b) (hg : Summable g)
    (hsupp : ∀ b : β, (¬ ∃ a : α, ι a = b) → g b = 0) :
    Summable (fun a : α => g (ι a)) ∧ (∑' a : α, g (ι a)) = ∑' b : β, g b := by
  classical
  rcases summable_and_tsum_le_of_injective ι hι (fun a => hg_nn (ι a)) hg_nn
      (fun _ => le_rfl) hg with ⟨hf_sum, hle⟩
  refine ⟨hf_sum, le_antisymm hle ?_⟩
  refine Real.tsum_le_of_sum_le hg_nn fun t => ?_
  let t' : Finset β := t.filter (fun b => ∃ a : α, ι a = b)
  have hsum_eq : ∑ b ∈ t, g b = ∑ b ∈ t', g b := by
    rw [← Finset.sum_filter_add_sum_filter_not t (fun b => ∃ a : α, ι a = b)]
    have hzero : ∑ b ∈ t.filter (fun b => ¬ ∃ a : α, ι a = b), g b = 0 :=
      Finset.sum_eq_zero fun b hb => hsupp b (Finset.mem_filter.mp hb).2
    dsimp [t']
    rw [hzero, add_zero]
  rw [hsum_eq]
  let φ : {b : β // b ∈ t'} → α := fun b => ((Finset.mem_filter.mp b.2).2).choose
  have hφ_spec : ∀ b : {b : β // b ∈ t'}, ι (φ b) = b.1 :=
    fun b => ((Finset.mem_filter.mp b.2).2).choose_spec
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ h
    apply Subtype.ext
    rw [← hφ_spec b₁, ← hφ_spec b₂, h]
  calc ∑ b ∈ t', g b
      = ∑ b ∈ t'.attach, g b.1 := (Finset.sum_attach t' g).symm
    _ = ∑ b ∈ t'.attach, g (ι (φ b)) :=
        Finset.sum_congr rfl fun b _ => by rw [hφ_spec b]
    _ = ∑ a ∈ t'.attach.image φ, g (ι a) :=
        (Finset.sum_image (f := fun a => g (ι a)) (fun x _ y _ h => hφ_inj h)).symm
    _ ≤ ∑' a : α, g (ι a) :=
        hf_sum.sum_le_tsum _ (fun a _ => hg_nn (ι a))

private lemma summable_of_pushZ_summable {d : ℕ} {α : Type} {w : α → ℝ}
    (hw_nn : ∀ a, 0 ≤ w a) (D : α → ZLat d)
    (hrow : ∀ y : ZLat d, Summable (fun a : α => if D a = y then w a else 0))
    (hpush : Summable (pushZ w D)) :
    Summable w := by
  let f : ZLat d × α → ℝ := fun p => if D p.2 = p.1 then w p.2 else 0
  let f' : α × ZLat d → ℝ := fun q => f (q.2, q.1)
  have hf_nn : 0 ≤ f := fun _ => by dsimp [f]; split_ifs <;> [exact hw_nn _; exact le_rfl]
  have hf'_nn : 0 ≤ f' := fun q => hf_nn (q.2, q.1)
  have hf_sum : Summable f := (summable_prod_of_nonneg hf_nn).mpr ⟨hrow, hpush⟩
  have hf'_sum : Summable f' := (Equiv.prodComm α (ZLat d)).summable_iff.mpr hf_sum
  rcases (summable_prod_of_nonneg hf'_nn).mp hf'_sum with ⟨_, hsum_a⟩
  have hrow_a : ∀ a : α, HasSum (fun y : ZLat d => f' (a, y)) (w a) := by
    intro a
    have h0 : f' (a, D a) = w a := by simp [f', f]
    rw [← h0]
    exact hasSum_single (D a) fun y hy => by dsimp [f', f]; rw [ite_false (Ne.symm hy)]
  exact hsum_a.congr fun a => (hrow_a a).tsum_eq

private lemma tsum_convZ_eq {d : ℕ} {f g : ZLat d → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hg_nn : ∀ y, 0 ≤ g y)
    (hf : Summable f) (hg : Summable g) :
    (∀ x, 0 ≤ convZ f g x) ∧
    Summable (convZ f g) ∧
    (∑' x : ZLat d, convZ f g x) = (∑' y : ZLat d, f y) * (∑' z : ZLat d, g z) := by
  have hprod : Summable (fun q : ZLat d × ZLat d => f q.1 * g q.2) :=
    Summable.mul_of_nonneg hf hg hf_nn hg_nn
  have hshear : Summable (fun p : ZLat d × ZLat d => f p.2 * g (p.1 - p.2)) :=
    (zLatShearEquiv d).summable_iff.mpr hprod
  have hsh_nn : 0 ≤ (fun p : ZLat d × ZLat d => f p.2 * g (p.1 - p.2)) :=
    fun p => mul_nonneg (hf_nn p.2) (hg_nn (p.1 - p.2))
  rcases (summable_prod_of_nonneg hsh_nn).mp hshear with ⟨hrow, hsum_conv⟩
  refine ⟨fun x => tsum_nonneg fun y => mul_nonneg (hf_nn y) (hg_nn (x - y)), hsum_conv, ?_⟩
  unfold convZ
  calc (∑' x : ZLat d, ∑' y : ZLat d, f y * g (x - y))
      = ∑' p : ZLat d × ZLat d, f p.2 * g (p.1 - p.2) := (hshear.tsum_prod' hrow).symm
    _ = ∑' q : ZLat d × ZLat d, f q.1 * g q.2 :=
        (zLatShearEquiv d).tsum_eq (fun q : ZLat d × ZLat d => f q.1 * g q.2)
    _ = (∑' y : ZLat d, f y) * (∑' z : ZLat d, g z) :=
        (tsum_mul_tsum_of_summable_norm
          (hf.congr fun y => (Real.norm_of_nonneg (hf_nn y)).symm)
          (hg.congr fun z => (Real.norm_of_nonneg (hg_nn z)).symm)).symm

private lemma tsum_iterConvZ_eq {d : ℕ} {f : ZLat d → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf : Summable f) :
    ∀ M : ℕ,
      (∀ x, 0 ≤ iterConvZ f M x) ∧
      Summable (iterConvZ f M) ∧
      (∑' x : ZLat d, iterConvZ f M x) = (∑' y : ZLat d, f y) ^ M
  | 0 => by
    have hs : HasSum (iterConvZ f 0) 1 := by
      have h0 : iterConvZ f 0 (0 : ZLat d) = 1 := by simp [iterConvZ]
      rw [← h0]
      exact hasSum_single (0 : ZLat d) fun x hx => by simp [iterConvZ, hx]
    exact ⟨fun x => by unfold iterConvZ; split_ifs <;> norm_num, hs.summable,
      by rw [hs.tsum_eq, pow_zero]⟩
  | M + 1 => by
    rcases tsum_iterConvZ_eq hf_nn hf M with ⟨hnnM, hsumM, heqM⟩
    rcases tsum_convZ_eq hnnM hf_nn hsumM hf with ⟨hnn1, hsum1, heq1⟩
    refine ⟨hnn1, hsum1, ?_⟩
    change (∑' x : ZLat d, convZ (iterConvZ f M) f x) = _
    rw [heq1, heqM, pow_succ]

private lemma convZ_mul_char {d : ℕ} {χ : ZLat d → ℝ}
    (hχ_add : ∀ x y : ZLat d, χ (x + y) = χ x * χ y)
    (f g : ZLat d → ℝ) (x : ZLat d) :
    convZ (fun y => χ y * f y) (fun y => χ y * g y) x = χ x * convZ f g x := by
  unfold convZ
  rw [← tsum_mul_left]
  refine tsum_congr fun y => ?_
  have hx : χ x = χ y * χ (x - y) := by
    conv_lhs => rw [← add_sub_cancel y x]
    rw [hχ_add]
  rw [hx]; ring

private lemma iterConvZ_mul_char {d : ℕ} {χ : ZLat d → ℝ}
    (hχ_zero : χ 0 = 1) (hχ_add : ∀ x y : ZLat d, χ (x + y) = χ x * χ y)
    (f : ZLat d → ℝ) :
    ∀ (M : ℕ) (x : ZLat d),
      iterConvZ (fun y => χ y * f y) M x = χ x * iterConvZ f M x
  | 0, x => by
    unfold iterConvZ
    by_cases hx : x = 0
    · subst hx; simp [hχ_zero]
    · simp [hx]
  | M + 1, x => by
    change convZ (iterConvZ (fun y => χ y * f y) M) (fun y => χ y * f y) x =
      χ x * convZ (iterConvZ f M) f x
    have hcongr : iterConvZ (fun y => χ y * f y) M = fun y => χ y * iterConvZ f M y :=
      funext (iterConvZ_mul_char hχ_zero hχ_add f M)
    rw [hcongr, convZ_mul_char hχ_add]

private lemma midDeltaProd_nonneg {d : ℕ} {u : ℝ × ℝ} {Y : Set (RVec d)}
    (hdelta_nn : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)) (m : ℕ),
        0 ≤ deltaStep d u S_piece bL L_pref m)
    (bL : BLIrr Y) :
    ∀ (L_pref L_rem : List (AIrr Y)) (I_rem : List ℕ),
      0 ≤ midDeltaProd d u bL L_pref L_rem I_rem := by
  intro L_pref L_rem
  induction L_rem generalizing L_pref with
  | nil =>
    intro I_rem
    cases I_rem <;> simp [midDeltaProd]
  | cons γ rest ih =>
    intro I_rem
    cases I_rem with
    | nil => simp [midDeltaProd]
    | cons m I_rest =>
      dsimp [midDeltaProd]
      exact mul_nonneg
        (hdelta_nn γ.C.verts γ.zero_mem (fun y hy => (γ.verts_mid y hy).1) bL L_pref m)
        (ih (L_pref ++ [γ]) I_rest)

private lemma tailDeltaProd_nonneg {d : ℕ} {u : ℝ × ℝ} {Y : Set (RVec d)}
    (hdelta_nn : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)) (m : ℕ),
        0 ≤ deltaStep d u S_piece bL L_pref m)
    (bL : BLIrr Y) (bR : BRIrr Y) :
    ∀ (L_pref L_rem : List (AIrr Y)) (I_rem : List ℕ),
      0 ≤ tailDeltaProd d u bL L_pref bR L_rem I_rem := by
  intro L_pref L_rem
  induction L_rem generalizing L_pref with
  | nil =>
    intro I_rem
    cases I_rem with
    | nil => simp [tailDeltaProd]
    | cons m rest =>
      cases rest with
      | nil =>
        dsimp [tailDeltaProd]
        exact hdelta_nn bR.C.verts bR.zero_mem bR.verts_right bL L_pref m
      | cons _ _ => simp [tailDeltaProd]
  | cons γ rest ih =>
    intro I_rem
    cases I_rem with
    | nil => simp [tailDeltaProd]
    | cons m I_rest =>
      dsimp [tailDeltaProd]
      exact mul_nonneg
        (hdelta_nn γ.C.verts γ.zero_mem (fun y hy => (γ.verts_mid y hy).1) bL L_pref m)
        (ih (L_pref ++ [γ]) I_rest)

private lemma weights_nonneg {d : ℕ} {u : ℝ × ℝ} (huβ : 0 ≤ u.1) (t : RVec d)
    {Y : Set (RVec d)} (hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S)
    (hdelta_nn : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)) (m : ℕ),
        0 ≤ deltaStep d u S_piece bL L_pref m) :
    (∀ cfg : ValidFullConfig Y, 0 ≤ weightFull d u t cfg) ∧
    (∀ blk : CutFreeLeft Y, 0 ≤ weightLeft d u t blk) ∧
    (∀ blk : CutFreeMid Y, 0 ≤ weightMid d u t blk) ∧
    (∀ blk : CutFreeRight Y, 0 ≤ weightRight d u t blk) := by
  refine ⟨fun cfg => ?_, fun blk => ?_, fun blk => ?_, fun blk => ?_⟩
  · unfold weightFull phiInit
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (mul_nonneg (mul_nonneg (a_cluster_nonneg huβ _ _) (hq_pos _).le)
        (mul_nonneg (listMidProdA_nonneg huβ _) (a_cluster_nonneg huβ _ _)))
      (tailDeltaProd_nonneg hdelta_nn _ _ _ _ _))
  · unfold weightLeft phiInit
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (mul_nonneg (mul_nonneg (a_cluster_nonneg huβ _ _) (hq_pos _).le)
        (listMidProdA_nonneg huβ _))
      (midDeltaProd_nonneg hdelta_nn _ _ _ _))
  · unfold weightMid
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (listMidProdA_nonneg huβ _)
      (midDeltaProd_nonneg hdelta_nn _ _ _ _))
  · unfold weightRight
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (mul_nonneg (listMidProdA_nonneg huβ _) (a_cluster_nonneg huβ _ _))
      (tailDeltaProd_nonneg hdelta_nn _ _ _ _ _))

private noncomputable def lwordCluster {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (lw : LWord Y) : SpatialCluster d :=
  let p := (sigmaWordEquivLWord Y).symm lw
  ((wordClusterEquiv hY p.1 p.2).1).1

private lemma lwordCluster_props {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) {u : ℝ × ℝ} (t : RVec d)
    (hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S)
    (hq_trans : ∀ (S : Finset (ZLat d)) (x : ZLat d), q_inf d u (S.image (· + x)) = q_inf d u S)
    (htele_step : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)),
        (∑ m ∈ Finset.range (L_pref.length + 2), deltaStep d u S_piece bL L_pref m) =
          phiTrans d u S_piece ((Hist.base bL).appendList L_pref))
    (lw : LWord Y) :
    let C := lwordCluster hY lw
    (0 : ZLat d) ∈ C.verts ∧
    lwordDisp lw ∈ C.verts ∧
    decompCount Y C (lwordDisp lw) = lw.2.1.length + 1 ∧
    w_cluster d u C (lwordDisp lw) =
      ((a_cluster d u.1 lw.1.C lw.1.y * phiInit d u lw.1) *
        (listMidProdA d u.1 lw.2.1 * a_cluster d u.1 lw.2.2.C lw.2.2.y)) *
      (listMidProdPhi d u (Hist.base lw.1) lw.2.1 *
        phiTrans d u lw.2.2.C.verts ((Hist.base lw.1).appendList lw.2.1)) ∧
    Real.exp (dotR t (zToR (lwordDisp lw))) * w_cluster d u C (lwordDisp lw) =
      ∑ I_sub : {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)},
        weightFull d u t ((validFullEquivSigmaLWord Y).symm ⟨lw, I_sub⟩) := by
  rcases lw with ⟨bL, L, bR⟩
  have hrt : tupleToList (listToTuple L) = L := (sigmaTupleEquivList (AIrr Y)).right_inv L
  let w : Word Y L.length := (bL, listToTuple L, bR)
  have hsymm : (sigmaWordEquivLWord Y).symm (bL, L, bR) = ⟨L.length, w⟩ := rfl
  let out := wordClusterEquiv hY L.length w
  have hC_eq : lwordCluster hY (bL, L, bR) = out.1.1 := rfl
  rcases word_w_cluster_factorization hY hq_pos hq_trans L.length w with ⟨hout_disp, hout_w⟩
  have hdisp_eq : out.1.2 = lwordDisp (bL, L, bR) := by
    rw [hout_disp]
    unfold wordDisp lwordDisp
    dsimp [w]
    rw [tupleToList_disp, hrt]
  rcases out.2 with ⟨h0_mem, hy_mem, hcount⟩
  rw [hdisp_eq] at hy_mem hcount hout_w
  rcases tupleToList_prodA_and_phi u (Hist.base bL) (listToTuple L) with ⟨hA, hPhi, hlast⟩
  rw [hrt] at hA hPhi hlast
  have hw_eq : w_cluster d u out.1.1 (lwordDisp (bL, L, bR)) =
      ((a_cluster d u.1 bL.C bL.y * phiInit d u bL) *
        (listMidProdA d u.1 L * a_cluster d u.1 bR.C bR.y)) *
      (listMidProdPhi d u (Hist.base bL) L *
        phiTrans d u bR.C.verts ((Hist.base bL).appendList L)) := by
    rw [hout_w]
    dsimp [w]
    rw [Finset.prod_mul_distrib, hA, hPhi, hlast]
    ring
  refine ⟨h0_mem, hy_mem, hcount, hw_eq, ?_⟩
  rw [hC_eq, hw_eq, ← sum_memConfigs_tailDeltaProd htele_step bL L bR, ← mul_assoc, Finset.mul_sum]
  rw [Finset.univ_eq_attach, ← Finset.sum_attach (memConfigs (L.length + 1))]
  refine Finset.sum_congr rfl fun I_sub _ => ?_
  unfold weightFull
  dsimp [validFullEquivSigmaLWord, dispFull, lwordDisp]
  ring

private lemma lwordFiberMap_inj {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (x : ZLat d) :
    Function.Injective (fun sub : {lw : LWord Y // lwordDisp lw = x} => lwordCluster hY sub.1) := by
  intro sub₁ sub₂ hC
  apply Subtype.ext
  have hdisp_w : ∀ {n : ℕ} (w : Word Y n),
      ((wordClusterEquiv hY n w).1).2 = lwordDisp (sigmaWordEquivLWord Y ⟨n, w⟩) := by
    rintro n ⟨bL, γ, bR⟩
    let R := rightWordEquiv hY n (γ, bR)
    have h1 : ((wordClusterEquiv hY n (bL, γ, bR)).1).2 = R.y + bL.y := by
      simp [wordClusterEquiv, topClusterEquiv_val, R]
    rw [h1, (rightWordEquiv_disp_and_a hY 0 n γ bR).1]
    dsimp [lwordDisp, sigmaWordEquivLWord]
    rw [tupleToList_disp]
    abel
  let p₁ := (sigmaWordEquivLWord Y).symm sub₁.1
  let p₂ := (sigmaWordEquivLWord Y).symm sub₂.1
  have hp₁ : sigmaWordEquivLWord Y p₁ = sub₁.1 := (sigmaWordEquivLWord Y).apply_symm_apply _
  have hp₂ : sigmaWordEquivLWord Y p₂ = sub₂.1 := (sigmaWordEquivLWord Y).apply_symm_apply _
  rcases h1_eq : p₁ with ⟨n₁, w₁⟩
  rcases h2_eq : p₂ with ⟨n₂, w₂⟩
  rw [h1_eq] at hp₁; rw [h2_eq] at hp₂
  have hC₁ : ((wordClusterEquiv hY n₁ w₁).1).1 = lwordCluster hY sub₁.1 := by
    unfold lwordCluster; dsimp only; rw [show (sigmaWordEquivLWord Y).symm sub₁.1 = ⟨n₁, w₁⟩ from h1_eq]
  have hC₂ : ((wordClusterEquiv hY n₂ w₂).1).1 = lwordCluster hY sub₂.1 := by
    unfold lwordCluster; dsimp only; rw [show (sigmaWordEquivLWord Y).symm sub₂.1 = ⟨n₂, w₂⟩ from h2_eq]
  have hd₁ : ((wordClusterEquiv hY n₁ w₁).1).2 = x := by
    rw [hdisp_w, hp₁, sub₁.2]
  have hd₂ : ((wordClusterEquiv hY n₂ w₂).1).2 = x := by
    rw [hdisp_w, hp₂, sub₂.2]
  have hcnt₁ : decompCount Y (lwordCluster hY sub₁.1) x = n₁ + 1 := by
    have hc := (wordClusterEquiv hY n₁ w₁).2.2.2
    rwa [hC₁, hd₁] at hc
  have hcnt₂ : decompCount Y (lwordCluster hY sub₂.1) x = n₂ + 1 := by
    have hc := (wordClusterEquiv hY n₂ w₂).2.2.2
    rwa [hC₂, hd₂] at hc
  dsimp only at hC
  have hn : n₁ = n₂ := Nat.succ.inj (hcnt₁.symm.trans (hC ▸ hcnt₂))
  subst hn
  have hout_eq : wordClusterEquiv hY n₁ w₁ = wordClusterEquiv hY n₁ w₂ :=
    Subtype.ext (Prod.ext (hC₁.trans (hC.trans hC₂.symm)) (hd₁.trans hd₂.symm))
  have hw_eq : w₁ = w₂ := (wordClusterEquiv hY n₁).injective hout_eq
  rw [← hp₁, ← hp₂, hw_eq]

private lemma lwordFiberMap_surj_on_pos {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) (x : ZLat d) {C : SpatialCluster d}
    (h0 : (0 : ZLat d) ∈ C.verts) (hx : x ∈ C.verts) (h1 : 1 ≤ decompCount Y C x) :
    ∃ sub : {lw : LWord Y // lwordDisp lw = x}, lwordCluster hY sub.1 = C := by
  let n : ℕ := decompCount Y C x - 1
  have hn : decompCount Y C x = n + 1 := by dsimp [n]; omega
  let w : Word Y n := (wordClusterEquiv hY n).symm ⟨(C, x), h0, hx, hn⟩
  have hw_apply : (wordClusterEquiv hY n w).1 = (C, x) := by
    dsimp [w]; rw [(wordClusterEquiv hY n).apply_symm_apply]
  let lw : LWord Y := sigmaWordEquivLWord Y ⟨n, w⟩
  have hsymm : (sigmaWordEquivLWord Y).symm lw = ⟨n, w⟩ :=
    (sigmaWordEquivLWord Y).left_inv ⟨n, w⟩
  have hdisp : lwordDisp lw = x := by
    rcases w with ⟨bL, γ, bR⟩
    let R := rightWordEquiv hY n (γ, bR)
    have h2 : ((wordClusterEquiv hY n (bL, γ, bR)).1).2 = R.y + bL.y := by
      simp [wordClusterEquiv, topClusterEquiv_val, R]
    have hx_eq : R.y + bL.y = x := h2.symm.trans (congrArg Prod.snd hw_apply)
    rw [(rightWordEquiv_disp_and_a hY 0 n γ bR).1] at hx_eq
    dsimp [lw, lwordDisp, sigmaWordEquivLWord]
    rw [← tupleToList_disp]
    abel_nf at hx_eq ⊢
    exact hx_eq
  refine ⟨⟨lw, hdisp⟩, ?_⟩
  unfold lwordCluster
  dsimp only
  rw [hsymm]
  exact congrArg Prod.fst hw_apply

set_option maxHeartbeats 800000 in
private lemma validFull_fiber_summable_and_tsum {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) {u : ℝ × ℝ} (huβ : 0 ≤ u.1) (t : RVec d)
    (hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S)
    (hq_trans : ∀ (S : Finset (ZLat d)) (x : ZLat d), q_inf d u (S.image (· + x)) = q_inf d u S)
    (hdelta_nn : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)) (m : ℕ),
        0 ≤ deltaStep d u S_piece bL L_pref m)
    (htele_step : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)),
        (∑ m ∈ Finset.range (L_pref.length + 2), deltaStep d u S_piece bL L_pref m) =
          phiTrans d u S_piece ((Hist.base bL).appendList L_pref))
    (x : ZLat d)
    (hw_sum : Summable (fun C : SpatialCluster d => w_cluster d u C x)) :
    Summable (fun cfg : ValidFullConfig Y => if dispFull cfg = x then weightFull d u t cfg else 0) ∧
    (∑' cfg : ValidFullConfig Y, if dispFull cfg = x then weightFull d u t cfg else 0) =
      Real.exp (dotR t (zToR x)) *
        ∑' C : SpatialCluster d, if 1 ≤ decompCount Y C x then w_cluster d u C x else 0 := by
  classical
  have hw_nn : ∀ C : SpatialCluster d, 0 ≤ w_cluster d u C x :=
    fun C => w_cluster_nonneg huβ (hq_pos C.verts).le x
  have hwf_nn : ∀ cfg : ValidFullConfig Y, 0 ≤ weightFull d u t cfg :=
    (weights_nonneg huβ t hq_pos hdelta_nn).1
  let gC : SpatialCluster d → ℝ := fun C =>
    if 1 ≤ decompCount Y C x then Real.exp (dotR t (zToR x)) * w_cluster d u C x else 0
  have hgC_nn : ∀ C, 0 ≤ gC C := fun C => by
    dsimp [gC]; split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (hw_nn C); exact le_rfl]
  have hgC_sum : Summable gC := by
    have hs := (summable_ite_of_nonneg hw_nn hw_sum (fun C => 1 ≤ decompCount Y C x)).mul_left
      (Real.exp (dotR t (zToR x)))
    refine hs.congr fun C => ?_
    dsimp [gC]; split_ifs <;> ring
  have hgC_supp : ∀ C : SpatialCluster d,
      (¬ ∃ sub : {lw : LWord Y // lwordDisp lw = x}, lwordCluster hY sub.1 = C) → gC C = 0 := by
    intro C hnot
    dsimp [gC]
    by_cases h1 : 1 ≤ decompCount Y C x
    · rw [ite_true h1]
      by_cases hmem : (0 : ZLat d) ∈ C.verts ∧ x ∈ C.verts
      · exfalso; exact hnot (lwordFiberMap_surj_on_pos hY x hmem.1 hmem.2 h1)
      · simp [w_cluster, a_cluster_eq_zero_of_not_mem _ C x hmem]
    · rw [ite_false h1]
  rcases summable_and_tsum_eq_of_injective
      (fun sub : {lw : LWord Y // lwordDisp lw = x} => lwordCluster hY sub.1)
      (lwordFiberMap_inj hY x) hgC_nn hgC_sum hgC_supp with ⟨hsub_sum, hsub_tsum⟩
  have hsub_val : ∀ sub : {lw : LWord Y // lwordDisp lw = x},
      gC (lwordCluster hY sub.1) =
        Real.exp (dotR t (zToR x)) * w_cluster d u (lwordCluster hY sub.1) x := by
    intro sub
    dsimp [gC]
    have hcnt := (lwordCluster_props hY t hq_pos hq_trans htele_step sub.1).2.2.1
    rw [sub.2] at hcnt
    exact ite_eq_left_iff.mpr fun h => (h (by omega)).elim
  let glw : LWord Y → ℝ := fun lw =>
    if lwordDisp lw = x then
      Real.exp (dotR t (zToR x)) * w_cluster d u (lwordCluster hY lw) x else 0
  have hglw_nn : ∀ lw, 0 ≤ glw lw := fun lw => by
    dsimp [glw]; split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (hw_nn _); exact le_rfl]
  have hglw_sub_eq : (fun sub : {lw : LWord Y // lwordDisp lw = x} => glw sub.1) =
      fun sub => gC (lwordCluster hY sub.1) := by
    funext sub
    rw [hsub_val sub]
    dsimp [glw]
    exact ite_eq_left_iff.mpr fun h => (h sub.2).elim
  -- Push summability from {lw // lwordDisp lw = x} to LWord Y
  have hglw_fin : ∀ s : Finset (LWord Y), ∑ lw ∈ s, glw lw ≤ ∑' C : SpatialCluster d, gC C := by
    intro s
    let s' := s.filter (fun lw => lwordDisp lw = x)
    have hs_eq : ∑ lw ∈ s, glw lw = ∑ lw ∈ s', glw lw := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun lw => lwordDisp lw = x)]
      have hz : ∑ lw ∈ s.filter (fun lw => ¬ lwordDisp lw = x), glw lw = 0 :=
        Finset.sum_eq_zero fun lw hlw => by
          dsimp [glw]; exact ite_eq_right_iff.mpr fun h => ((Finset.mem_filter.mp hlw).2 h).elim
      dsimp [s']; rw [hz, add_zero]
    rw [hs_eq, ← Finset.sum_attach s']
    let emb : {lw // lw ∈ s'} → {lw : LWord Y // lwordDisp lw = x} :=
      fun a => ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
    have hemb_inj : Function.Injective emb := fun a b h =>
      Subtype.ext (congrArg (fun z : {lw : LWord Y // lwordDisp lw = x} => z.1) h)
    calc ∑ a ∈ s'.attach, glw a.1
        = ∑ a ∈ s'.attach, gC (lwordCluster hY (emb a).1) :=
          Finset.sum_congr rfl fun a _ => by
            have := congrFun hglw_sub_eq (emb a); simpa [emb] using this
      _ = ∑ sub ∈ s'.attach.image emb, gC (lwordCluster hY sub.1) := by
          symm
          exact Finset.sum_image (f := fun sub : {lw : LWord Y // lwordDisp lw = x} => gC (lwordCluster hY sub.1))
            (g := emb) (fun a _ b _ h => hemb_inj h)
      _ ≤ ∑' sub : {lw : LWord Y // lwordDisp lw = x}, gC (lwordCluster hY sub.1) :=
          hsub_sum.sum_le_tsum _ (fun sub _ => hgC_nn _)
      _ = ∑' C : SpatialCluster d, gC C := hsub_tsum
  have hglw_sum : Summable glw := summable_of_sum_le hglw_nn hglw_fin
  rcases summable_and_tsum_eq_of_injective
      (Subtype.val : {lw : LWord Y // lwordDisp lw = x} → LWord Y)
      Subtype.val_injective hglw_nn hglw_sum
      (fun lw hnot => by dsimp [glw]; exact ite_eq_right_iff.mpr fun h => (hnot ⟨⟨lw, h⟩, rfl⟩).elim)
    with ⟨_, hglw_tsum_eq⟩
  have hglw_tot : (∑' lw : LWord Y, glw lw) = ∑' C : SpatialCluster d, gC C := by
    rw [← hglw_tsum_eq, hglw_sub_eq, hsub_tsum]
  -- Now lift from LWord Y to Σ lw, {I // I ∈ memConfigs (lw.2.1.length + 1)}
  let f_sig : (Σ lw : LWord Y, {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)}) → ℝ :=
    fun q => if lwordDisp q.1 = x then
      weightFull d u t ((validFullEquivSigmaLWord Y).symm q) else 0
  have hf_sig_nn : ∀ q, 0 ≤ f_sig q := fun q => by
    dsimp [f_sig]; split_ifs <;> [exact hwf_nn _; exact le_rfl]
  have hf_sig_inner : ∀ lw : LWord Y,
      (∑' I_sub : {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)}, f_sig ⟨lw, I_sub⟩) =
        glw lw := by
    intro lw
    rw [tsum_fintype]
    dsimp [f_sig, glw]
    by_cases hd : lwordDisp lw = x
    · rw [ite_eq_left_iff.mpr (fun h => (h hd).elim)]
      have hcongr : ∀ I_sub : {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)},
          (if lwordDisp lw = x then weightFull d u t ((validFullEquivSigmaLWord Y).symm ⟨lw, I_sub⟩)
           else 0) = weightFull d u t ((validFullEquivSigmaLWord Y).symm ⟨lw, I_sub⟩) :=
        fun _ => ite_eq_left_iff.mpr fun h => (h hd).elim
      simp_rw [hcongr]
      have hprop := (lwordCluster_props hY t hq_pos hq_trans htele_step lw).2.2.2.2
      rw [hd] at hprop
      exact hprop.symm
    · rw [ite_eq_right_iff.mpr (fun h => (hd h).elim)]
      refine Finset.sum_eq_zero fun I_sub _ => ?_
      exact ite_eq_right_iff.mpr fun h => (hd h).elim
  have hf_sig_sum : Summable f_sig :=
    (summable_sigma_of_nonneg hf_sig_nn).mpr
      ⟨fun _ => (hasSum_fintype _).summable, hglw_sum.congr fun lw => (hf_sig_inner lw).symm⟩
  have hf_cfg_eq : (fun cfg : ValidFullConfig Y =>
      if dispFull cfg = x then weightFull d u t cfg else 0) =
      fun cfg => f_sig (validFullEquivSigmaLWord Y cfg) := by
    funext cfg
    dsimp [f_sig]
    rw [(validFullEquivSigmaLWord Y).symm_apply_apply cfg]
    rfl
  refine ⟨hf_cfg_eq ▸ (validFullEquivSigmaLWord Y).summable_iff.mpr hf_sig_sum, ?_⟩
  rw [hf_cfg_eq, (validFullEquivSigmaLWord Y).tsum_eq f_sig,
    hf_sig_sum.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  simp_rw [hf_sig_inner]
  rw [hglw_tot]
  dsimp [gC]
  rw [← tsum_mul_left]
  refine tsum_congr fun C => ?_
  split_ifs <;> ring

private lemma validFull_nocut_fiber_bound {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)}
    (hY : IsGoodCone ξ₀ Y) {u : ℝ × ℝ} (huβ : 0 ≤ u.1) (t_u : RVec d)
    (hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S)
    (hq_trans : ∀ (S : Finset (ZLat d)) (x : ZLat d), q_inf d u (S.image (· + x)) = q_inf d u S)
    {L₀ : ℕ} {c_H2 b₀ C₈ c₈ η₀ C₃ c₃ : ℝ}
    (hc₈_pos : 0 < c₈) (hC₈_pos : 0 < C₈) (hη₀_pos : 0 < η₀) (hC₃_pos : 0 < C₃)
    (hH2 : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (p₁ p₂ : Hist Y) (suf : List (AIrr Y)), L₀ ≤ suf.length →
        |1 - phiTrans d u S_piece (p₂.appendList suf) /
             phiTrans d u S_piece (p₁.appendList suf)| ≤
          Real.exp (-c_H2 * (suf.length : ℝ)))
    (hratio : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ h h' : Hist Y, b₀ ^ 2 * phiTrans d u S_piece h ≤ phiTrans d u S_piece h')
    (hexpl : ∀ (N : ℕ) (μ : ℕ → ℕ → ℝ),
      (∀ r, 1 ≤ r → r ≤ N →
        (∀ i, 0 ≤ μ r i) ∧
        (∑ i ∈ Finset.range (r + 1), μ r i) = 1 ∧
        b₀ ^ 2 ≤ μ r 0 ∧
        (∀ l : ℕ, L₀ ≤ l →
          (∑ i ∈ (Finset.range (r + 1)).filter (fun i => l < i), μ r i) ≤
            Real.exp (-c_H2 * (l : ℝ)))) →
      ∀ p : ℕ, p ≤ N →
        survProb μ p (N - p) 0 ≤ C₈ * Real.exp (-c₈ * ((N - p : ℕ) : ℝ)))
    (x : ZLat d)
    (hG_hasSum : HasSum (fun C : SpatialCluster d => w_cluster d u C x) (G_inf d u x))
    (hG_le1 : Real.exp (dotR t_u (zToR x)) * G_inf d u x ≤ 1)
    (hmass_gap : Real.exp (dotR t_u (zToR x)) *
      (∑' C : SpatialCluster d,
        if (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) then w_cluster d u C x else 0) ≤
      C₃ * Real.exp (-c₃ * l2NormR (zToR x)))
    (p_cut r_drop : ℕ) (hp_le1 : p_cut ≤ 1) (hr_cases : r_drop = 0 ∨ r_drop = 1) :
    open Classical in
    let ν_star := min c₃ (c₈ * η₀)
    let pred : ValidFullConfig Y → Prop := fun cfg =>
      dispFull cfg = x ∧
      p_cut ≤ cfg.L.length + 1 - r_drop ∧
      (r_drop = 1 → cfg.bR = emptyBR Y) ∧
      (∀ c, p_cut ≤ c → c < cfg.L.length + 1 - r_drop → ¬ isCutInList cfg.I c)
    Summable (fun cfg : ValidFullConfig Y => if pred cfg then weightFull d u t_u cfg else 0) ∧
    (∑' cfg : ValidFullConfig Y, if pred cfg then weightFull d u t_u cfg else 0) ≤
      (C₃ + C₈ * Real.exp (2 * c₈)) * Real.exp (-ν_star * l2NormR (zToR x)) := by
  classical
  intro ν_star pred
  have hdelta_all := fun S_piece h0S hS_cone =>
    deltaStep_props (Y := Y) hq_pos hH2 hratio S_piece h0S hS_cone
  have hdelta_nn : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)) (m : ℕ),
        0 ≤ deltaStep d u S_piece bL L_pref m :=
    fun S h0 hS bL Lp m => ((hdelta_all S h0 hS).1 bL Lp).1 m
  have htele_step : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)),
        (∑ m ∈ Finset.range (L_pref.length + 2), deltaStep d u S_piece bL L_pref m) =
          phiTrans d u S_piece ((Hist.base bL).appendList L_pref) :=
    fun S h0 hS bL Lp => ((hdelta_all S h0 hS).1 bL Lp).2
  have hemptyBR_deg := (hdelta_all (emptyBR Y).C.verts (emptyBR Y).zero_mem (emptyBR Y).verts_right).2.2.2
  have hwf_nn : ∀ cfg : ValidFullConfig Y, 0 ≤ weightFull d u t_u cfg :=
    (weights_nonneg huβ t_u hq_pos hdelta_nn).1
  rcases validFull_fiber_summable_and_tsum hY huβ t_u hq_pos hq_trans hdelta_nn htele_step
      x hG_hasSum.summable with ⟨hfiber_sum, hfiber_tsum⟩
  have hpred_sum : Summable (fun cfg : ValidFullConfig Y =>
      if pred cfg then weightFull d u t_u cfg else 0) :=
    Summable.of_nonneg_of_le
      (fun cfg => by split_ifs <;> [exact hwf_nn cfg; exact le_rfl])
      (fun cfg => by
        by_cases hp : pred cfg
        · rw [ite_eq_left_iff.mpr (fun h => (h hp).elim),
            ite_eq_left_iff.mpr (fun h => (h hp.1).elim)]
        · rw [ite_eq_right_iff.mpr (fun h => (hp h).elim)]
          split_ifs <;> [exact hwf_nn cfg; exact le_rfl])
      hfiber_sum
  refine ⟨hpred_sum, ?_⟩
  -- Key word-level inner sum bound over I ∈ memConfigs (L.length + 1)
  have hinner_bound : ∀ (lw : LWord Y),
      lwordDisp lw = x →
      p_cut ≤ lw.2.1.length + 1 - r_drop →
      (r_drop = 1 → lw.2.2 = emptyBR Y) →
      (∑ I_sub : {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)},
        if ∀ c, p_cut ≤ c → c < lw.2.1.length + 1 - r_drop → ¬ isCutInList I_sub.1 c then
          weightFull d u t_u ((validFullEquivSigmaLWord Y).symm ⟨lw, I_sub⟩)
        else 0) ≤
      (C₈ * Real.exp (-c₈ * ((lw.2.1.length + 1 - r_drop - p_cut : ℕ) : ℝ))) *
        (Real.exp (dotR t_u (zToR x)) * w_cluster d u (lwordCluster hY lw) x) := by
    rintro ⟨bL, L, bR⟩ hdisp hp_len hbR_emp
    let N' : ℕ := L.length + 1 - r_drop
    have hN'_le : N' ≤ L.length + 1 := Nat.sub_le _ _
    let Φ_step : ℕ → ℝ := fun k =>
      phiTrans d u (pieceVerts L bR k) ((Hist.base bL).appendList (L.take k))
    have hΦ_pos : ∀ k, 0 < Φ_step k := fun k => div_pos (hq_pos _) (hq_pos _)
    let μ : ℕ → ℕ → ℝ := fun r m => rawKernel d u bL L bR r m / Φ_step (r - 1)
    -- Verify probability kernel hypotheses on 1 ≤ r ≤ N'
    have hμ_props : ∀ r, 1 ≤ r → r ≤ N' →
        (∀ i, 0 ≤ μ r i) ∧
        (∑ i ∈ Finset.range (r + 1), μ r i) = 1 ∧
        b₀ ^ 2 ≤ μ r 0 ∧
        (∀ l : ℕ, L₀ ≤ l →
          (∑ i ∈ (Finset.range (r + 1)).filter (fun i => l < i), μ r i) ≤
            Real.exp (-c_H2 * (l : ℝ))) := by
      intro r hr1 hrN
      have hr_sub : r - 1 ≤ L.length := by omega
      have htake_len : (L.take (r - 1)).length = r - 1 := List.length_take_of_le hr_sub
      have hrange_eq : Finset.range ((L.take (r - 1)).length + 2) = Finset.range (r + 1) := by
        rw [htake_len]; congr 1; omega
      rcases pieceVerts_valid L bR (r - 1) with ⟨h0S, hS_cone⟩
      have hd_r := hdelta_all (pieceVerts L bR (r - 1)) h0S hS_cone
      have hpos := hΦ_pos (r - 1)
      refine ⟨fun i => div_nonneg ((hd_r.1 bL (L.take (r - 1))).1 i) hpos.le, ?_, ?_, ?_⟩
      · dsimp [μ, rawKernel, Φ_step]
        rw [← Finset.sum_div, ← hrange_eq, (hd_r.1 bL (L.take (r - 1))).2, div_self hpos.ne']
      · dsimp [μ, rawKernel, Φ_step]
        rw [le_div_iff₀ hpos]
        exact (hd_r.2.2.1 bL (L.take (r - 1))).1
      · intro l hl
        dsimp [μ, rawKernel, Φ_step]
        rw [← Finset.sum_div, div_le_iff₀ hpos, ← hrange_eq]
        exact (hd_r.2.2.1 bL (L.take (r - 1))).2 l hl
    -- Relate prodMem rawKernel to (∏_{k < K} Φ_step k) * prodMem μ
    have hprod_scale : ∀ K ≤ L.length + 1, ∀ I ∈ memConfigs K,
        prodMem (rawKernel d u bL L bR) 1 I =
          (∏ k ∈ Finset.range K, Φ_step k) * prodMem μ 1 I := by
      intro K
      induction K with
      | zero =>
        intro _ I hI
        obtain rfl : I = [] := ((mem_memConfigs_iff 0 I).mp hI).1 |> List.length_eq_zero_iff.mp
        simp [prodMem]
      | succ K ih =>
        intro hK I hI
        rcases (mem_memConfigs_iff (K + 1) I).mp hI with ⟨hlen, hbd⟩
        induction I using List.reverseRecOn with
        | nil => simp at hlen
        | append_singleton I₀ m _ =>
          have hlen₀ : I₀.length = K := by simpa using hlen
          have hI₀_mem : I₀ ∈ memConfigs K :=
            (mem_memConfigs_iff K I₀).mpr ⟨hlen₀, fun k hk => by
              have hk' : k < (I₀ ++ [m]).length := by rw [List.length_append]; omega
              have h1 := hbd k hk'
              rwa [List.getElem_append_left hk] at h1⟩
          rw [prodMem_append, prodMem_append, hlen₀, show 1 + K = K + 1 by omega]
          dsimp [prodMem]
          rw [mul_one, mul_one, ih (by omega) I₀ hI₀_mem, Finset.prod_range_succ]
          have hμ_mul : Φ_step K * μ (K + 1) m = rawKernel d u bL L bR (K + 1) m := by
            dsimp [μ]
            exact mul_div_cancel₀ _ (hΦ_pos K).ne'
          calc ((∏ k ∈ Finset.range K, Φ_step k) * prodMem μ 1 I₀) *
                rawKernel d u bL L bR (K + 1) m
              = ((∏ k ∈ Finset.range K, Φ_step k) * prodMem μ 1 I₀) *
                (Φ_step K * μ (K + 1) m) := by rw [hμ_mul]
            _ = ((∏ k ∈ Finset.range K, Φ_step k) * Φ_step K) *
                (prodMem μ 1 I₀ * μ (K + 1) m) := by ring
    -- Show ∏_{k < N'} Φ_step k = listMidProdPhi * phiTrans bR
    have hΦ_tot_eq : (∏ k ∈ Finset.range (L.length + 1), Φ_step k) =
        listMidProdPhi d u (Hist.base bL) L *
          phiTrans d u bR.C.verts ((Hist.base bL).appendList L) := by
      rw [← sum_memConfigs_tailDeltaProd htele_step bL L bR]
      have h1 : ∀ I ∈ memConfigs (L.length + 1),
          tailDeltaProd d u bL [] bR L I =
            (∏ k ∈ Finset.range (L.length + 1), Φ_step k) * prodMem μ 1 I := by
        intro I hI
        have hlen := ((mem_memConfigs_iff _ I).mp hI).1
        have h2 : tailDeltaProd d u bL [] bR L I = prodMem (rawKernel d u bL L bR) 1 I := by
          simpa using tailDeltaProd_eq_prodMem d u bL [] L bR I hlen
        rw [h2, hprod_scale (L.length + 1) le_rfl I hI]
      have hμ_all : ∀ r, 1 ≤ r → r ≤ L.length + 1 →
          (∑ i ∈ Finset.range (r + 1), μ r i) = 1 := by
        intro r hr1 hrL
        have hr_sub : r - 1 ≤ L.length := by omega
        have htake_len : (L.take (r - 1)).length = r - 1 := List.length_take_of_le hr_sub
        have hrange_eq : Finset.range ((L.take (r - 1)).length + 2) = Finset.range (r + 1) := by
          rw [htake_len]; congr 1; omega
        rcases pieceVerts_valid L bR (r - 1) with ⟨h0S, hS_cone⟩
        dsimp [μ, rawKernel, Φ_step]
        rw [← Finset.sum_div, ← hrange_eq,
          ((hdelta_all _ h0S hS_cone).1 bL (L.take (r - 1))).2,
          div_self (hΦ_pos (r - 1)).ne']
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, sum_memConfigs_prodMem (L.length + 1) hμ_all,
        mul_one]
    have hΦ_N'_eq : (∏ k ∈ Finset.range N', Φ_step k) =
        listMidProdPhi d u (Hist.base bL) L *
          phiTrans d u bR.C.verts ((Hist.base bL).appendList L) := by
      rcases hr_cases with hr0 | hr1
      · have : N' = L.length + 1 := by dsimp [N']; omega
        rw [this, hΦ_tot_eq]
      · have hN'_L : N' = L.length := by dsimp [N']; omega
        have hbR_eq : bR = emptyBR Y := hbR_emp hr1
        rw [ ← hΦ_tot_eq, Finset.prod_range_succ, hN'_L]
        have hlast_one : Φ_step L.length = 1 := by
          dsimp [Φ_step, pieceVerts]
          rw [List.getElem?_eq_none le_rfl, List.take_length, hbR_eq]
          exact phiTrans_emptyBR d u _ (hq_pos _)
        rw [hlast_one, mul_one]
    -- Collapse inner delta sum to memConfigs N'
    have hdelta_sum_eq :
        (∑ I ∈ memConfigs (L.length + 1),
          if ∀ c, p_cut ≤ c → c < N' → ¬ isCutInList I c then
            tailDeltaProd d u bL [] bR L I else 0) =
        (∏ k ∈ Finset.range N', Φ_step k) * survProb μ p_cut (N' - p_cut) 0 := by
      rw [survProb_eq_sum_memConfigs hp_len (fun r hr1 hrp => (hμ_props r hr1 (hrp.trans hp_len)).2.1),
        Finset.mul_sum]
      rcases hr_cases with rfl | rfl
      · dsimp only [N']
        simp only [Nat.sub_zero]
        refine Finset.sum_congr rfl fun I hI => ?_
        have hlen := ((mem_memConfigs_iff _ I).mp hI).1
        have h1 : tailDeltaProd d u bL [] bR L I = prodMem (rawKernel d u bL L bR) 1 I := by
          simpa using tailDeltaProd_eq_prodMem d u bL [] L bR I hlen
        split_ifs
        · rw [h1, hprod_scale (L.length + 1) le_rfl I hI]
        · rw [mul_zero]
      · have hbR_eq : bR = emptyBR Y := hbR_emp rfl
        dsimp only [N']
        simp only [Nat.add_sub_cancel]
        rw [sum_memConfigs_succ L.length]
        refine Finset.sum_congr rfl fun I₀ hI₀ => ?_
        have hlen₀ : I₀.length = L.length := ((mem_memConfigs_iff _ I₀).mp hI₀).1
        -- Only m = 0 contributes when bR = emptyBR Y
        rw [Finset.sum_eq_single 0]
        · have hcut_iff :
              (∀ c, p_cut ≤ c → c < L.length → ¬ isCutInList (I₀ ++ [0]) c) ↔
              (∀ c, p_cut ≤ c → c < L.length → ¬ isCutInList I₀ c) := by
            refine forall_congr' fun c => imp_congr_right fun _ => imp_congr_right fun hc => ?_
            have hc' : c < I₀.length := hlen₀.symm ▸ hc
            rw [isCutInList_snoc_lt hc']
            exact not_congr ⟨fun h => h.1, fun h => ⟨h, Nat.zero_le _⟩⟩
          have htail0 : tailDeltaProd d u bL [] bR L (I₀ ++ [0]) =
              (∏ k ∈ Finset.range L.length, Φ_step k) * prodMem μ 1 I₀ := by
            have happ := tailDeltaProd_append d u bL [] L [] bR I₀ [0] hlen₀
            rw [List.append_nil, List.nil_append] at happ
            rw [happ]
            dsimp [tailDeltaProd]
            rw [hbR_eq, (hemptyBR_deg bL L).1, mul_one]
            have hm_eq : midDeltaProd d u bL [] L I₀ = prodMem (rawKernel d u bL L (emptyBR Y)) 1 I₀ := by
              simpa using midDeltaProd_eq_prodMem d u bL [] L (emptyBR Y) I₀ hlen₀
            rw [← hbR_eq] at hm_eq
            rw [hm_eq, hprod_scale L.length (Nat.le_succ _) I₀ hI₀]
          by_cases hc_ok : ∀ c, p_cut ≤ c → c < L.length → ¬ isCutInList I₀ c
          · rw [ite_eq_left_iff.mpr (fun h => (h (hcut_iff.mpr hc_ok)).elim),
              ite_eq_left_iff.mpr (fun h => (h hc_ok).elim), htail0]
          · rw [ite_eq_right_iff.mpr (fun h => (hc_ok (hcut_iff.mp h)).elim),
              ite_eq_right_iff.mpr (fun h => (hc_ok h).elim), mul_zero]
        · intro m _ hm0
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero hm0
          have happ := tailDeltaProd_append d u bL [] L [] bR I₀ [m' + 1] hlen₀
          rw [List.append_nil, List.nil_append] at happ
          have hz : tailDeltaProd d u bL [] bR L (I₀ ++ [m' + 1]) = 0 := by
            rw [happ]; dsimp [tailDeltaProd]; rw [hbR_eq, (hemptyBR_deg bL L).2 m', mul_zero]
          rw [hz, ite_self]
        · intro h0_not
          exact (h0_not (Finset.mem_range.mpr (by omega))).elim
    -- Combine inner delta sum with outer cluster factors
    have hsurv_le : survProb μ p_cut (N' - p_cut) 0 ≤
        C₈ * Real.exp (-c₈ * ((N' - p_cut : ℕ) : ℝ)) :=
      hexpl N' μ hμ_props p_cut hp_len
    let prefFactor : ℝ := Real.exp (dotR t_u (zToR x)) *
      ((a_cluster d u.1 bL.C bL.y * phiInit d u bL) *
        (listMidProdA d u.1 L * a_cluster d u.1 bR.C bR.y))
    have hpref_nn : 0 ≤ prefFactor := by
      dsimp [prefFactor]; unfold phiInit
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg
        (mul_nonneg (a_cluster_nonneg huβ _ _) (hq_pos _).le)
        (mul_nonneg (listMidProdA_nonneg huβ _) (a_cluster_nonneg huβ _ _)))
    have hlhs_eq :
        (∑ I_sub : {I : List ℕ // I ∈ memConfigs (L.length + 1)},
          if ∀ c, p_cut ≤ c → c < N' → ¬ isCutInList I_sub.1 c then
            weightFull d u t_u ((validFullEquivSigmaLWord Y).symm ⟨(bL, L, bR), I_sub⟩)
          else 0) =
        prefFactor * ((∏ k ∈ Finset.range N', Φ_step k) * survProb μ p_cut (N' - p_cut) 0) := by
      rw [← hdelta_sum_eq, Finset.mul_sum, Finset.univ_eq_attach,
        ← Finset.sum_attach (memConfigs (L.length + 1))]
      refine Finset.sum_congr rfl fun I_sub _ => ?_
      have hd_cfg : dispFull ((validFullEquivSigmaLWord Y).symm ⟨(bL, L, bR), I_sub⟩) = x := hdisp
      unfold weightFull
      rw [hd_cfg]
      dsimp [prefFactor, validFullEquivSigmaLWord]
      split_ifs
      · ring
      · rw [mul_zero]
    have hw_fac := (lwordCluster_props hY t_u hq_pos hq_trans htele_step (bL, L, bR)).2.2.2.1
    rw [hdisp] at hw_fac
    rw [hlhs_eq, hΦ_N'_eq]
    calc prefFactor *
          ((listMidProdPhi d u (Hist.base bL) L *
            phiTrans d u bR.C.verts ((Hist.base bL).appendList L)) *
            survProb μ p_cut (N' - p_cut) 0)
        ≤ prefFactor *
          ((listMidProdPhi d u (Hist.base bL) L *
            phiTrans d u bR.C.verts ((Hist.base bL).appendList L)) *
            (C₈ * Real.exp (-c₈ * ((N' - p_cut : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsurv_le (by
              rw [← hΦ_N'_eq]; exact Finset.prod_nonneg fun k _ => (hΦ_pos k).le))
            hpref_nn
      _ = (C₈ * Real.exp (-c₈ * ((N' - p_cut : ℕ) : ℝ))) *
          (Real.exp (dotR t_u (zToR x)) * w_cluster d u (lwordCluster hY (bL, L, bR)) x) := by
          rw [hw_fac]; dsimp [prefFactor]; ring
  -- Now evaluate the tsum over ValidFullConfig Y via validFullEquivSigmaLWord
  let f_sig : (Σ lw : LWord Y, {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)}) → ℝ :=
    fun q => if pred ((validFullEquivSigmaLWord Y).symm q) then
      weightFull d u t_u ((validFullEquivSigmaLWord Y).symm q) else 0
  have hf_sig_nn : ∀ q, 0 ≤ f_sig q := fun q => by
    dsimp [f_sig]; split_ifs <;> [exact hwf_nn _; exact le_rfl]
  have hf_sig_sum : Summable f_sig := by
    have h1 := (validFullEquivSigmaLWord Y).symm.summable_iff.mpr hpred_sum
    exact h1
  have htsum_sig : (∑' cfg : ValidFullConfig Y, if pred cfg then weightFull d u t_u cfg else 0) =
      ∑' lw : LWord Y, ∑ I_sub : {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)}, f_sig ⟨lw, I_sub⟩ := by
    have hcfg_eq : (fun cfg : ValidFullConfig Y => if pred cfg then weightFull d u t_u cfg else 0) =
        fun cfg => f_sig (validFullEquivSigmaLWord Y cfg) := by
      funext cfg; dsimp [f_sig]; rw [(validFullEquivSigmaLWord Y).symm_apply_apply]
    rw [hcfg_eq, (validFullEquivSigmaLWord Y).tsum_eq f_sig,
      hf_sig_sum.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
    exact tsum_congr fun _ => tsum_fintype _
  -- Split lw into short words (< η₀ |x|) and long words (≥ η₀ |x|)
  have hw_nn : ∀ C : SpatialCluster d, 0 ≤ w_cluster d u C x :=
    fun C => w_cluster_nonneg huβ (hq_pos C.verts).le x
  let g_short_C : SpatialCluster d → ℝ := fun C =>
    if (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) then
      Real.exp (dotR t_u (zToR x)) * w_cluster d u C x else 0
  let g_all_C : SpatialCluster d → ℝ := fun C =>
    Real.exp (dotR t_u (zToR x)) * w_cluster d u C x
  have hg_all_sum : Summable g_all_C := hG_hasSum.summable.mul_left _
  have hg_short_sum : Summable g_short_C := by
    refine (summable_ite_of_nonneg hw_nn hG_hasSum.summable
      (fun C => (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x))).mul_left
      (Real.exp (dotR t_u (zToR x))) |>.congr fun C => ?_
    dsimp [g_short_C]; split_ifs <;> ring
  let K_long : ℝ := C₈ * Real.exp (2 * c₈) * Real.exp (-(c₈ * η₀) * l2NormR (zToR x))
  have hK_long_nn : 0 ≤ K_long := by dsimp [K_long]; positivity
  -- Pointwise bound on the inner sum over I_sub for each lw
  let B_lw : LWord Y → ℝ := fun lw =>
    if lwordDisp lw = x then
      (if ((lw.2.1.length + 1 : ℕ) : ℝ) < η₀ * l2NormR (zToR x) then
        Real.exp (dotR t_u (zToR x)) * w_cluster d u (lwordCluster hY lw) x
       else
        K_long * (Real.exp (dotR t_u (zToR x)) * w_cluster d u (lwordCluster hY lw) x))
    else 0
  have hB_lw_nn : ∀ lw, 0 ≤ B_lw lw := fun lw => by
    dsimp [B_lw]
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (hw_nn _)
    · exact mul_nonneg hK_long_nn (mul_nonneg (Real.exp_pos _).le (hw_nn _))
    · exact le_rfl
  have hlw_pt : ∀ lw : LWord Y,
      (∑ I_sub : {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)}, f_sig ⟨lw, I_sub⟩) ≤
        B_lw lw := by
    intro lw
    dsimp [B_lw]
    by_cases hd : lwordDisp lw = x
    · rw [ite_eq_left_iff.mpr (fun h => (h hd).elim)]
      by_cases hshort : ((lw.2.1.length + 1 : ℕ) : ℝ) < η₀ * l2NormR (zToR x)
      · rw [ite_eq_left_iff.mpr (fun h => (h hshort).elim)]
        have htot := (lwordCluster_props hY t_u hq_pos hq_trans htele_step lw).2.2.2.2
        rw [hd] at htot
        rw [htot]
        refine Finset.sum_le_sum fun I_sub _ => ?_
        dsimp [f_sig]
        split_ifs <;> [exact le_rfl; exact hwf_nn _]
      · rw [ite_eq_right_iff.mpr (fun h => (hshort h).elim)]
        by_cases hlen_ok : p_cut ≤ lw.2.1.length + 1 - r_drop ∧ (r_drop = 1 → lw.2.2 = emptyBR Y)
        · have hsub_eq : ∀ I_sub : {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)},
              f_sig ⟨lw, I_sub⟩ =
                if ∀ c, p_cut ≤ c → c < lw.2.1.length + 1 - r_drop → ¬ isCutInList I_sub.1 c then
                  weightFull d u t_u ((validFullEquivSigmaLWord Y).symm ⟨lw, I_sub⟩)
                else 0 := by
            intro I_sub
            dsimp only [f_sig]
            by_cases hc : ∀ c, p_cut ≤ c → c < lw.2.1.length + 1 - r_drop → ¬ isCutInList I_sub.1 c
            · have hp_true : pred ((validFullEquivSigmaLWord Y).symm ⟨lw, I_sub⟩) :=
                ⟨hd, hlen_ok.1, hlen_ok.2, hc⟩
              rw [if_pos hp_true, if_pos hc]
            · have hp_false : ¬ pred ((validFullEquivSigmaLWord Y).symm ⟨lw, I_sub⟩) :=
                fun h => hc h.2.2.2
              rw [if_neg hp_false, if_neg hc]
          simp_rw [hsub_eq]
          have h1 := hinner_bound lw hd hlen_ok.1 hlen_ok.2
          have hr_le1 : r_drop ≤ 1 := by rcases hr_cases with rfl | rfl <;> omega
          have hnat_ge : lw.2.1.length + 1 ≤ (lw.2.1.length + 1 - r_drop - p_cut) + 2 := by
            have := hlen_ok.1; omega
          have hreal_ge : η₀ * l2NormR (zToR x) - 2 ≤
              ((lw.2.1.length + 1 - r_drop - p_cut : ℕ) : ℝ) := by
            have hge1 : η₀ * l2NormR (zToR x) ≤ ((lw.2.1.length + 1 : ℕ) : ℝ) := not_lt.mp hshort
            have hge2 : ((lw.2.1.length + 1 : ℕ) : ℝ) ≤
                ((lw.2.1.length + 1 - r_drop - p_cut : ℕ) : ℝ) + 2 := by exact_mod_cast hnat_ge
            linarith
          have hexp_le : C₈ * Real.exp (-c₈ * ((lw.2.1.length + 1 - r_drop - p_cut : ℕ) : ℝ)) ≤
              K_long := by
            dsimp [K_long]
            rw [mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC₈_pos.le
          exact h1.trans (mul_le_mul_of_nonneg_right hexp_le
            (mul_nonneg (Real.exp_pos _).le (hw_nn _)))
        · have hzero : ∀ I_sub : {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)},
              f_sig ⟨lw, I_sub⟩ = 0 := by
            intro I_sub
            dsimp [f_sig, pred, validFullEquivSigmaLWord]
            exact ite_eq_right_iff.mpr fun h => (hlen_ok ⟨h.2.1, h.2.2.1⟩).elim
          simp_rw [hzero]
          rw [Finset.sum_const_zero]
          exact mul_nonneg hK_long_nn (mul_nonneg (Real.exp_pos _).le (hw_nn _))
    · rw [ite_eq_right_iff.mpr (fun h => (hd h).elim)]
      have hzero : ∀ I_sub : {I : List ℕ // I ∈ memConfigs (lw.2.1.length + 1)},
          f_sig ⟨lw, I_sub⟩ = 0 := by
        intro I_sub
        dsimp [f_sig, pred]
        exact ite_eq_right_iff.mpr fun h => (hd h.1).elim
      simp_rw [hzero]
      rw [Finset.sum_const_zero]
  -- Bound any finite sum of B_lw over LWord Y via lwordFiberMap_inj
  have hB_fin : ∀ s : Finset (LWord Y),
      ∑ lw ∈ s, B_lw lw ≤
        (C₃ + C₈ * Real.exp (2 * c₈)) * Real.exp (-ν_star * l2NormR (zToR x)) := by
    intro s
    let s' := s.filter (fun lw => lwordDisp lw = x)
    have hs_eq : ∑ lw ∈ s, B_lw lw = ∑ lw ∈ s', B_lw lw := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun lw => lwordDisp lw = x)]
      have hz : ∑ lw ∈ s.filter (fun lw => ¬ lwordDisp lw = x), B_lw lw = 0 :=
        Finset.sum_eq_zero fun lw hlw => by
          dsimp [B_lw]; exact ite_eq_right_iff.mpr fun h => ((Finset.mem_filter.mp hlw).2 h).elim
      dsimp [s']; rw [hz, add_zero]
    rw [hs_eq, ← Finset.sum_attach s']
    let emb : {lw // lw ∈ s'} → SpatialCluster d :=
      fun a => lwordCluster hY a.1
    have hemb_inj : Function.Injective emb := by
      intro a b h
      have hsub := lwordFiberMap_inj hY x
        (a₁ := ⟨a.1, (Finset.mem_filter.mp a.2).2⟩)
        (a₂ := ⟨b.1, (Finset.mem_filter.mp b.2).2⟩) h
      exact Subtype.ext (congrArg (fun z : {lw : LWord Y // lwordDisp lw = x} => z.1) hsub)
    have hpt_C : ∀ a : {lw // lw ∈ s'},
        B_lw a.1 ≤ g_short_C (emb a) + K_long * g_all_C (emb a) := by
      intro a
      have hd : lwordDisp a.1 = x := (Finset.mem_filter.mp a.2).2
      have hcnt : decompCount Y (emb a) x = a.1.2.1.length + 1 := by
        have h1 := (lwordCluster_props hY t_u hq_pos hq_trans htele_step a.1).2.2.1
        rwa [hd] at h1
      dsimp [B_lw, g_short_C, g_all_C, emb]
      rw [ite_eq_left_iff.mpr (fun h => (h hd).elim), hcnt]
      split_ifs
      · linarith [mul_nonneg hK_long_nn (mul_nonneg (Real.exp_pos (dotR t_u (zToR x))).le (hw_nn (lwordCluster hY a.1)))]
      · linarith
    have hcomb_sum : Summable (fun C : SpatialCluster d => g_short_C C + K_long * g_all_C C) :=
      hg_short_sum.add (hg_all_sum.mul_left K_long)
    have hcomb_nn : ∀ C : SpatialCluster d, 0 ≤ g_short_C C + K_long * g_all_C C := fun C =>
      add_nonneg (by dsimp [g_short_C]; split_ifs <;> [exact mul_nonneg (Real.exp_pos _).le (hw_nn C); exact le_rfl])
        (mul_nonneg hK_long_nn (mul_nonneg (Real.exp_pos _).le (hw_nn C)))
    have hshort_tsum_le : (∑' C : SpatialCluster d, g_short_C C) ≤
        C₃ * Real.exp (-ν_star * l2NormR (zToR x)) := by
      have h1 : (∑' C : SpatialCluster d, g_short_C C) =
          Real.exp (dotR t_u (zToR x)) *
            ∑' C : SpatialCluster d,
              if (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) then w_cluster d u C x else 0 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun C => ?_
        dsimp [g_short_C]; split_ifs <;> ring
      rw [h1]
      have hnu1 : ν_star ≤ c₃ := min_le_left _ _
      exact hmass_gap.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [l2NormR_nonneg (zToR x)])) hC₃_pos.le)
    have hall_tsum_le : K_long * (∑' C : SpatialCluster d, g_all_C C) ≤
        (C₈ * Real.exp (2 * c₈)) * Real.exp (-ν_star * l2NormR (zToR x)) := by
      have h1 : (∑' C : SpatialCluster d, g_all_C C) =
          Real.exp (dotR t_u (zToR x)) * G_inf d u x := by
        dsimp [g_all_C]; rw [tsum_mul_left, hG_hasSum.tsum_eq]
      rw [h1]
      have h2 : K_long * (Real.exp (dotR t_u (zToR x)) * G_inf d u x) ≤ K_long * 1 :=
        mul_le_mul_of_nonneg_left hG_le1 hK_long_nn
      rw [mul_one] at h2
      have hnu2 : ν_star ≤ c₈ * η₀ := min_le_right _ _
      exact h2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [l2NormR_nonneg (zToR x)]))
        (mul_pos hC₈_pos (Real.exp_pos _)).le)
    calc ∑ a ∈ s'.attach, B_lw a.1
        ≤ ∑ a ∈ s'.attach, (g_short_C (emb a) + K_long * g_all_C (emb a)) :=
          Finset.sum_le_sum fun a _ => hpt_C a
      _ = ∑ C ∈ s'.attach.image emb, (g_short_C C + K_long * g_all_C C) :=
          (Finset.sum_image (f := fun C => g_short_C C + K_long * g_all_C C) (fun a _ b _ h => hemb_inj h)).symm
      _ ≤ ∑' C : SpatialCluster d, (g_short_C C + K_long * g_all_C C) :=
          hcomb_sum.sum_le_tsum _ (fun C _ => hcomb_nn C)
      _ = (∑' C : SpatialCluster d, g_short_C C) +
            K_long * (∑' C : SpatialCluster d, g_all_C C) := by
          rw [Summable.tsum_add hg_short_sum (hg_all_sum.mul_left K_long), tsum_mul_left]
      _ ≤ C₃ * Real.exp (-ν_star * l2NormR (zToR x)) +
            (C₈ * Real.exp (2 * c₈)) * Real.exp (-ν_star * l2NormR (zToR x)) :=
          add_le_add hshort_tsum_le hall_tsum_le
      _ = (C₃ + C₈ * Real.exp (2 * c₈)) * Real.exp (-ν_star * l2NormR (zToR x)) := by ring
  rw [htsum_sig]
  refine Real.tsum_le_of_sum_le
    (fun lw => Finset.sum_nonneg fun I_sub _ => hf_sig_nn ⟨lw, I_sub⟩) fun s => ?_
  exact (Finset.sum_le_sum fun lw _ => hlw_pt lw).trans (hB_fin s)

/-! ### Step 4 Helpers: Block Cone Displacements, `a_cluster` Positivity and Monotonicity,
    and Explicit `d + 1` Irreducible Cluster Builders -/

private lemma sufDisp_cone {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)} (hY : IsGoodCone ξ₀ Y) :
    ∀ L : List (AIrr Y),
      (sufDisp L = 0 ∨ zToR (sufDisp L) ∈ Y) ∧
      (1 ≤ L.length → zToR (sufDisp L) ∈ Y)
  | [] => ⟨Or.inl rfl, fun h => by simp at h⟩
  | γ :: rest => by
    rcases sufDisp_cone hY rest with ⟨hrest, _⟩
    have hmem : zToR (sufDisp (γ :: rest)) ∈ Y := by
      dsimp [sufDisp]
      rcases hrest with h0 | hY_rest
      · rw [h0, add_zero]; exact γ.y_cone
      · rw [zToR_add]; exact hY.add_mem _ γ.y_cone _ hY_rest
    exact ⟨Or.inr hmem, fun _ => hmem⟩

private lemma block_disp_cone {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)} (hY : IsGoodCone ξ₀ Y) :
    (∀ blk : CutFreeLeft Y, dispLeft blk = 0 ∨ zToR (dispLeft blk) ∈ Y) ∧
    (∀ blk : CutFreeRight Y, dispRight blk = 0 ∨ zToR (dispRight blk) ∈ Y) ∧
    (∀ blk : CutFreeMid Y, zToR (dispMid blk) ∈ Y) := by
  refine ⟨fun blk => ?_, fun blk => ?_, fun blk => (sufDisp_cone hY blk.L).2 blk.L_pos⟩
  · unfold dispLeft
    rcases blk.bL.y_cone with h1 | h1 <;> rcases (sufDisp_cone hY blk.L).1 with h2 | h2
    · left; rw [h1, h2, add_zero]
    · right; rw [h1, zero_add]; exact h2
    · right; rw [h2, add_zero]; exact h1
    · right; rw [zToR_add]; exact hY.add_mem _ h1 _ h2
  · unfold dispRight
    rcases (sufDisp_cone hY blk.L).1 with h1 | h1 <;> rcases blk.bR.y_cone with h2 | h2
    · left; rw [h1, h2, add_zero]
    · right; rw [h1, zero_add]; exact h2
    · right; rw [h2, add_zero]; exact h1
    · right; rw [zToR_add]; exact hY.add_mem _ h1 _ h2

private lemma edgeParityWeight_pos {β : ℝ} (hβ : 0 < β) (k : Fin 3) :
    0 < edgeParityWeight β k := by
  fin_cases k
  · simp [edgeParityWeight]
  · dsimp [edgeParityWeight]
    rw [Real.sinh_eq]
    have h1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : 1 < Real.exp β := Real.one_lt_exp_iff.mpr hβ
    linarith
  · dsimp [edgeParityWeight]
    rw [Real.cosh_eq, Real.exp_neg]
    have hp : 0 < Real.exp β := Real.exp_pos β
    have h2 : 1 < Real.exp β := Real.one_lt_exp_iff.mpr hβ
    have hid : (Real.exp β + (Real.exp β)⁻¹) / 2 - 1 =
        (Real.exp β - 1) ^ 2 / (2 * Real.exp β) := by
      field_simp [hp.ne']; ring
    rw [hid]
    exact div_pos (sq_pos_of_pos (by linarith)) (by positivity)

private lemma edgeParityWeight_mono {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hle : β₁ ≤ β₂) (k : Fin 3) :
    edgeParityWeight β₁ k ≤ edgeParityWeight β₂ k := by
  fin_cases k
  · simp [edgeParityWeight]
  · dsimp [edgeParityWeight]
    rw [Real.sinh_eq, Real.sinh_eq]
    have h1 : Real.exp β₁ ≤ Real.exp β₂ := Real.exp_le_exp.mpr hle
    have h2 : Real.exp (-β₂) ≤ Real.exp (-β₁) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · dsimp [edgeParityWeight]
    have hp1 : 0 < Real.exp β₁ := Real.exp_pos β₁
    have hp2 : 0 < Real.exp β₂ := Real.exp_pos β₂
    have he1 : 1 ≤ Real.exp β₁ := Real.one_le_exp hβ₁
    have he12 : Real.exp β₁ ≤ Real.exp β₂ := Real.exp_le_exp.mpr hle
    have hdiff : Real.cosh β₂ - Real.cosh β₁ =
        (Real.exp β₂ - Real.exp β₁) * (Real.exp β₁ * Real.exp β₂ - 1) /
          (2 * Real.exp β₁ * Real.exp β₂) := by
      rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
      field_simp [hp1.ne', hp2.ne']; ring
    have hnn : 0 ≤ Real.cosh β₂ - Real.cosh β₁ := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    linarith

private lemma a_cluster_mono {d : ℕ} {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hle : β₁ ≤ β₂)
    (C : SpatialCluster d) (x : ZLat d) :
    a_cluster d β₁ C x ≤ a_cluster d β₂ C x := by
  classical
  unfold a_cluster
  by_cases h0x : (0 : ZLat d) ∈ C.verts ∧ x ∈ C.verts
  · simp only [h0x, ↓reduceIte]
    refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
    by_cases hc : paritySources C n = ∅ ∧
        paritySources C m = (if x = 0 then ∅ else {0, x}) ∧
        (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0)
    · rw [ite_true hc, ite_true hc]
      have hprod_mono : ∀ (s : Finset C.edges),
          (∏ e ∈ s, edgeParityWeight β₁ (n e) * edgeParityWeight β₁ (m e)) ≤
          (∏ e ∈ s, edgeParityWeight β₂ (n e) * edgeParityWeight β₂ (m e)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul
            (mul_le_mul (edgeParityWeight_mono hβ₁ hle (n a))
              (edgeParityWeight_mono hβ₁ hle (m a))
              (edgeParityWeight_nonneg hβ₁ (m a))
              (edgeParityWeight_nonneg (hβ₁.trans hle) (n a)))
            ih
            (Finset.prod_nonneg fun e _ =>
              mul_nonneg (edgeParityWeight_nonneg hβ₁ (n e)) (edgeParityWeight_nonneg hβ₁ (m e)))
            (mul_nonneg (edgeParityWeight_nonneg (hβ₁.trans hle) (n a))
              (edgeParityWeight_nonneg (hβ₁.trans hle) (m a)))
      exact hprod_mono Finset.univ
    · rw [ite_false hc, ite_false hc]
  · simp only [h0x, ↓reduceIte, le_rfl]

private lemma a_cluster_pos {d : ℕ} {β : ℝ} (hβ : 0 < β) (C : SpatialCluster d)
    {x : ZLat d} (h0 : (0 : ZLat d) ∈ C.verts) (hx : x ∈ C.verts) :
    0 < a_cluster d β C x := by
  classical
  -- Construct m₀ with paritySources C m₀ = (if x = 0 then ∅ else {0, x}) by toggling along a path
  have hex_m : ∀ {z : ZLat d}, z ∈ C.verts →
      Relation.ReflTransGen (fun a b => s(a, b) ∈ C.edges) 0 z →
      ∃ m : C.edges → Fin 3,
        paritySources C m = (if z = 0 then (∅ : Finset (ZLat d)) else {0, z}) := by
    intro z hz hpath
    induction hpath with
    | refl =>
      refine ⟨fun _ => 0, ?_⟩
      simp only [↓reduceIte]
      ext v
      simp only [paritySources, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hodd
      unfold hasOddDegree at hodd
      have hemp : Finset.univ.filter (fun e : C.edges => v ∈ e.1 ∧ (0 : Fin 3) = 1) = ∅ := by
        ext e; simp
      rw [hemp, Finset.card_empty] at hodd
      exact Nat.not_odd_zero hodd
    | @tail a b h0a hab ih =>
      rcases mem_edges_props C hab with ⟨ha, hb, _, hab_ne⟩
      rcases ih ha with ⟨m, hm⟩
      let e₀ : C.edges := ⟨s(a, b), hab⟩
      let m' : C.edges → Fin 3 := fun e =>
        if e = e₀ then (if m e₀ = 1 then 0 else 1) else m e
      have hflip : ∀ v : ZLat d,
          hasOddDegree C m' v ↔
            (if v = a ∨ v = b then ¬ hasOddDegree C m v else hasOddDegree C m v) := by
        intro v
        unfold hasOddDegree
        let S₀ := Finset.univ.filter (fun e : C.edges => v ∈ e.1 ∧ m e = 1)
        let S₁ := Finset.univ.filter (fun e : C.edges => v ∈ e.1 ∧ m' e = 1)
        have hmem_e0 : v ∈ e₀.1 ↔ (v = a ∨ v = b) := by
          dsimp [e₀]; exact Sym2.mem_iff
        by_cases hv : v = a ∨ v = b
        · rw [ite_true hv]
          have hve0 : v ∈ e₀.1 := hmem_e0.mpr hv
          by_cases hm1 : m e₀ = 1
          · have he0_in : e₀ ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve0, hm1⟩
            have hS_eq : S₁ = S₀.erase e₀ := by
              ext e
              simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases he : e = e₀
              · subst he; simp [m', hm1]
              · simp [m', he]
            have hcard : S₁.card + 1 = S₀.card := by
              rw [hS_eq]; exact Finset.card_erase_add_one he0_in
            rw [← hcard, Nat.odd_add_one, not_not]
          · have he0_not : e₀ ∉ S₀ := fun h => hm1 (Finset.mem_filter.mp h).2.2
            have hS_eq : S₁ = insert e₀ S₀ := by
              ext e
              simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases he : e = e₀
              · subst he; simp [m', hm1, hve0]
              · simp [m', he]
            have hcard : S₁.card = S₀.card + 1 := by
              rw [hS_eq, Finset.card_insert_of_notMem he0_not]
            rw [hcard, Nat.odd_add_one]
        · rw [ite_false hv]
          have hve0 : v ∉ e₀.1 := fun h => hv (hmem_e0.mp h)
          have hS_eq : S₁ = S₀ := by
            ext e
            simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases he : e = e₀
            · subst he; simp [hve0]
            · simp [m', he]
          change Odd S₁.card ↔ Odd S₀.card
          rw [hS_eq]
      refine ⟨m', ?_⟩
      ext v
      have hsrc_m : ∀ v ∈ C.verts,
          hasOddDegree C m v ↔ v ∈ (if a = 0 then (∅ : Finset (ZLat d)) else {0, a}) := by
        intro w hw
        rw [← hm]
        simp [paritySources, hw]
      by_cases hvC : v ∈ C.verts
      · simp only [paritySources, Finset.mem_filter, hvC, true_and, hflip v]
        by_cases ha0 : a = 0
        · subst ha0
          have hb0 : b ≠ 0 := hab_ne.symm
          simp only [ite_true, ite_false hb0, Finset.mem_insert, Finset.mem_singleton]
          have hvm : ¬ hasOddDegree C m v := by
            rw [hsrc_m v hvC]; simp
          by_cases hvab : v = 0 ∨ v = b
          · rw [ite_true hvab]; exact ⟨fun _ => hvab, fun _ => hvm⟩
          · rw [ite_false hvab]; exact ⟨fun h => (hvm h).elim, fun h => (hvab h).elim⟩
        · by_cases hb0 : b = 0
          · subst hb0
            simp only [ite_true, Finset.notMem_empty, iff_false]
            have hvm : hasOddDegree C m v ↔ (v = 0 ∨ v = a) := by
              rw [hsrc_m v hvC, ite_false ha0]
              simp
            by_cases hvab : v = a ∨ v = 0
            · rw [ite_true hvab, not_not, hvm]; tauto
            · rw [ite_false hvab, hvm]; tauto
          · simp only [ite_false hb0, Finset.mem_insert, Finset.mem_singleton]
            have hvm : hasOddDegree C m v ↔ (v = 0 ∨ v = a) := by
              rw [hsrc_m v hvC, ite_false ha0]
              simp
            by_cases hvab : v = a ∨ v = b
            · rw [ite_true hvab, hvm]; by_cases hv0 : v = 0 <;> by_cases hva : v = a <;>
                by_cases hvb : v = b <;> subst_vars <;> tauto
            · rw [ite_false hvab, hvm]; tauto
      · constructor
        · intro h; exact (hvC (Finset.mem_filter.mp h).1).elim
        · intro h
          by_cases hb0 : b = 0
          · subst hb0; rw [ite_true rfl] at h; exact (Finset.notMem_empty v h).elim
          · rw [ite_false hb0] at h
            rcases Finset.mem_insert.mp h with rfl | hv'
            · exact (hvC h0).elim
            · rw [Finset.mem_singleton.mp hv'] at hvC; exact (hvC hb).elim
  rcases hex_m hx (C.connected 0 h0 x hx) with ⟨m₀, hm₀⟩
  let n₀ : C.edges → Fin 3 := fun _ => 2
  have hn₀ : paritySources C n₀ = ∅ := by
    ext v
    simp only [paritySources, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hodd
    unfold hasOddDegree at hodd
    have hemp : Finset.univ.filter (fun e : C.edges => v ∈ e.1 ∧ (2 : Fin 3) = 1) = ∅ := by
      ext e; simp
    rw [hemp, Finset.card_empty] at hodd
    exact Nat.not_odd_zero hodd
  have hcond₀ : paritySources C n₀ = ∅ ∧
      paritySources C m₀ = (if x = 0 then ∅ else {0, x}) ∧
      (∀ e : C.edges, n₀ e ≠ 0 ∨ m₀ e ≠ 0) :=
    ⟨hn₀, hm₀, fun _ => Or.inl (by decide)⟩
  unfold a_cluster
  rw [ite_true ⟨h0, hx⟩]
  have hprod_pos : 0 < ∏ e : C.edges, edgeParityWeight β (n₀ e) * edgeParityWeight β (m₀ e) :=
    Finset.prod_pos fun e _ =>
      mul_pos (edgeParityWeight_pos hβ (n₀ e)) (edgeParityWeight_pos hβ (m₀ e))
  have hterm_nn : ∀ (n m : C.edges → Fin 3),
      0 ≤ (if paritySources C n = ∅ ∧
              paritySources C m = (if x = 0 then ∅ else {0, x}) ∧
              (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0) then
            ∏ e : C.edges, edgeParityWeight β (n e) * edgeParityWeight β (m e)
          else 0) := by
    intro n m
    by_cases hc : paritySources C n = ∅ ∧
        paritySources C m = (if x = 0 then ∅ else {0, x}) ∧
        (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0)
    · rw [ite_true hc]
      exact Finset.prod_nonneg fun e _ =>
        mul_nonneg (edgeParityWeight_nonneg hβ.le _) (edgeParityWeight_nonneg hβ.le _)
    · rw [ite_false hc]
  have hle1 := Finset.single_le_sum (f := fun m : C.edges → Fin 3 =>
      if paritySources C n₀ = ∅ ∧
         paritySources C m = (if x = 0 then ∅ else {0, x}) ∧
         (∀ e : C.edges, n₀ e ≠ 0 ∨ m e ≠ 0) then
        ∏ e : C.edges, edgeParityWeight β (n₀ e) * edgeParityWeight β (m e)
      else 0)
    (fun m _ => hterm_nn n₀ m) (Finset.mem_univ m₀)
  rw [ite_eq_left_iff.mpr (fun h => (h hcond₀).elim)] at hle1
  have hle2 := Finset.single_le_sum (f := fun n : C.edges → Fin 3 =>
      ∑ m : C.edges → Fin 3,
        if paritySources C n = ∅ ∧
           paritySources C m = (if x = 0 then ∅ else {0, x}) ∧
           (∀ e : C.edges, n e ≠ 0 ∨ m e ≠ 0) then
          ∏ e : C.edges, edgeParityWeight β (n e) * edgeParityWeight β (m e)
        else 0)
    (fun n _ => Finset.sum_nonneg fun m _ => hterm_nn n m) (Finset.mem_univ n₀)
  exact lt_of_lt_of_le hprod_pos (hle1.trans hle2)

private def addVertexEdgeCluster {d : ℕ} (C : SpatialCluster d) (u v : ZLat d)
    (hu : u ∈ C.verts) (hnn : isNearestNeighbor u v) : SpatialCluster d := by
  classical
  exact
    { verts := insert v C.verts
      edges := insert s(u, v) C.edges
      verts_nonempty := Finset.insert_nonempty v C.verts
      edges_valid := fun e he => by
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨u, v, rfl, Finset.mem_insert_of_mem hu, Finset.mem_insert_self v _, hnn⟩
        · obtain ⟨a, b, rfl, ha, hb, hab⟩ := C.edges_valid e he'
          exact ⟨a, b, rfl, Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb, hab⟩
      connected := fun x hx y hy => by
        have hfrom_u : ∀ z ∈ insert v C.verts,
            Relation.ReflTransGen (fun a b => s(a, b) ∈ insert s(u, v) C.edges) u z := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Relation.ReflTransGen.single (Finset.mem_insert_self _ _)
          · exact Relation.ReflTransGen.mono
              (fun _ _ h => Finset.mem_insert_of_mem h) u z (C.connected u hu z hz')
        exact (reflTransGen_symm (hfrom_u x hx)).trans (hfrom_u y hy) }

private def addEdgeCluster {d : ℕ} (C : SpatialCluster d) (a b : ZLat d)
    (ha : a ∈ C.verts) (hb : b ∈ C.verts) (hnn : isNearestNeighbor a b) : SpatialCluster d := by
  classical
  exact
    { verts := C.verts
      edges := insert s(a, b) C.edges
      verts_nonempty := C.verts_nonempty
      edges_valid := fun e he => by
        rcases Finset.mem_insert.mp he with rfl | he'
        · exact ⟨a, b, rfl, ha, hb, hnn⟩
        · exact C.edges_valid e he'
      connected := fun x hx y hy =>
        Relation.ReflTransGen.mono (fun _ _ h => Finset.mem_insert_of_mem h) x y
          (C.connected x hx y hy) }

private lemma G_inf_pos_all {d : ℕ} (ext : ExternalIsingInputs d) {u : ℝ × ℝ}
    (hu_pos : u ∈ posFieldDomain)
    (hq_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S)
    (hG_hasSum : ∀ x : ZLat d, HasSum (fun C : SpatialCluster d => w_cluster d u C x) (G_inf d u x)) :
    ∀ x : ZLat d, 0 < G_inf d u x := by
  have hunz : u ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain hu_pos
  have hw_nn : ∀ (x : ZLat d) (C : SpatialCluster d), 0 ≤ w_cluster d u C x :=
    fun x C => w_cluster_nonneg hu_pos.1.le (hq_pos C.verts).le x
  have hG0 : 0 < G_inf d u 0 := by
    have hw0 : 0 < w_cluster d u (singletonOriginCluster d) 0 := by
      unfold w_cluster
      rw [a_cluster_singletonOrigin, one_mul]
      exact hq_pos _
    exact lt_of_lt_of_le hw0
      ((hG_hasSum 0).summable.le_tsum (singletonOriginCluster d) (fun C _ => hw_nn 0 C) |>.trans_eq
        (hG_hasSum 0).tsum_eq)
  have hG_step : ∀ s : ZLat d, l1NormZ s = 1 → 0 < G_inf d u s := by
    intro s hs
    have hnn0s : isNearestNeighbor 0 s := by
      unfold isNearestNeighbor l1NormZ at hs ⊢
      simpa using hs
    let Cs := addVertexEdgeCluster (singletonOriginCluster d) 0 s
      (Finset.mem_singleton_self 0) hnn0s
    have h0_in : (0 : ZLat d) ∈ Cs.verts :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self 0)
    have hs_in : s ∈ Cs.verts := Finset.mem_insert_self s _
    have hws : 0 < w_cluster d u Cs s :=
      mul_pos (a_cluster_pos hu_pos.1 Cs h0_in hs_in) (hq_pos Cs.verts)
    exact lt_of_lt_of_le hws
      ((hG_hasSum s).summable.le_tsum Cs (fun C _ => hw_nn s C) |>.trans_eq
        (hG_hasSum s).tsum_eq)
  have hind : ∀ n : ℕ, ∀ x : ZLat d, l1NormZ x = n → 0 < G_inf d u x := by
    intro n
    induction n with
    | zero =>
      intro x hx0
      have hx_eq : x = 0 := by
        funext i
        unfold l1NormZ at hx0
        have hi0 : (x i).natAbs = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j : Fin d => (x j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hx0.le)
        exact Int.natAbs_eq_zero.mp hi0
      rw [hx_eq]; exact hG0
    | succ n ih =>
      intro x hxn
      have hex : ∃ i : Fin d, x i ≠ 0 := by
        by_contra hall; push Not at hall
        have : x = 0 := funext hall
        rw [this] at hxn; simp [l1NormZ] at hxn
      rcases hex with ⟨i, hi⟩
      let s : ZLat d := if 0 < x i then stdLatBasis i else -stdLatBasis i
      have hsl1 : l1NormZ s = 1 := by
        dsimp [s]
        split_ifs
        · exact l1NormZ_stdLatBasis i
        · have : l1NormZ (-stdLatBasis i) = l1NormZ (stdLatBasis i) := by unfold l1NormZ; simp
          rw [this]; exact l1NormZ_stdLatBasis i
      have hsub_l1 : l1NormZ (x - s) = n := by
        have hsum_x := (Finset.add_sum_erase Finset.univ (fun j : Fin d => (x j).natAbs)
          (Finset.mem_univ i)).symm
        have hsum_xs := (Finset.add_sum_erase Finset.univ (fun j : Fin d => ((x - s) j).natAbs)
          (Finset.mem_univ i)).symm
        have herase_eq : ∑ j ∈ Finset.univ.erase i, ((x - s) j).natAbs =
            ∑ j ∈ Finset.univ.erase i, (x j).natAbs := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          dsimp [s, stdLatBasis]
          split_ifs <;> simp [Pi.single_eq_of_ne hji]
        have hi_eq : ((x - s) i).natAbs + 1 = (x i).natAbs := by
          dsimp [s, stdLatBasis]
          split_ifs with hpos
          · simp; omega
          · simp; omega
        unfold l1NormZ at hxn ⊢
        omega
      have h1 := ih (x - s) hsub_l1
      have h2 := hG_step s hsl1
      have h3 := ext.ott_lem31_supermult u hunz (x - s) s
      rw [sub_add_cancel] at h3
      exact lt_of_lt_of_le (mul_pos h1 h2) h3
  exact fun x => hind (l1NormZ x) x rfl

private def mkAIrr {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)} (hY : IsGoodCone ξ₀ Y)
    (C : SpatialCluster d) (y : ZLat d)
    (h0 : (0 : ZLat d) ∈ C.verts) (hy : y ∈ C.verts) (hy_cone : zToR y ∈ Y)
    (hmid : ∀ u ∈ C.verts, (u = 0 ∨ zToR u ∈ Y) ∧ (u = y ∨ zToR y - zToR u ∈ Y))
    (hno_int : ∀ v ∈ C.verts, v ≠ 0 → v ≠ y → ¬ IsYConePoint Y C v) :
    AIrr Y where
  C := C
  y := y
  zero_mem := h0
  y_mem := hy
  y_cone := hy_cone
  verts_mid := hmid
  irred := by
    classical
    unfold decompCount
    have h0_ne_y : (0 : ZLat d) ≠ y := fun h =>
      hY.zero_not_mem (by rw [← zToR_zero, h]; exact hy_cone)
    have hfilt : C.verts.filter (fun v => IsYDecompPoint Y C y v) = {0, y} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvC, hdec⟩
        by_cases hv0 : v = 0
        · exact Or.inl hv0
        · by_cases hvy : v = y
          · exact Or.inr hvy
          · exact (hno_int v hvC hv0 hvy hdec.1).elim
      · rintro (hv0 | hvy)
        · rw [hv0]
          exact ⟨h0, zero_isYDecompPoint_of_verts_right hY C y h0 (Or.inr hy_cone)
            (fun u hu => (hmid u hu).1)⟩
        · rw [hvy]
          exact ⟨hy, endpoint_isYDecompPoint_of_verts_left hY C y hy (Or.inr hy_cone)
            (fun u hu => (hmid u hu).2)⟩
    rw [hfilt, Finset.card_pair h0_ne_y]

private lemma nn_sub_right {d : ℕ} (a w : ZLat d) (hw : l1NormZ w = 1) :
    isNearestNeighbor a (a + w) := by
  unfold isNearestNeighbor
  have hsub : a - (a + w) = -w := by abel
  have hneg : l1NormZ (-w) = l1NormZ w := by unfold l1NormZ; simp
  rw [hsub, hneg, hw]

private def singleEdgeAIrr {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)} (hY : IsGoodCone ξ₀ Y)
    (w : ZLat d) (hw_l1 : l1NormZ w = 1) (hw_Y : zToR w ∈ Y) : AIrr Y := by
  classical
  let C := addVertexEdgeCluster (singletonOriginCluster d) 0 w
    (Finset.mem_singleton_self 0) (by simpa using nn_sub_right 0 w hw_l1)
  have hverts : C.verts = {w, 0} := rfl
  refine mkAIrr hY C w
    (by rw [hverts]; simp)
    (by rw [hverts]; simp)
    hw_Y
    (fun u hu => ?_)
    (fun v hv hv0 hvw => ?_)
  · rw [hverts] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu0
    · exact ⟨Or.inr hw_Y, Or.inl rfl⟩
    · rw [Finset.mem_singleton.mp hu0]
      exact ⟨Or.inl rfl, Or.inr (by simpa [zToR_zero] using hw_Y)⟩
  · rw [hverts] at hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact (hvw rfl).elim
    · exact (hv0 (Finset.mem_singleton.mp hv')).elim

private def pathZeroCoordAIrr {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)} (hY : IsGoodCone ξ₀ Y)
    (e : ZLat d) (he_l1 : l1NormZ e = 1) (he_Y : zToR e ∈ Y)
    (r : Fin d) (hξ_r : ξ₀ r = 0)
    (hez_plus : zToR (e + stdLatBasis r) ∈ Y) : AIrr Y := by
  classical
  let er := stdLatBasis r
  let v₂ := e + er
  let y := e + v₂
  let C₁ := addVertexEdgeCluster (singletonOriginCluster d) 0 e
    (Finset.mem_singleton_self 0) (by simpa using nn_sub_right 0 e he_l1)
  let C₂ := addVertexEdgeCluster C₁ e v₂
    (Finset.mem_insert_self e _) (nn_sub_right e er (l1NormZ_stdLatBasis r))
  let C₃ := addVertexEdgeCluster C₂ v₂ y
    (Finset.mem_insert_self v₂ _) (by
      have : y = v₂ + e := by dsimp [y]; abel
      rw [this]; exact nn_sub_right v₂ e he_l1)
  have hverts : C₃.verts = {y, v₂, e, 0} := rfl
  have hy_Y : zToR y ∈ Y := by
    dsimp [y]; rw [zToR_add]; exact hY.add_mem _ he_Y _ hez_plus
  have her_notY : zToR er ∉ Y ∧ -zToR er ∉ Y := by
    have hdot0 : dotR ξ₀ (zToR er) = 0 := by dsimp [er]; rw [dotR_stdLatBasis, hξ_r]
    refine ⟨fun h => (lt_irrefl (0 : ℝ)) (hdot0 ▸ hY.dot_pos _ h), fun h => ?_⟩
    have hneg0 : dotR ξ₀ (-zToR er) = 0 := by rw [dotR_neg_right, hdot0, neg_zero]
    exact (lt_irrefl (0 : ℝ)) (hneg0 ▸ hY.dot_pos _ h)
  have hv₂_ne_e : v₂ ≠ e := by
    intro h
    have hc := congrFun h r
    dsimp [v₂, er, stdLatBasis] at hc
    simp at hc
  refine mkAIrr hY C₃ y
    (by rw [hverts]; simp)
    (by rw [hverts]; simp)
    hy_Y
    (fun u hu => ?_)
    (fun v hv hv0 hvy hcone => ?_)
  · rw [hverts] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu
    · rw [hu]; exact ⟨Or.inr hy_Y, Or.inl rfl⟩
    · rw [hu]; refine ⟨Or.inr hez_plus, Or.inr ?_⟩
      have : zToR y - zToR v₂ = zToR e := by dsimp [y]; rw [zToR_add]; abel
      rw [this]; exact he_Y
    · rw [hu]; refine ⟨Or.inr he_Y, Or.inr ?_⟩
      have : zToR y - zToR e = zToR v₂ := by dsimp [y]; rw [zToR_add]; abel
      rw [this]; exact hez_plus
    · rw [hu]; exact ⟨Or.inl rfl, Or.inr (by simpa [zToR_zero] using hy_Y)⟩
  · have hchar := (isYConePoint_iff_verts_and_edges hY C₃ v).mp hcone
    rw [hverts] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv | hv
    · exact hvy hv
    · rw [hv] at hchar
      have he_mem : e ∈ C₃.verts := by rw [hverts]; simp
      rcases hchar.2.1 e he_mem hv₂_ne_e.symm with h1 | h2
      · have : zToR e - zToR v₂ = -zToR er := by dsimp [v₂]; rw [zToR_add]; abel
        exact her_notY.2 (this ▸ h1)
      · have : zToR v₂ - zToR e = zToR er := by dsimp [v₂]; rw [zToR_add]; abel
        exact her_notY.1 (this ▸ h2)
    · rw [hv] at hchar
      have hv₂_mem : v₂ ∈ C₃.verts := by rw [hverts]; simp
      rcases hchar.2.1 v₂ hv₂_mem hv₂_ne_e with h1 | h2
      · have : zToR v₂ - zToR e = zToR er := by dsimp [v₂]; rw [zToR_add]; abel
        exact her_notY.1 (this ▸ h1)
      · have : zToR e - zToR v₂ = -zToR er := by dsimp [v₂]; rw [zToR_add]; abel
        exact her_notY.2 (this ▸ h2)
    · exact hv0 hv

private def squareTwoCoordsAIrr {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)} (hY : IsGoodCone ξ₀ Y)
    (e fk : ZLat d) (he_l1 : l1NormZ e = 1) (hfk_l1 : l1NormZ fk = 1)
    (he_ne_fk : e ≠ fk) (he_Y : zToR e ∈ Y) (hfk_Y : zToR fk ∈ Y) : AIrr Y := by
  classical
  let y := e + fk
  let C₁ := addVertexEdgeCluster (singletonOriginCluster d) 0 e
    (Finset.mem_singleton_self 0) (by simpa using nn_sub_right 0 e he_l1)
  let C₂ := addVertexEdgeCluster C₁ 0 fk
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self 0))
    (by simpa using nn_sub_right 0 fk hfk_l1)
  let C₃ := addVertexEdgeCluster C₂ e y
    (Finset.mem_insert_of_mem (Finset.mem_insert_self e _)) (nn_sub_right e fk hfk_l1)
  let C₄ := addEdgeCluster C₃ fk y
    (Finset.mem_insert_of_mem (Finset.mem_insert_self fk _))
    (Finset.mem_insert_self y _)
    (by have : y = fk + e := add_comm e fk; rw [this]; exact nn_sub_right fk e he_l1)
  have hverts : C₄.verts = {y, fk, e, 0} := by
    simp [C₄, C₃, C₂, C₁, addEdgeCluster, addVertexEdgeCluster, singletonOriginCluster]
  have hedges : C₄.edges = {s(fk, y), s(e, y), s(0, fk), s(0, e)} := by
    simp [C₄, C₃, C₂, C₁, addEdgeCluster, addVertexEdgeCluster, singletonOriginCluster]
  have hy_Y : zToR y ∈ Y := by dsimp [y]; rw [zToR_add]; exact hY.add_mem _ he_Y _ hfk_Y
  refine mkAIrr hY C₄ y
    (by rw [hverts]; simp)
    (by rw [hverts]; simp)
    hy_Y
    (fun u hu => ?_)
    (fun v hv hv0 hvy hcone => ?_)
  · rw [hverts] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu
    · rw [hu]; exact ⟨Or.inr hy_Y, Or.inl rfl⟩
    · rw [hu]; refine ⟨Or.inr hfk_Y, Or.inr ?_⟩
      have : zToR y - zToR fk = zToR e := by dsimp [y]; rw [zToR_add]; abel
      rw [this]; exact he_Y
    · rw [hu]; refine ⟨Or.inr he_Y, Or.inr ?_⟩
      have : zToR y - zToR e = zToR fk := by dsimp [y]; rw [zToR_add]; abel
      rw [this]; exact hfk_Y
    · rw [hu]; exact ⟨Or.inl rfl, Or.inr (by simpa [zToR_zero] using hy_Y)⟩
  · have hchar := (isYConePoint_iff_verts_and_edges hY C₄ v).mp hcone
    rw [hverts] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv | hv
    · exact hvy hv
    · rw [hv] at hchar
      -- v = fk: compare against e ∈ C₄.verts
      have he_mem : e ∈ C₄.verts := by rw [hverts]; simp
      rcases hchar.2.1 e he_mem he_ne_fk with he_fk | hfk_e
      · -- (zToR e - zToR fk) ∈ Y contradicts edge s(e, 0)
        have hedge_e0 : s(e, 0) ∈ C₄.edges := by rw [hedges, Sym2.eq_swap]; simp
        exact hchar.2.2 e 0 hedge_e0 ⟨he_fk, by simpa [zToR_zero] using hfk_Y⟩
      · -- (zToR fk - zToR e) ∈ Y contradicts edge s(y, e)
        have hedge_ye : s(y, e) ∈ C₄.edges := by rw [hedges, Sym2.eq_swap]; simp
        have hye : zToR y - zToR fk = zToR e := by dsimp [y]; rw [zToR_add]; abel
        exact hchar.2.2 y e hedge_ye ⟨hye ▸ he_Y, hfk_e⟩
    · rw [hv] at hchar
      -- v = e: compare against fk ∈ C₄.verts
      have hfk_mem : fk ∈ C₄.verts := by rw [hverts]; simp
      rcases hchar.2.1 fk hfk_mem he_ne_fk.symm with hfk_e | he_fk
      · -- (zToR fk - zToR e) ∈ Y contradicts edge s(fk, 0)
        have hedge_f0 : s(fk, 0) ∈ C₄.edges := by rw [hedges, Sym2.eq_swap]; simp
        exact hchar.2.2 fk 0 hedge_f0 ⟨hfk_e, by simpa [zToR_zero] using he_Y⟩
      · -- (zToR e - zToR fk) ∈ Y contradicts edge s(y, fk)
        have hedge_yf : s(y, fk) ∈ C₄.edges := by rw [hedges, Sym2.eq_swap]; simp
        have hyf : zToR y - zToR e = zToR fk := by dsimp [y]; rw [zToR_add]; abel
        exact hchar.2.2 y fk hedge_yf ⟨hyf ▸ hfk_Y, he_fk⟩
    · exact hv0 hv

private def treeOneCoordAIrr {d : ℕ} {ξ₀ : RVec d} {Y : Set (RVec d)} (hY : IsGoodCone ξ₀ Y)
    (e : ZLat d) (he_l1 : l1NormZ e = 1) (he_Y : zToR e ∈ Y)
    (k : Fin d) (hξ_k : ξ₀ k = 0)
    (hek_plus : zToR (e + stdLatBasis k) ∈ Y)
    (hek_minus : zToR (e - stdLatBasis k) ∈ Y) : AIrr Y := by
  classical
  let ek := stdLatBasis k
  let vk := e + ek
  let y := e + e
  let C₁ := addVertexEdgeCluster (singletonOriginCluster d) 0 e
    (Finset.mem_singleton_self 0) (by simpa using nn_sub_right 0 e he_l1)
  let C₂ := addVertexEdgeCluster C₁ e vk
    (Finset.mem_insert_self e _) (nn_sub_right e ek (l1NormZ_stdLatBasis k))
  let C₃ := addVertexEdgeCluster C₂ e y
    (Finset.mem_insert_of_mem (Finset.mem_insert_self e _)) (nn_sub_right e e he_l1)
  have hverts : C₃.verts = {y, vk, e, 0} := rfl
  have hy_Y : zToR y ∈ Y := by dsimp [y]; rw [zToR_add]; exact hY.add_mem _ he_Y _ he_Y
  have hek_notY : zToR ek ∉ Y ∧ -zToR ek ∉ Y := by
    have hdot0 : dotR ξ₀ (zToR ek) = 0 := by dsimp [ek]; rw [dotR_stdLatBasis, hξ_k]
    refine ⟨fun h => (lt_irrefl (0 : ℝ)) (hdot0 ▸ hY.dot_pos _ h), fun h => ?_⟩
    have hneg0 : dotR ξ₀ (-zToR ek) = 0 := by rw [dotR_neg_right, hdot0, neg_zero]
    exact (lt_irrefl (0 : ℝ)) (hneg0 ▸ hY.dot_pos _ h)
  have hvk_ne_e : vk ≠ e := by
    intro h
    have hc := congrFun h k
    dsimp [vk, ek, stdLatBasis] at hc
    simp at hc
  refine mkAIrr hY C₃ y
    (by rw [hverts]; simp)
    (by rw [hverts]; simp)
    hy_Y
    (fun u hu => ?_)
    (fun v hv hv0 hvy hcone => ?_)
  · rw [hverts] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu
    · rw [hu]; exact ⟨Or.inr hy_Y, Or.inl rfl⟩
    · rw [hu]; refine ⟨Or.inr hek_plus, Or.inr ?_⟩
      have : zToR y - zToR vk = zToR (e - ek) := by
        dsimp [y, vk]; rw [zToR_add, zToR_add, zToR_sub]; abel
      rw [this]; exact hek_minus
    · rw [hu]; refine ⟨Or.inr he_Y, Or.inr ?_⟩
      have : zToR y - zToR e = zToR e := by dsimp [y]; rw [zToR_add]; abel
      rw [this]; exact he_Y
    · rw [hu]; exact ⟨Or.inl rfl, Or.inr (by simpa [zToR_zero] using hy_Y)⟩
  · have hchar := (isYConePoint_iff_verts_and_edges hY C₃ v).mp hcone
    rw [hverts] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv | hv
    · exact hvy hv
    · rw [hv] at hchar
      have he_mem : e ∈ C₃.verts := by rw [hverts]; simp
      rcases hchar.2.1 e he_mem hvk_ne_e.symm with h1 | h2
      · have : zToR e - zToR vk = -zToR ek := by dsimp [vk]; rw [zToR_add]; abel
        exact hek_notY.2 (this ▸ h1)
      · have : zToR vk - zToR e = zToR ek := by dsimp [vk]; rw [zToR_add]; abel
        exact hek_notY.1 (this ▸ h2)
    · rw [hv] at hchar
      have hvk_mem : vk ∈ C₃.verts := by rw [hverts]; simp
      rcases hchar.2.1 vk hvk_mem hvk_ne_e with h1 | h2
      · have : zToR vk - zToR e = zToR ek := by dsimp [vk]; rw [zToR_add]; abel
        exact hek_notY.1 (this ▸ h1)
      · have : zToR e - zToR vk = -zToR ek := by dsimp [vk]; rw [zToR_add]; abel
        exact hek_notY.2 (this ▸ h2)
    · exact hv0 hv

set_option maxHeartbeats 1600000 in
/-- **Proposition 3.4 (`oz:renewal`, Uniform fixed-cone Ornstein–Zernike renewal representation).** -/
theorem prop_3_4_uniform_renewal {d : ℕ} (hd : 2 ≤ d) (ext : ExternalIsingInputs d)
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
        -- (i) Renewal factorization with uniform exponential error bound
        (∀ x : ZLat d,
          Real.exp (dotR t_u (zToR x)) * G_inf d u x
            = (∑' M : ℕ, convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x) + E u x ∧
          0 ≤ E u x ∧ E u x ≤ C_star * Real.exp (-c_star * l2NormR (zToR x))) ∧
        -- (ii) Uniform exponential tails
        (∀ y : ZLat d,
          max (max (ρL u y) (ρR u y)) (p u y) ≤ C_star * Real.exp (-ν_star * l2NormR (zToR y))) ∧
        -- (iii) Nondegeneracy, directed mean, and uniform positive definite covariance
        q₀ ≤ (∑' y : ZLat d, ρL u y) ∧
        1 ≤ (∑' y : ZLat d, ρR u y) ∧
        m₁ ≤ dotR t_u (meanZ (p u)) ∧
        m₀ ≤ l2NormR (meanZ (p u)) ∧
        (∀ v : RVec d, c_curv * (l2NormR v) ^ 2 ≤ covQuadZ (p u) v) := by
  classical
  let β_min : ℝ := u₀.1 / 2
  let β_max : ℝ := 3 * u₀.1 / 2
  let h_min : ℝ := u₀.2 / 2
  let h_max : ℝ := 3 * u₀.2 / 2
  let Q : Set (ℝ × ℝ) := {u | β_min ≤ u.1 ∧ u.1 ≤ β_max ∧ h_min ≤ u.2 ∧ u.2 ≤ h_max}
  have hu₀_nz : u₀ ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain hu₀
  have hβ0 : 0 < β_min := by dsimp [β_min]; linarith [hu₀.1]
  have hβ : β_min ≤ β_max := by dsimp [β_min, β_max]; linarith [hu₀.1]
  have hh0 : 0 < h_min := by dsimp [h_min]; linarith [hu₀.2]
  have hh : h_min ≤ h_max := by dsimp [h_min, h_max]; linarith [hu₀.2]
  obtain ⟨δ₁, c_Q, C_Q, κ, η₀, C₃, c₃, i_max, e,
    hδ₁_pos, hc_Q, hC_Q, hκ_pos, hη₀_pos, hC₃_pos, hc₃_pos,
    he_cases, he_l1, he_dot, hξ_imax_pos, _hi_max_all,
    he_in_Y, hf_in_Y, hz_in_Y, hI₁_props⟩ := step1_uniform_mass_gap hd ext hu₀ hξ₀
  let Y : Set (RVec d) := coneY d u₀ ξ₀ κ
  have hu0_ball := hI₁_props u₀ (by simp [paramDist, hδ₁_pos.le])
  have htau_u0_low : ∀ x : RVec d, c_Q * l2NormR x ≤ tau d u₀ x := fun x => (hu0_ball.2.2.1 x).1
  have hY : IsGoodCone ξ₀ Y := isGoodCone_coneY ext hu₀_nz ξ₀ hκ_pos hc_Q htau_u0_low
  have hY_props := coneY_props ext hu₀_nz ξ₀ hκ_pos hc_Q htau_u0_low
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h; rw [h] at hξ_imax_pos; simp at hξ_imax_pos
  obtain ⟨_L_comp, _, hq_props, hG_hasSum, _⟩ :=
    lemma_3_2_cluster_comparison hd ext hβ0 hβ hh0 hh
  obtain ⟨L₀, c_H2, b₀, hL₀_ge1, hc_H2_pos, hb₀_pos, hb₀_lt1, hH2_Q, hratio_Q⟩ :=
    section2_4_forgetting_and_bounded_ratio hd ext hβ0 hβ hh0 hh hξ₀_ne hY
      (mul_pos hκ_pos hc_Q) (fun y hy => (hY_props.2.1 y hy).2.1.le)
  have hε₀_pos : 0 < b₀ ^ 2 := sq_pos_of_pos hb₀_pos
  have hε₀_lt1 : b₀ ^ 2 < 1 := by nlinarith
  obtain ⟨C₈, c₈, hC₈_pos, hc₈_pos, hexpl⟩ :=
    leftward_exploration_bound hL₀_ge1 hc_H2_pos hε₀_pos hε₀_lt1
  -- Define constants independent of u
  let q₀ : ℝ := Real.exp (-2 * (2 * (d : ℝ) * β_max + h_max))
  have hq₀_pos : 0 < q₀ := Real.exp_pos _
  have hq₀_le1 : q₀ ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hβm_nn : 0 ≤ β_max := (hβ0.trans_le hβ).le
    have hhm_nn : 0 ≤ h_max := (hh0.trans_le hh).le
    nlinarith
  let ν_star : ℝ := min c₃ (c₈ * η₀)
  have hν_star_pos : 0 < ν_star := lt_min hc₃_pos (mul_pos hc₈_pos hη₀_pos)
  let c_star : ℝ := ν_star
  let C_raw : ℝ := C₃ + C₈ * Real.exp (2 * c₈)
  have hC_raw_pos : 0 < C_raw := by dsimp [C_raw]; positivity
  let C_star : ℝ := max 1 ((C_raw + C₃ + 1) / q₀)
  have hC_star_pos : 0 < C_star := lt_of_lt_of_le one_pos (le_max_left _ _)
  let m₁ : ℝ := (1 / 2 : ℝ) * κ * c_Q
  have hm₁_pos : 0 < m₁ := by dsimp [m₁]; positivity
  let m₀ : ℝ := m₁ / (l2NormR ξ₀ + 1)
  have hm₀_pos : 0 < m₀ := div_pos hm₁_pos (by linarith [l2NormR_nonneg ξ₀])
  -- Construct fixed d + 1 irreducible pieces γ_0, γ_alt r ∈ AIrr Y for positive covariance
  let fSigned : Fin d → ZLat d := fun i =>
    if 0 ≤ ξ₀ i then stdLatBasis i else -stdLatBasis i
  have hfSigned_l1 : ∀ i : Fin d, l1NormZ (fSigned i) = 1 := by
    intro i; dsimp [fSigned]; split_ifs
    · exact l1NormZ_stdLatBasis i
    · have : l1NormZ (-stdLatBasis i) = l1NormZ (stdLatBasis i) := by unfold l1NormZ; simp
      rw [this]; exact l1NormZ_stdLatBasis i
  have he_ne_fSigned : ∀ k : Fin d, k ≠ i_max → e ≠ fSigned k := by
    intro k hk h
    have he_k : e k = 0 := by
      rcases he_cases with he1 | he2
      · rw [he1]; simp [stdLatBasis, hk]
      · rw [he2]; simp [stdLatBasis, hk]
    have hf_k : fSigned k k ≠ 0 := by
      dsimp [fSigned, stdLatBasis]; split_ifs <;> simp
    exact hf_k (he_k ▸ (congrFun h k).symm)
  let γ_0 : AIrr Y := singleEdgeAIrr hY e he_l1 he_in_Y
  let k_other : Fin d :=
    if (⟨0, by omega⟩ : Fin d) = i_max then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hk_other_ne : k_other ≠ i_max := by
    dsimp [k_other]
    split_ifs with h0
    · rw [← h0]; intro h1; have := congrArg Fin.val h1; simp at this
    · exact h0
  let γ_imax : AIrr Y :=
    if hex : ∃ k : Fin d, k ≠ i_max ∧ ξ₀ k ≠ 0 then
      squareTwoCoordsAIrr hY e (fSigned hex.choose) he_l1 (hfSigned_l1 hex.choose)
        (he_ne_fSigned hex.choose hex.choose_spec.1) he_in_Y
        (hf_in_Y hex.choose hex.choose_spec.2)
    else
      have hk_zero : ξ₀ k_other = 0 := by
        by_contra hnz; exact hex ⟨k_other, hk_other_ne, hnz⟩
      treeOneCoordAIrr hY e he_l1 he_in_Y k_other hk_zero
        (hz_in_Y k_other hk_zero).1 (hz_in_Y k_other hk_zero).2
  let γ_alt : Fin d → AIrr Y := fun r =>
    if hr : r = i_max then
      γ_imax
    else if hzr : ξ₀ r ≠ 0 then
      singleEdgeAIrr hY (fSigned r) (hfSigned_l1 r) (hf_in_Y r hzr)
    else
      have hzr0 : ξ₀ r = 0 := not_not.mp hzr
      pathZeroCoordAIrr hY e he_l1 he_in_Y r hzr0 (hz_in_Y r hzr0).1
  let pieceLB : AIrr Y → ℝ := fun γ =>
    a_cluster d β_min γ.C γ.y * (b₀ ^ 2 * q₀ ^ γ.C.verts.card)
  have hpieceLB_pos : ∀ γ : AIrr Y, 0 < pieceLB γ := fun γ =>
    mul_pos (a_cluster_pos hβ0 γ.C γ.zero_mem γ.y_mem)
      (mul_pos hε₀_pos (pow_pos hq₀_pos _))
  let lbSet : Finset ℝ :=
    insert (pieceLB γ_0) ((Finset.univ : Finset (Fin d)).image (fun r => pieceLB (γ_alt r)))
  obtain ⟨ε_star, hε_mem, hε_min⟩ :=
    lbSet.exists_min_image id (Finset.insert_nonempty _ _)
  have hε_star_pos : 0 < ε_star := by
    rcases Finset.mem_insert.mp hε_mem with rfl | hmem
    · exact hpieceLB_pos γ_0
    · rcases Finset.mem_image.mp hmem with ⟨r, _, rfl⟩
      exact hpieceLB_pos (γ_alt r)
  let c_curv : ℝ := ε_star ^ 2 / (12 * (d : ℝ) ^ 2)
  have hc_curv_pos : 0 < c_curv := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [c_curv]; positivity
  -- Define measures ρL, ρR, p, and error E
  let ρL : (ℝ × ℝ) → ZLat d → ℝ := fun u =>
    pushZ (weightLeft d u (rescaledBoundaryPt d u ξ₀) (Y := Y)) dispLeft
  let ρR : (ℝ × ℝ) → ZLat d → ℝ := fun u =>
    pushZ (weightRight d u (rescaledBoundaryPt d u ξ₀) (Y := Y)) dispRight
  let p : (ℝ × ℝ) → ZLat d → ℝ := fun u =>
    pushZ (weightMid d u (rescaledBoundaryPt d u ξ₀) (Y := Y)) dispMid
  let E : (ℝ × ℝ) → ZLat d → ℝ := fun u x =>
    let t_u := rescaledBoundaryPt d u ξ₀
    Real.exp (dotR t_u (zToR x)) *
      (∑' C : SpatialCluster d, if decompCount Y C x = 0 then w_cluster d u C x else 0) +
    (∑' cfg : ValidFullConfig Y,
      if dispFull cfg = x ∧ (∀ c < cfg.I.length, ¬ isCutInList cfg.I c) then
        weightFull d u t_u cfg
      else 0)
  refine ⟨δ₁, c_star, ν_star, C_star, q₀, m₀, m₁, c_curv, ρL, ρR, p, E,
    hδ₁_pos, hν_star_pos, hν_star_pos, hC_star_pos,
    hq₀_pos, hm₀_pos, hm₁_pos, hc_curv_pos,
    fun u hu => (hI₁_props u hu).2.1, ?_⟩
  intro u huI
  rcases hI₁_props u huI with
    ⟨huQ, hu_pos, htau_u_bounds, htau_u_cont, htu_front, htu_polar, hlam_ge, htu_norm, hgap_u⟩
  have hu_nz : u ∈ nonzeroFieldDomain := posFieldDomain_subset_nonzeroFieldDomain hu_pos
  let t_u : RVec d := rescaledBoundaryPt d u ξ₀
  have hq_u_pos : ∀ S : Finset (ZLat d), 0 < q_inf d u S := fun S => (hq_props S u huQ).2.1
  have hq_u_trans : ∀ (S : Finset (ZLat d)) (x : ZLat d), q_inf d u (S.image (· + x)) = q_inf d u S :=
    fun S x => (hq_props S u huQ).2.2 x
  have hH2_u := hH2_Q u huQ
  have hratio_u : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ h h' : Hist Y, b₀ ^ 2 * phiTrans d u S_piece h ≤ phiTrans d u S_piece h' :=
    fun S h0 hS h h' => (hratio_Q u huQ S h0 hS h).2.2 h'
  have hdelta_u := fun S_piece h0S hS_cone =>
    deltaStep_props (Y := Y) hq_u_pos hH2_u hratio_u S_piece h0S hS_cone
  have hdelta_nn : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)) (m : ℕ),
        0 ≤ deltaStep d u S_piece bL L_pref m :=
    fun S h0 hS bL Lp m => ((hdelta_u S h0 hS).1 bL Lp).1 m
  have htele_step : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL : BLIrr Y) (L_pref : List (AIrr Y)),
        (∑ m ∈ Finset.range (L_pref.length + 2), deltaStep d u S_piece bL L_pref m) =
          phiTrans d u S_piece ((Hist.base bL).appendList L_pref) :=
    fun S h0 hS bL Lp => ((hdelta_u S h0 hS).1 bL Lp).2
  have hloc_step : ∀ (S_piece : Finset (ZLat d)),
      (0 : ZLat d) ∈ S_piece → (∀ y ∈ S_piece, y = 0 ∨ zToR y ∈ Y) →
      ∀ (bL₁ bL₂ : BLIrr Y) (L_pre L_loc : List (AIrr Y)) (m : ℕ),
        m ≤ L_loc.length →
          deltaStep d u S_piece bL₁ (L_pre ++ L_loc) m =
          deltaStep d u S_piece bL₂ L_loc m :=
    fun S h0 hS => (hdelta_u S h0 hS).2.1
  have hemptyBR_deg := (hdelta_u (emptyBR Y).C.verts (emptyBR Y).zero_mem (emptyBR Y).verts_right).2.2.2
  rcases weights_nonneg hu_pos.1.le t_u hq_u_pos hdelta_nn with
    ⟨hwF_nn, hwL_nn, hwM_nn, hwR_nn⟩
  have hβ_u : 0 ≤ u.1 ∧ u.1 ≤ β_max := ⟨hu_pos.1.le, huQ.2.1⟩
  have hh_u : 0 ≤ u.2 ∧ u.2 ≤ h_max := ⟨hu_pos.2.le, huQ.2.2.2⟩
  have hq0_bound : q₀ ≤ q_inf d u {(0 : ZLat d)} ∧ q_inf d u {(0 : ZLat d)} ≤ 1 :=
    q_inf_singleton_zero_ge hβ_u hh_u (hq_props {(0 : ZLat d)} u huQ).1
  -- Nonnegativity of ρL u, ρR u, p u
  have hmeasures_nn : ∀ y : ZLat d, 0 ≤ ρL u y ∧ 0 ≤ ρR u y ∧ 0 ≤ p u y := fun y =>
    ⟨tsum_nonneg fun b => by split_ifs <;> [exact hwL_nn b; exact le_rfl],
     tsum_nonneg fun b => by split_ifs <;> [exact hwR_nn b; exact le_rfl],
     tsum_nonneg fun b => by split_ifs <;> [exact hwM_nn b; exact le_rfl]⟩
  -- Fiberwise summability & Uniform exponential tails eq. (3.13)
  have hemb_props := emb_disp_and_weight t_u (Y := Y) hq_u_pos (fun bL Lp => (hemptyBR_deg bL Lp).1)
  have hfiber_tails :
      ∀ y : ZLat d,
        Summable (fun b : CutFreeLeft Y => if dispLeft b = y then weightLeft d u t_u b else 0) ∧
        Summable (fun b : CutFreeRight Y => if dispRight b = y then weightRight d u t_u b else 0) ∧
        Summable (fun b : CutFreeMid Y => if dispMid b = y then weightMid d u t_u b else 0) ∧
        ρL u y ≤ (C_raw / q₀) * Real.exp (-ν_star * l2NormR (zToR y)) ∧
        ρR u y ≤ (C_raw / q₀) * Real.exp (-ν_star * l2NormR (zToR y)) ∧
        p u y ≤ (C_raw / q₀) * Real.exp (-ν_star * l2NormR (zToR y)) := by
    intro y
    -- (1) Left blocks: p_cut = 0, r_drop = 1
    rcases validFull_nocut_fiber_bound hY hu_pos.1.le t_u hq_u_pos hq_u_trans
        hc₈_pos hC₈_pos hη₀_pos hC₃_pos hH2_u hratio_u hexpl y
        (hG_hasSum u huQ y).1 (hgap_u y).1 (hgap_u y).2 0 1 (by omega) (Or.inr rfl)
      with ⟨hsum_L_amb, htsum_L_amb⟩
    rcases summable_and_tsum_le_of_injective
        (f := fun b : CutFreeLeft Y => if dispLeft b = y then weightLeft d u t_u b else 0)
        (@embLeft d Y) embLeft_inj
        (fun b => by split_ifs <;> [exact hwL_nn b; exact le_rfl])
        (fun cfg => by split_ifs <;> [exact hwF_nn cfg; exact le_rfl])
        (fun b => by
          rcases hemb_props.1 b with ⟨hd, hw, hnc⟩
          by_cases hdy : dispLeft b = y
          · have hp_true : dispFull (embLeft b) = y ∧
                0 ≤ (embLeft b).L.length + 1 - 1 ∧
                (1 = 1 → (embLeft b).bR = emptyBR Y) ∧
                (∀ c, 0 ≤ c → c < (embLeft b).L.length + 1 - 1 → ¬ isCutInList (embLeft b).I c) :=
              ⟨hd.trans hdy, Nat.zero_le _, fun _ => rfl, fun c _ hc => hnc c (by simpa [embLeft] using hc)⟩
            rw [ite_eq_left_iff.mpr (fun h => (h hdy).elim),
              ite_eq_left_iff.mpr (fun h => (h hp_true).elim), hw]
          · rw [ite_eq_right_iff.mpr (fun h => (hdy h).elim)]
            split_ifs <;> [exact hwF_nn _; exact le_rfl])
        hsum_L_amb with ⟨hsum_L, hle_L⟩
    -- (2) Right blocks: p_cut = 1, r_drop = 0
    rcases validFull_nocut_fiber_bound hY hu_pos.1.le t_u hq_u_pos hq_u_trans
        hc₈_pos hC₈_pos hη₀_pos hC₃_pos hH2_u hratio_u hexpl y
        (hG_hasSum u huQ y).1 (hgap_u y).1 (hgap_u y).2 1 0 le_rfl (Or.inl rfl)
      with ⟨hsum_R_amb, htsum_R_amb⟩
    rcases summable_and_tsum_le_of_injective
        (f := fun b : CutFreeRight Y => q_inf d u {(0 : ZLat d)} * (if dispRight b = y then weightRight d u t_u b else 0))
        (@embRight d Y) embRight_inj
        (fun b => by
          change 0 ≤ q_inf d u {(0 : ZLat d)} * (if dispRight b = y then weightRight d u t_u b else 0)
          exact mul_nonneg (hq_u_pos _).le (by split_ifs <;> [exact hwR_nn b; exact le_rfl]))
        (fun cfg => by dsimp only; split_ifs; all_goals first | exact hwF_nn cfg | exact le_rfl)
        (fun b => by
          rcases hemb_props.2.2 b with ⟨hd, hw, hnc⟩
          by_cases hdy : dispRight b = y
          · have hp_true : dispFull (embRight b) = y ∧
                1 ≤ (embRight b).L.length + 1 - 0 ∧
                (0 = 1 → (embRight b).bR = emptyBR Y) ∧
                (∀ c, 1 ≤ c → c < (embRight b).L.length + 1 - 0 → ¬ isCutInList (embRight b).I c) :=
              ⟨hd.trans hdy, by dsimp [embRight]; omega, fun h => by omega,
                fun c hc1 hc => hnc c hc1 (by simpa [embRight] using hc)⟩
            rw [ite_eq_left_iff.mpr (fun h => (h hdy).elim),
              ite_eq_left_iff.mpr (fun h => (h hp_true).elim), hw]
          · rw [ite_eq_right_iff.mpr (fun h => (hdy h).elim), mul_zero]
            split_ifs; all_goals first | exact hwF_nn _ | exact le_rfl)
        hsum_R_amb with ⟨hsum_R_q, hle_R_q⟩
    have hsum_R : Summable (fun b : CutFreeRight Y =>
        if dispRight b = y then weightRight d u t_u b else 0) := by
      have h1 := hsum_R_q.mul_left (q_inf d u {(0 : ZLat d)})⁻¹
      refine h1.congr fun b => ?_
      rw [← mul_assoc, inv_mul_cancel₀ (hq_u_pos _).ne', one_mul]
    -- (3) Mid blocks: p_cut = 1, r_drop = 1
    rcases validFull_nocut_fiber_bound hY hu_pos.1.le t_u hq_u_pos hq_u_trans
        hc₈_pos hC₈_pos hη₀_pos hC₃_pos hH2_u hratio_u hexpl y
        (hG_hasSum u huQ y).1 (hgap_u y).1 (hgap_u y).2 1 1 le_rfl (Or.inr rfl)
      with ⟨hsum_M_amb, htsum_M_amb⟩
    rcases summable_and_tsum_le_of_injective
        (f := fun b : CutFreeMid Y => q_inf d u {(0 : ZLat d)} * (if dispMid b = y then weightMid d u t_u b else 0))
        (@embMid d Y) embMid_inj
        (fun b => by
          change 0 ≤ q_inf d u {(0 : ZLat d)} * (if dispMid b = y then weightMid d u t_u b else 0)
          exact mul_nonneg (hq_u_pos _).le (by split_ifs <;> [exact hwM_nn b; exact le_rfl]))
        (fun cfg => by split_ifs <;> [exact hwF_nn cfg; exact le_rfl])
        (fun b => by
          rcases hemb_props.2.1 b with ⟨hd, hw, hLpos, hnc⟩
          by_cases hdy : dispMid b = y
          · have hp_true : dispFull (embMid b) = y ∧
                1 ≤ (embMid b).L.length + 1 - 1 ∧
                (1 = 1 → (embMid b).bR = emptyBR Y) ∧
                (∀ c, 1 ≤ c → c < (embMid b).L.length + 1 - 1 → ¬ isCutInList (embMid b).I c) :=
              ⟨hd.trans hdy, by simpa [embMid] using hLpos, fun _ => rfl,
                fun c hc1 hc => hnc c hc1 (by simpa [embMid] using hc)⟩
            rw [ite_eq_left_iff.mpr (fun h => (h hdy).elim),
              ite_eq_left_iff.mpr (fun h => (h hp_true).elim), hw]
          · rw [ite_eq_right_iff.mpr (fun h => (hdy h).elim), mul_zero]
            split_ifs <;> [exact hwF_nn _; exact le_rfl])
        hsum_M_amb with ⟨hsum_M_q, hle_M_q⟩
    have hsum_M : Summable (fun b : CutFreeMid Y =>
        if dispMid b = y then weightMid d u t_u b else 0) := by
      have h1 := hsum_M_q.mul_left (q_inf d u {(0 : ZLat d)})⁻¹
      refine h1.congr fun b => ?_
      rw [← mul_assoc, inv_mul_cancel₀ (hq_u_pos _).ne', one_mul]
    have hL_bound : ρL u y ≤ (C_raw / q₀) * Real.exp (-ν_star * l2NormR (zToR y)) := by
      have h1 : ρL u y ≤ C_raw * Real.exp (-ν_star * l2NormR (zToR y)) := hle_L.trans htsum_L_amb
      have h2 : C_raw ≤ C_raw / q₀ := le_div_self hC_raw_pos.le hq₀_pos hq₀_le1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
    have hR_bound : ρR u y ≤ (C_raw / q₀) * Real.exp (-ν_star * l2NormR (zToR y)) := by
      rw [tsum_mul_left] at hle_R_q
      have h1 : q₀ * ρR u y ≤ C_raw * Real.exp (-ν_star * l2NormR (zToR y)) :=
        (mul_le_mul_of_nonneg_right hq0_bound.1 (hmeasures_nn y).2.1).trans
          (hle_R_q.trans htsum_R_amb)
      rwa [mul_comm q₀, ← le_div_iff₀ hq₀_pos, mul_div_right_comm] at h1
    have hM_bound : p u y ≤ (C_raw / q₀) * Real.exp (-ν_star * l2NormR (zToR y)) := by
      rw [tsum_mul_left] at hle_M_q
      have h1 : q₀ * p u y ≤ C_raw * Real.exp (-ν_star * l2NormR (zToR y)) :=
        (mul_le_mul_of_nonneg_right hq0_bound.1 (hmeasures_nn y).2.2).trans
          (hle_M_q.trans htsum_M_amb)
      rwa [mul_comm q₀, ← le_div_iff₀ hq₀_pos, mul_div_right_comm] at h1
    exact ⟨hsum_L, hsum_R, hsum_M, hL_bound, hR_bound, hM_bound⟩
  have hC_raw_le_C_star : C_raw / q₀ ≤ C_star := by
    refine (div_le_div_of_nonneg_right (by linarith) hq₀_pos.le).trans (le_max_right _ _)
  have htails_ii : ∀ y : ZLat d,
      max (max (ρL u y) (ρR u y)) (p u y) ≤ C_star * Real.exp (-ν_star * l2NormR (zToR y)) := by
    intro y
    rcases hfiber_tails y with ⟨_, _, _, hL, hR, hM⟩
    have hdom : (C_raw / q₀) * Real.exp (-ν_star * l2NormR (zToR y)) ≤
        C_star * Real.exp (-ν_star * l2NormR (zToR y)) :=
      mul_le_mul_of_nonneg_right hC_raw_le_C_star (Real.exp_pos _).le
    exact max_le (max_le (hL.trans hdom) (hR.trans hdom)) (hM.trans hdom)
  -- Global summability of weightLeft, weightRight, weightMid (and ρL u, ρR u, p u)
  have hexp_nu_sum : Summable (fun y : ZLat d => C_star * Real.exp (-ν_star * l2NormR (zToR y))) :=
    (summable_exp_neg_l2NormR hν_star_pos).mul_left C_star
  have hρL_sum : Summable (ρL u) :=
    Summable.of_nonneg_of_le (fun y => (hmeasures_nn y).1)
      (fun y => (le_trans (le_max_left _ _) (le_max_left _ _)).trans (htails_ii y)) hexp_nu_sum
  have hρR_sum : Summable (ρR u) :=
    Summable.of_nonneg_of_le (fun y => (hmeasures_nn y).2.1)
      (fun y => (le_trans (le_max_right _ _) (le_max_left _ _)).trans (htails_ii y)) hexp_nu_sum
  have hp_sum : Summable (p u) :=
    Summable.of_nonneg_of_le (fun y => (hmeasures_nn y).2.2)
      (fun y => (le_max_right _ _).trans (htails_ii y)) hexp_nu_sum
  have hwL_sum : Summable (weightLeft d u t_u (Y := Y)) :=
    summable_of_pushZ_summable hwL_nn dispLeft (fun y => (hfiber_tails y).1) hρL_sum
  have hwR_sum : Summable (weightRight d u t_u (Y := Y)) :=
    summable_of_pushZ_summable hwR_nn dispRight (fun y => (hfiber_tails y).2.1) hρR_sum
  have hwM_sum : Summable (weightMid d u t_u (Y := Y)) :=
    summable_of_pushZ_summable hwM_nn dispMid (fun y => (hfiber_tails y).2.2.1) hp_sum
  -- Renewal factorization eq. (3.12) and exponential error bound on E u x
  have hrenewal_ext : ∀ x : ZLat d,
      Summable (fun M : ℕ => convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x) ∧
      (Real.exp (dotR t_u (zToR x)) * G_inf d u x
        = (∑' M : ℕ, convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x) + E u x ∧
       0 ≤ E u x ∧ E u x ≤ C_star * Real.exp (-c_star * l2NormR (zToR x))) := by
    intro x
    have hwC_nn : ∀ C : SpatialCluster d, 0 ≤ w_cluster d u C x :=
      fun C => w_cluster_nonneg hu_pos.1.le (hq_u_pos C.verts).le x
    have hwC_sum : Summable (fun C : SpatialCluster d => w_cluster d u C x) :=
      (hG_hasSum u huQ x).1.summable
    have hC0_sum : Summable (fun C : SpatialCluster d =>
        if decompCount Y C x = 0 then w_cluster d u C x else 0) :=
      summable_ite_of_nonneg hwC_nn hwC_sum _
    have hC1_sum : Summable (fun C : SpatialCluster d =>
        if 1 ≤ decompCount Y C x then w_cluster d u C x else 0) :=
      summable_ite_of_nonneg hwC_nn hwC_sum _
    have hG_split : G_inf d u x =
        (∑' C : SpatialCluster d, if decompCount Y C x = 0 then w_cluster d u C x else 0) +
        (∑' C : SpatialCluster d, if 1 ≤ decompCount Y C x then w_cluster d u C x else 0) := by
      rw [← (hG_hasSum u huQ x).1.tsum_eq, ← Summable.tsum_add hC0_sum hC1_sum]
      refine tsum_congr fun C => ?_
      by_cases h0 : decompCount Y C x = 0
      · have hnot1 : ¬ (1 ≤ decompCount Y C x) := by omega
        rw [ite_true h0, ite_false hnot1, add_zero]
      · have h1 : 1 ≤ decompCount Y C x := by omega
        rw [ite_false h0, ite_true h1, zero_add]
    rcases validFull_fiber_summable_and_tsum hY hu_pos.1.le t_u hq_u_pos hq_u_trans
        hdelta_nn htele_step x hwC_sum with ⟨hcfg_x_sum, hcfg_x_tsum⟩
    let f_cut : ValidFullConfig Y → ℝ := fun cfg =>
      if dispFull cfg = x ∧ (∃ c < cfg.I.length, isCutInList cfg.I c) then
        weightFull d u t_u cfg else 0
    let f_nocut : ValidFullConfig Y → ℝ := fun cfg =>
      if dispFull cfg = x ∧ (∀ c < cfg.I.length, ¬ isCutInList cfg.I c) then
        weightFull d u t_u cfg else 0
    have hf_cut_sum : Summable f_cut :=
      Summable.of_nonneg_of_le
        (fun cfg => by dsimp [f_cut]; split_ifs <;> [exact hwF_nn cfg; exact le_rfl])
        (fun cfg => by
          dsimp [f_cut]
          by_cases h : dispFull cfg = x ∧ (∃ c < cfg.I.length, isCutInList cfg.I c)
          · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
              ite_eq_left_iff.mpr (fun hn => (hn h.1).elim)]
          · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim)]
            split_ifs <;> [exact hwF_nn cfg; exact le_rfl])
        hcfg_x_sum
    have hf_nocut_sum : Summable f_nocut :=
      Summable.of_nonneg_of_le
        (fun cfg => by dsimp [f_nocut]; split_ifs <;> [exact hwF_nn cfg; exact le_rfl])
        (fun cfg => by
          dsimp [f_nocut]
          by_cases h : dispFull cfg = x ∧ (∀ c < cfg.I.length, ¬ isCutInList cfg.I c)
          · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
              ite_eq_left_iff.mpr (fun hn => (hn h.1).elim)]
          · rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim)]
            split_ifs <;> [exact hwF_nn cfg; exact le_rfl])
        hcfg_x_sum
    have hcfg_split :
        (∑' cfg : ValidFullConfig Y, if dispFull cfg = x then weightFull d u t_u cfg else 0) =
          (∑' cfg : ValidFullConfig Y, f_cut cfg) + (∑' cfg : ValidFullConfig Y, f_nocut cfg) := by
      rw [← Summable.tsum_add hf_cut_sum hf_nocut_sum]
      refine tsum_congr fun cfg => ?_
      dsimp [f_cut, f_nocut]
      by_cases hd : dispFull cfg = x
      · by_cases hex : ∃ c < cfg.I.length, isCutInList cfg.I c
        · have hnot : ¬ (∀ c < cfg.I.length, ¬ isCutInList cfg.I c) := by
            rcases hex with ⟨c, hc, hcut⟩; exact fun hall => hall c hc hcut
          rw [ite_eq_left_iff.mpr (fun h => (h hd).elim),
            ite_eq_left_iff.mpr (fun h => (h ⟨hd, hex⟩).elim),
            ite_eq_right_iff.mpr (fun h => (hnot h.2).elim), add_zero]
        · have hall : ∀ c < cfg.I.length, ¬ isCutInList cfg.I c := by
            intro c hc hcut; exact hex ⟨c, hc, hcut⟩
          rw [ite_eq_left_iff.mpr (fun h => (h hd).elim),
            ite_eq_right_iff.mpr (fun h => (hex h.2).elim),
            ite_eq_left_iff.mpr (fun h => (h ⟨hd, hall⟩).elim), zero_add]
      · rw [ite_eq_right_iff.mpr (fun h => (hd h).elim),
          ite_eq_right_iff.mpr (fun h => (hd h.1).elim),
          ite_eq_right_iff.mpr (fun h => (hd h.1).elim), add_zero]
    -- Factor f_cut via fullCutDecompEquiv + convZ_pushZ_eq + iterConvZ_pushZ_eq
    rcases summable_and_tsum_eq_of_injective
        (Subtype.val : {cfg : ValidFullConfig Y // ∃ c < cfg.I.length, isCutInList cfg.I c} →
          ValidFullConfig Y)
        Subtype.val_injective
        (fun cfg => by dsimp [f_cut]; split_ifs <;> [exact hwF_nn cfg; exact le_rfl])
        hf_cut_sum
        (fun cfg hnot => by
          dsimp [f_cut]; exact ite_eq_right_iff.mpr fun h => (hnot ⟨⟨cfg, h.2⟩, rfl⟩).elim)
      with ⟨hsub_cut_sum, hsub_cut_tsum⟩
    let g_tup : (Σ M : ℕ, (CutFreeLeft Y × CutFreeRight Y) × (Fin M → CutFreeMid Y)) → ℝ :=
      fun q =>
        if (dispLeft q.2.1.1 + dispRight q.2.1.2) + (∑ j : Fin q.1, dispMid (q.2.2 j)) = x then
          (weightLeft d u t_u q.2.1.1 * weightRight d u t_u q.2.1.2) *
            (∏ j : Fin q.1, weightMid d u t_u (q.2.2 j))
        else 0
    have hg_tup_nn : ∀ q, 0 ≤ g_tup q := fun q => by
      dsimp [g_tup]
      split_ifs
      · exact mul_nonneg (mul_nonneg (hwL_nn _) (hwR_nn _))
          (Finset.prod_nonneg fun j _ => hwM_nn _)
      · exact le_rfl
    have hg_tup_eq : (fun q => f_cut ((fullCutDecompEquiv Y).symm q).1) = g_tup := by
      funext q
      rcases fullCutDecompEquiv_disp_and_weight (u := u) (t := t_u) hloc_step q with ⟨hd_q, hw_q⟩
      let sub := (fullCutDecompEquiv Y).symm q
      dsimp [f_cut, g_tup]
      by_cases hdx : (dispLeft q.2.1.1 + dispRight q.2.1.2) + (∑ j : Fin q.1, dispMid (q.2.2 j)) = x
      · have hp1 : dispFull sub.1 = x ∧ (∃ c < sub.1.I.length, isCutInList sub.1.I c) :=
          ⟨hd_q.trans hdx, sub.2⟩
        rw [ite_eq_left_iff.mpr (fun h => (h hp1).elim),
          ite_eq_left_iff.mpr (fun h => (h hdx).elim), hw_q]
      · have hnot1 : ¬ (dispFull sub.1 = x ∧ (∃ c < sub.1.I.length, isCutInList sub.1.I c)) :=
          fun h => hdx (hd_q.symm.trans h.1)
        rw [ite_eq_right_iff.mpr (fun h => (hnot1 h).elim),
          ite_eq_right_iff.mpr (fun h => (hdx h).elim)]
    have hg_tup_sum : Summable g_tup := by
      rw [← hg_tup_eq]
      exact (fullCutDecompEquiv Y).symm.summable_iff.mpr hsub_cut_sum
    rcases (summable_sigma_of_nonneg hg_tup_nn).mp hg_tup_sum with ⟨hg_M_sum, hg_outer_sum⟩
    have hM_conv_eq : ∀ M : ℕ,
        (∑' r : (CutFreeLeft Y × CutFreeRight Y) × (Fin M → CutFreeMid Y), g_tup ⟨M, r⟩) =
          convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x := by
      intro M
      rcases iterConvZ_pushZ_eq hwM_nn hwM_sum dispMid M with ⟨htupM_sum, htupM_eq⟩
      have hLR_sum : Summable (fun lr : CutFreeLeft Y × CutFreeRight Y =>
          weightLeft d u t_u lr.1 * weightRight d u t_u lr.2) :=
        Summable.mul_of_nonneg hwL_sum hwR_sum hwL_nn hwR_nn
      have hLR_nn : ∀ lr : CutFreeLeft Y × CutFreeRight Y,
          0 ≤ weightLeft d u t_u lr.1 * weightRight d u t_u lr.2 :=
        fun lr => mul_nonneg (hwL_nn lr.1) (hwR_nn lr.2)
      have htupM_nn : ∀ t : Fin M → CutFreeMid Y, 0 ≤ ∏ j : Fin M, weightMid d u t_u (t j) :=
        fun t => Finset.prod_nonneg fun j _ => hwM_nn (t j)
      have hc1 : convZ (ρL u) (ρR u) =
          pushZ (fun lr : CutFreeLeft Y × CutFreeRight Y =>
                  weightLeft d u t_u lr.1 * weightRight d u t_u lr.2)
                (fun lr => dispLeft lr.1 + dispRight lr.2) :=
        funext (convZ_pushZ_eq hwL_nn hwR_nn hwL_sum hwR_sum dispLeft dispRight)
      have hc2 : iterConvZ (p u) M =
          pushZ (fun t : Fin M → CutFreeMid Y => ∏ j : Fin M, weightMid d u t_u (t j))
                (fun t : Fin M → CutFreeMid Y => ∑ j : Fin M, dispMid (t j)) :=
        funext htupM_eq
      rw [hc1, hc2, convZ_pushZ_eq hLR_nn htupM_nn hLR_sum htupM_sum]
      rfl
    have hcut_tsum_eq : (∑' cfg : ValidFullConfig Y, f_cut cfg) =
        ∑' M : ℕ, convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x := by
      rw [← hsub_cut_tsum, ← (fullCutDecompEquiv Y).symm.tsum_eq (fun sub => f_cut sub.1),
        hg_tup_eq, hg_tup_sum.tsum_sigma' hg_M_sum]
      exact tsum_congr hM_conv_eq
    have hfac_eq : Real.exp (dotR t_u (zToR x)) * G_inf d u x =
        (∑' M : ℕ, convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x) + E u x := by
      rw [hG_split, mul_add, ← hcfg_x_tsum, hcfg_split, hcut_tsum_eq]
      dsimp [E, f_nocut, t_u]
      ring
    have hE_nn : 0 ≤ E u x :=
      add_nonneg
        (mul_nonneg (Real.exp_pos _).le
          (tsum_nonneg fun C => by split_ifs <;> [exact hwC_nn C; exact le_rfl]))
        (tsum_nonneg fun cfg => by split_ifs <;> [exact hwF_nn cfg; exact le_rfl])
    rcases validFull_nocut_fiber_bound hY hu_pos.1.le t_u hq_u_pos hq_u_trans
        hc₈_pos hC₈_pos hη₀_pos hC₃_pos hH2_u hratio_u hexpl x
        (hG_hasSum u huQ x).1 (hgap_u x).1 (hgap_u x).2 0 0 (Nat.zero_le 1) (Or.inl rfl)
      with ⟨hnocut_amb_sum, hnocut_amb_le⟩
    have hnocut_le : (∑' cfg : ValidFullConfig Y, f_nocut cfg) ≤
        C_raw * Real.exp (-ν_star * l2NormR (zToR x)) := by
      refine (Summable.tsum_le_tsum (fun cfg => ?_) hf_nocut_sum hnocut_amb_sum).trans hnocut_amb_le
      dsimp [f_nocut]
      by_cases h : dispFull cfg = x ∧ (∀ c < cfg.I.length, ¬ isCutInList cfg.I c)
      · have hp : dispFull cfg = x ∧ 0 ≤ cfg.L.length + 1 ∧
            (0 = 1 → cfg.bR = emptyBR Y) ∧
            (∀ c, 0 ≤ c → c < cfg.L.length + 1 → ¬ isCutInList cfg.I c) :=
          ⟨h.1, Nat.zero_le _, fun h01 => by omega,
            fun c _ hc => h.2 c (cfg.len_eq.symm ▸ hc)⟩
        rw [if_pos h, if_pos hp]
      · rw [if_neg h]
        split_ifs; all_goals first | exact hwF_nn cfg | exact le_rfl
    have hE1_le : Real.exp (dotR t_u (zToR x)) *
        (∑' C : SpatialCluster d, if decompCount Y C x = 0 then w_cluster d u C x else 0) ≤
        (C₃ + 1) * Real.exp (-ν_star * l2NormR (zToR x)) := by
      by_cases hx0 : x = 0
      · subst hx0
        have hleG : (∑' C : SpatialCluster d, if decompCount Y C 0 = 0 then w_cluster d u C 0 else 0) ≤
            G_inf d u 0 := by
          rw [← (hG_hasSum u huQ 0).1.tsum_eq]
          exact Summable.tsum_le_tsum
            (fun C => by split_ifs <;> [exact le_rfl; exact hwC_nn C]) hC0_sum hwC_sum
        calc Real.exp (dotR t_u (zToR (0 : ZLat d))) *
              (∑' C : SpatialCluster d, if decompCount Y C 0 = 0 then w_cluster d u C 0 else 0)
            ≤ Real.exp (dotR t_u (zToR (0 : ZLat d))) * G_inf d u 0 :=
              mul_le_mul_of_nonneg_left hleG (Real.exp_pos _).le
          _ ≤ 1 := (hgap_u 0).1
          _ ≤ (C₃ + 1) * Real.exp (-ν_star * l2NormR (zToR (0 : ZLat d))) := by
              rw [zToR_zero, l2NormR_zero, mul_zero, Real.exp_zero, mul_one]; linarith
      · have hpos_eta : 0 < η₀ * l2NormR (zToR x) :=
          mul_pos hη₀_pos (lt_of_lt_of_le one_pos (one_le_l2NormR_zToR hx0))
        have hsub_gap : (∑' C : SpatialCluster d,
            if decompCount Y C x = 0 then w_cluster d u C x else 0) ≤
            ∑' C : SpatialCluster d,
              if (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) then w_cluster d u C x else 0 := by
          refine Summable.tsum_le_tsum (fun C => ?_) hC0_sum
            (summable_ite_of_nonneg hwC_nn hwC_sum _)
          by_cases h0 : decompCount Y C x = 0
          · have hlt : (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) := by
              rw [h0]; simpa using hpos_eta
            rw [ite_true h0, ite_true hlt]
          · rw [ite_false h0]; split_ifs <;> [exact hwC_nn C; exact le_rfl]
        have hnu1 : ν_star ≤ c₃ := min_le_left _ _
        calc Real.exp (dotR t_u (zToR x)) *
              (∑' C : SpatialCluster d, if decompCount Y C x = 0 then w_cluster d u C x else 0)
            ≤ Real.exp (dotR t_u (zToR x)) *
              (∑' C : SpatialCluster d,
                if (decompCount Y C x : ℝ) < η₀ * l2NormR (zToR x) then w_cluster d u C x else 0) :=
              mul_le_mul_of_nonneg_left hsub_gap (Real.exp_pos _).le
          _ ≤ C₃ * Real.exp (-c₃ * l2NormR (zToR x)) := (hgap_u x).2
          _ ≤ (C₃ + 1) * Real.exp (-ν_star * l2NormR (zToR x)) := by
              have hexp_le : Real.exp (-c₃ * l2NormR (zToR x)) ≤
                  Real.exp (-ν_star * l2NormR (zToR x)) :=
                Real.exp_le_exp.mpr (by nlinarith [l2NormR_nonneg (zToR x)])
              nlinarith [Real.exp_pos (-ν_star * l2NormR (zToR x))]
    have hE_bound : E u x ≤ C_star * Real.exp (-c_star * l2NormR (zToR x)) := by
      have htot : E u x ≤ (C_raw + C₃ + 1) * Real.exp (-ν_star * l2NormR (zToR x)) := by
        dsimp [E, f_nocut, t_u] at hnocut_le ⊢
        linarith [hE1_le, hnocut_le]
      have hcoef : C_raw + C₃ + 1 ≤ C_star :=
        (le_div_self (by positivity) hq₀_pos hq₀_le1).trans (le_max_right _ _)
      exact htot.trans (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le)
    exact ⟨hg_outer_sum.congr hM_conv_eq, hfac_eq, hE_nn, hE_bound⟩
  have hrenewal_i : ∀ x : ZLat d,
      Real.exp (dotR t_u (zToR x)) * G_inf d u x
        = (∑' M : ℕ, convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x) + E u x ∧
      0 ≤ E u x ∧ E u x ≤ C_star * Real.exp (-c_star * l2NormR (zToR x)) :=
    fun x => (hrenewal_ext x).2
  -- Nondegeneracy lower bounds on ∑ ρL u y ≥ q₀ and ∑ ρR u y ≥ 1
  let blkL₀ : CutFreeLeft Y :=
    ⟨emptyBL Y, [], [], rfl, fun _ hk => by simp at hk, fun _ hc => by simp at hc⟩
  have hρL_at0_ge : q₀ ≤ ρL u 0 := by
    have hdisp0 : dispLeft blkL₀ = 0 := by simp [dispLeft, blkL₀, emptyBL, sufDisp]
    have hw0 : weightLeft d u t_u blkL₀ = q_inf d u {(0 : ZLat d)} := by
      unfold weightLeft
      rw [hdisp0, zToR_zero, dotR_zero_right, Real.exp_zero]
      dsimp [blkL₀, listMidProdA, midDeltaProd]
      rw [phiInit_emptyBL]
      have ha0 : a_cluster d u.1 (emptyBL Y).C (emptyBL Y).y = 1 := a_cluster_singletonOrigin u.1
      rw [ha0]; ring
    have hle := (hfiber_tails 0).1.le_tsum blkL₀
      (fun b _ => by split_ifs <;> [exact hwL_nn b; exact le_rfl])
    rw [ite_eq_left_iff.mpr (fun h => (h hdisp0).elim), hw0] at hle
    exact hq0_bound.1.trans hle
  have hρL_tot_ge : q₀ ≤ ∑' y : ZLat d, ρL u y :=
    hρL_at0_ge.trans (hρL_sum.le_tsum 0 fun y _ => (hmeasures_nn y).1)
  let blkR₀ : CutFreeRight Y :=
    ⟨[], emptyBR Y, [0], rfl,
      (fun k hk => by
        have hk0 : k = 0 := by simpa using hk
        subst hk0; simp),
      (fun _ hc1 hc2 => by simp at hc2; omega)⟩
  have hρR_at0_ge : 1 ≤ ρR u 0 := by
    have hdisp0 : dispRight blkR₀ = 0 := by simp [dispRight, blkR₀, emptyBR, sufDisp]
    have hw0 : weightRight d u t_u blkR₀ = 1 := by
      unfold weightRight
      rw [hdisp0, zToR_zero, dotR_zero_right, Real.exp_zero]
      dsimp [blkR₀, listMidProdA, tailDeltaProd]
      rw [(hemptyBR_deg (emptyBL Y) []).1]
      have ha0 : a_cluster d u.1 (emptyBR Y).C (emptyBR Y).y = 1 := a_cluster_singletonOrigin u.1
      rw [ha0]; ring
    have hle := (hfiber_tails 0).2.1.le_tsum blkR₀
      (fun b _ => by split_ifs <;> [exact hwR_nn b; exact le_rfl])
    rw [ite_eq_left_iff.mpr (fun h => (h hdisp0).elim), hw0] at hle
    exact hle
  have hρR_tot_ge : 1 ≤ ∑' y : ZLat d, ρR u y :=
    hρR_at0_ge.trans (hρR_sum.le_tsum 0 fun y _ => (hmeasures_nn y).2.1)
  -- Support properties of ρL u, ρR u, p u in cone Y (and {0} ∪ Y)
  rcases block_disp_cone hY with ⟨hcone_L, hcone_R, hcone_M⟩
  have hp_supp_Y : ∀ y : ZLat d, zToR y ∉ Y → p u y = 0 := by
    intro y hynot
    dsimp [p, pushZ, t_u]
    have hz : ∀ b : CutFreeMid Y, (if dispMid b = y then weightMid d u (rescaledBoundaryPt d u ξ₀) b else 0) = 0 :=
      fun b => ite_eq_right_iff.mpr fun h => (hynot (h ▸ hcone_M b)).elim
    exact (tsum_congr hz).trans tsum_zero
  have hL_supp_Y0 : ∀ y : ZLat d, y ≠ 0 → zToR y ∉ Y → ρL u y = 0 := by
    intro y hy0 hynot
    dsimp [ρL, pushZ, t_u]
    have hz : ∀ b : CutFreeLeft Y, (if dispLeft b = y then weightLeft d u (rescaledBoundaryPt d u ξ₀) b else 0) = 0 :=
      fun b => ite_eq_right_iff.mpr fun h => by
        rcases hcone_L b with hb0 | hbY
        · exact (hy0 (h.symm.trans hb0)).elim
        · exact (hynot (h ▸ hbY)).elim
    exact (tsum_congr hz).trans tsum_zero
  have hR_supp_Y0 : ∀ y : ZLat d, y ≠ 0 → zToR y ∉ Y → ρR u y = 0 := by
    intro y hy0 hynot
    dsimp [ρR, pushZ, t_u]
    have hz : ∀ b : CutFreeRight Y, (if dispRight b = y then weightRight d u (rescaledBoundaryPt d u ξ₀) b else 0) = 0 :=
      fun b => ite_eq_right_iff.mpr fun h => by
        rcases hcone_R b with hb0 | hbY
        · exact (hy0 (h.symm.trans hb0)).elim
        · exact (hynot (h ▸ hbY)).elim
    exact (tsum_congr hz).trans tsum_zero
  have hdot_tu_Y : ∀ y : ZLat d, zToR y ∈ Y → m₁ ≤ dotR t_u (zToR y) := by
    intro y hyY
    have hy_ne0 : y ≠ 0 := fun h => hY.zero_not_mem (by rw [h, zToR_zero] at hyY; exact hyY)
    have hnorm_ge1 : 1 ≤ l2NormR (zToR y) := one_le_l2NormR_zToR hy_ne0
    have hdot_ξ : κ * c_Q * l2NormR (zToR y) ≤ dotR ξ₀ (zToR y) := (hY_props.2.1 _ hyY).2.1.le
    change m₁ ≤ dotR ((tauDual d u ξ₀)⁻¹ • ξ₀) (zToR y)
    rw [dotR_smul_left]
    calc m₁ = (1 / 2 : ℝ) * (κ * c_Q * 1) := by dsimp [m₁]; ring
      _ ≤ (tauDual d u ξ₀)⁻¹ * (κ * c_Q * l2NormR (zToR y)) :=
          mul_le_mul hlam_ge
            (mul_le_mul_of_nonneg_left hnorm_ge1 (mul_pos hκ_pos hc_Q).le)
            (by positivity) (by linarith)
      _ ≤ (tauDual d u ξ₀)⁻¹ * dotR ξ₀ (zToR y) :=
          mul_le_mul_of_nonneg_left hdot_ξ (by linarith)
  have hdot_tu_Y0 : ∀ y : ZLat d, (y = 0 ∨ zToR y ∈ Y) → 0 ≤ dotR t_u (zToR y) := by
    rintro y (rfl | hyY)
    · simp [zToR_zero, dotR_zero_right]
    · exact hm₁_pos.le.trans (hdot_tu_Y y hyY)
  -- Step 4.1: Normalization (∑' y, p u y) = 1
  have htd_u := tauDual_props hd ext hu_nz hc_Q hC_Q htau_u_bounds htau_u_cont
  have htd_tu : tauDual d u t_u = 1 := (htd_u.2.2.2.2.2 t_u).mp htu_front
  have hp_norm_eq1 : (∑' y : ZLat d, p u y) = 1 := by
    let S_p : ℝ := ∑' y : ZLat d, p u y
    apply le_antisymm
    · -- Contradiction if S_p > 1
      by_contra hgt
      push Not at hgt
      have hex_F : ∃ F : Finset (ZLat d), 1 < ∑ y ∈ F, p u y := by
        by_contra hno
        push Not at hno
        have hle1 : S_p ≤ 1 := Real.tsum_le_of_sum_le (fun y => (hmeasures_nn y).2.2) hno
        linarith
      rcases hex_F with ⟨F, hF_gt1⟩
      let S_F : ℝ := ∑ y ∈ F, p u y
      let M_F : ℝ := ((F.sup fun y => ⌈|dotR t_u (zToR y)|⌉₊ : ℕ) : ℝ) + 1
      have hM_F_pos : 0 < M_F := by dsimp [M_F]; positivity
      have hM_F_bound : ∀ y ∈ F, dotR t_u (zToR y) ≤ M_F := by
        intro y hyF
        have h1 : |dotR t_u (zToR y)| ≤ (⌈|dotR t_u (zToR y)|⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈|dotR t_u (zToR y)|⌉₊ : ℝ) ≤
            ((F.sup fun z => ⌈|dotR t_u (zToR z)|⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast Finset.le_sup (f := fun z : ZLat d => ⌈|dotR t_u (zToR z)|⌉₊) hyF
        have h3 := le_abs_self (dotR t_u (zToR y))
        dsimp [M_F]; linarith
      let θ : ℝ := min (1 / 4 : ℝ) ((S_F - 1) / (2 * M_F * S_F))
      have hS_F_pos : 0 < S_F := lt_trans zero_lt_one hF_gt1
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let χ : ZLat d → ℝ := fun y => Real.exp (-θ * dotR t_u (zToR y))
      have hχ_zero : χ 0 = 1 := by simp [χ, zToR_zero, dotR_zero_right]
      have hχ_add : ∀ x y : ZLat d, χ (x + y) = χ x * χ y := by
        intro x y; dsimp [χ]; rw [zToR_add, dotR_add_right, mul_add, Real.exp_add]
      have hχ_nn : ∀ y, 0 ≤ χ y := fun _ => (Real.exp_pos _).le
      let A_L : ZLat d → ℝ := fun y => χ y * ρL u y
      let A_R : ZLat d → ℝ := fun y => χ y * ρR u y
      let A_p : ZLat d → ℝ := fun y => χ y * p u y
      have hAL_le : ∀ y, A_L y ≤ ρL u y := by
        intro y; dsimp [A_L]
        by_cases hy : y = 0 ∨ zToR y ∈ Y
        · have hle1 : χ y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hdot_tu_Y0 y hy])
          exact mul_le_of_le_one_left (hmeasures_nn y).1 hle1
        · push Not at hy; rw [hL_supp_Y0 y hy.1 hy.2, mul_zero]
      have hAR_le : ∀ y, A_R y ≤ ρR u y := by
        intro y; dsimp [A_R]
        by_cases hy : y = 0 ∨ zToR y ∈ Y
        · have hle1 : χ y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hdot_tu_Y0 y hy])
          exact mul_le_of_le_one_left (hmeasures_nn y).2.1 hle1
        · push Not at hy; rw [hR_supp_Y0 y hy.1 hy.2, mul_zero]
      have hAp_le : ∀ y, A_p y ≤ p u y := by
        intro y; dsimp [A_p]
        by_cases hy : zToR y ∈ Y
        · have hle1 : χ y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hdot_tu_Y0 y (Or.inr hy)])
          exact mul_le_of_le_one_left (hmeasures_nn y).2.2 hle1
        · rw [hp_supp_Y y hy, mul_zero]
      have hAL_nn : ∀ y, 0 ≤ A_L y := fun y => mul_nonneg (hχ_nn y) (hmeasures_nn y).1
      have hAR_nn : ∀ y, 0 ≤ A_R y := fun y => mul_nonneg (hχ_nn y) (hmeasures_nn y).2.1
      have hAp_nn : ∀ y, 0 ≤ A_p y := fun y => mul_nonneg (hχ_nn y) (hmeasures_nn y).2.2
      have hAL_sum : Summable A_L := Summable.of_nonneg_of_le hAL_nn hAL_le hρL_sum
      have hAR_sum : Summable A_R := Summable.of_nonneg_of_le hAR_nn hAR_le hρR_sum
      have hAp_sum : Summable A_p := Summable.of_nonneg_of_le hAp_nn hAp_le hp_sum
      have hAL_tot_ge : q₀ ≤ ∑' y : ZLat d, A_L y := by
        have h0 : A_L 0 = ρL u 0 := by dsimp [A_L]; rw [hχ_zero, one_mul]
        exact hρL_at0_ge.trans (h0 ▸ hAL_sum.le_tsum 0 fun y _ => hAL_nn y)
      have hAR_tot_ge : 1 ≤ ∑' y : ZLat d, A_R y := by
        have h0 : A_R 0 = ρR u 0 := by dsimp [A_R]; rw [hχ_zero, one_mul]
        exact hρR_at0_ge.trans (h0 ▸ hAR_sum.le_tsum 0 fun y _ => hAR_nn y)
      have hAp_tot_ge1 : 1 ≤ ∑' y : ZLat d, A_p y := by
        have hF_le : Real.exp (-θ * M_F) * S_F ≤ ∑ y ∈ F, A_p y := by
          dsimp [S_F, A_p]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y hyF => mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by nlinarith [hM_F_bound y hyF])) (hmeasures_nn y).2.2
        have hexp_low : 1 - θ * M_F ≤ Real.exp (-θ * M_F) := by
          linarith [Real.add_one_le_exp (-θ * M_F)]
        have hθ_mul : θ * M_F * S_F ≤ (S_F - 1) / 2 := by
          have h1 : θ ≤ (S_F - 1) / (2 * M_F * S_F) := min_le_right _ _
          calc θ * M_F * S_F ≤ ((S_F - 1) / (2 * M_F * S_F)) * (M_F * S_F) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (S_F - 1) / 2 := by field_simp [hM_F_pos.ne', hS_F_pos.ne']
        have h1_le : 1 ≤ Real.exp (-θ * M_F) * S_F := by
          have h2 : (1 - θ * M_F) * S_F ≤ Real.exp (-θ * M_F) * S_F :=
            mul_le_mul_of_nonneg_right hexp_low hS_F_pos.le
          nlinarith
        exact (h1_le.trans hF_le).trans (hAp_sum.sum_le_tsum F fun y _ => hAp_nn y)
      let g_up : ZLat d → ℝ := fun x => Real.exp (-(θ * c_Q) * l2NormR (zToR x))
      have hg_up_sum : Summable g_up := summable_exp_neg_l2NormR (mul_pos hθ_pos hc_Q)
      let S_up : ℝ := ∑' x : ZLat d, g_up x
      have hconv_LR := tsum_convZ_eq hAL_nn hAR_nn hAL_sum hAR_sum
      have hterm_M : ∀ M : ℕ,
          Summable (convZ (convZ A_L A_R) (iterConvZ A_p M)) ∧
          q₀ ≤ ∑' x : ZLat d, convZ (convZ A_L A_R) (iterConvZ A_p M) x ∧
          ∀ x : ZLat d, 0 ≤ convZ (convZ A_L A_R) (iterConvZ A_p M) x := by
        intro M
        rcases tsum_iterConvZ_eq hAp_nn hAp_sum M with ⟨hnn_it, hsum_it, hts_it⟩
        rcases tsum_convZ_eq hconv_LR.1 hnn_it hconv_LR.2.1 hsum_it with ⟨hnn_c, hsum_c, hts_c⟩
        refine ⟨hsum_c, ?_, hnn_c⟩
        rw [hts_c, hconv_LR.2.2, hts_it]
        have hpow1 : 1 ≤ (∑' y : ZLat d, A_p y) ^ M := one_le_pow₀ hAp_tot_ge1
        calc q₀ = (q₀ * 1) * 1 := by ring
          _ ≤ ((∑' y, A_L y) * (∑' y, A_R y)) * (∑' y, A_p y) ^ M :=
              mul_le_mul (mul_le_mul hAL_tot_ge hAR_tot_ge zero_le_one
                (tsum_nonneg fun y => hAL_nn y)) hpow1 zero_le_one
                (mul_nonneg (tsum_nonneg fun y => hAL_nn y) (tsum_nonneg fun y => hAR_nn y))
      have hK_bound : ∀ K : ℕ, (K : ℝ) * q₀ ≤ S_up := by
        intro K
        have hpt_x : ∀ x : ZLat d,
            ∑ M ∈ Finset.range K, convZ (convZ A_L A_R) (iterConvZ A_p M) x ≤ g_up x := by
          intro x
          have hchar_eq : ∀ M : ℕ,
              convZ (convZ A_L A_R) (iterConvZ A_p M) x =
                χ x * convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x := by
            intro M
            have h1 : convZ A_L A_R = fun y => χ y * convZ (ρL u) (ρR u) y :=
              funext (convZ_mul_char hχ_add (ρL u) (ρR u))
            have h2 : iterConvZ A_p M = fun y => χ y * iterConvZ (p u) M y :=
              funext (iterConvZ_mul_char hχ_zero hχ_add (p u) M)
            rw [h1, h2, convZ_mul_char hχ_add]
          have hconv_orig_nn : ∀ M : ℕ, 0 ≤ convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x := by
            intro M
            have hcLR := (tsum_convZ_eq (fun y => (hmeasures_nn y).1)
              (fun y => (hmeasures_nn y).2.1) hρL_sum hρR_sum).1
            have hitM := (tsum_iterConvZ_eq (fun y => (hmeasures_nn y).2.2) hp_sum M).1
            exact tsum_nonneg fun y => mul_nonneg (hcLR y) (hitM (x - y))
          have hpart_le : ∑ M ∈ Finset.range K, convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x ≤
              Real.exp (dotR t_u (zToR x)) * G_inf d u x := by
            have h1 := (hrenewal_ext x).1.sum_le_tsum (Finset.range K) (fun M _ => hconv_orig_nn M)
            linarith [(hrenewal_i x).1, (hrenewal_i x).2.1]
          calc ∑ M ∈ Finset.range K, convZ (convZ A_L A_R) (iterConvZ A_p M) x
              = χ x * ∑ M ∈ Finset.range K, convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x := by
                simp_rw [hchar_eq]; rw [← Finset.mul_sum]
            _ ≤ χ x * (Real.exp (dotR t_u (zToR x)) * G_inf d u x) :=
                mul_le_mul_of_nonneg_left hpart_le (hχ_nn x)
            _ ≤ χ x * (Real.exp (dotR t_u (zToR x)) * Real.exp (-tau d u (zToR x))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (ext.ott_thm12_upper u hu_nz x) (Real.exp_pos _).le)
                  (hχ_nn x)
            _ = Real.exp ((1 - θ) * dotR t_u (zToR x) - tau d u (zToR x)) := by
                dsimp [χ]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ g_up x := by
                dsimp [g_up]
                apply Real.exp_le_exp.mpr
                have hpol : dotR t_u (zToR x) ≤ tau d u (zToR x) := htu_polar (zToR x)
                have htau_low : c_Q * l2NormR (zToR x) ≤ tau d u (zToR x) := (htau_u_bounds (zToR x)).1
                nlinarith
        have hsum_fin : Summable (fun x : ZLat d =>
            ∑ M ∈ Finset.range K, convZ (convZ A_L A_R) (iterConvZ A_p M) x) :=
          summable_sum fun M _ => (hterm_M M).1
        calc (K : ℝ) * q₀
            = ∑ _M ∈ Finset.range K, q₀ := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ M ∈ Finset.range K, ∑' x : ZLat d, convZ (convZ A_L A_R) (iterConvZ A_p M) x :=
              Finset.sum_le_sum fun M _ => (hterm_M M).2.1
          _ = ∑' x : ZLat d, ∑ M ∈ Finset.range K, convZ (convZ A_L A_R) (iterConvZ A_p M) x :=
              (tsum_finset_sum (Finset.range K)
                (fun M x => convZ (convZ A_L A_R) (iterConvZ A_p M) x)
                (fun M _ => (hterm_M M).1)).symm
          _ ≤ S_up := Summable.tsum_le_tsum hpt_x hsum_fin hg_up_sum
      let K_bad : ℕ := ⌈S_up / q₀⌉₊ + 1
      have hK_gt : S_up < (K_bad : ℝ) * q₀ := by
        have h1 : S_up / q₀ < (K_bad : ℝ) := by
          have : (⌈S_up / q₀⌉₊ : ℝ) < (K_bad : ℝ) := by dsimp [K_bad]; push_cast; linarith
          exact (Nat.le_ceil _).trans_lt this
        rwa [div_lt_iff₀ hq₀_pos] at h1
      linarith [hK_bound K_bad]
    · -- Contradiction if S_p < 1
      by_contra hlt
      push Not at hlt
      let ν₁ : ℝ := ν_star / 4
      have hν₁_pos : 0 < ν₁ := by dsimp [ν₁]; linarith
      let g_half : ZLat d → ℝ := fun y => Real.exp (-(ν_star / 2) * l2NormR (zToR y))
      have hg_half_sum : Summable g_half := summable_exp_neg_l2NormR (half_pos hν_star_pos)
      let S_tail : ℝ := ∑' y : ZLat d, g_half y
      have hS_tail_ge1 : 1 ≤ S_tail := by
        have h0 : g_half 0 = 1 := by simp [g_half, zToR_zero, l2NormR_zero]
        exact h0 ▸ hg_half_sum.le_tsum 0 fun y _ => (Real.exp_pos _).le
      have hS_tail_pos : 0 < S_tail := lt_of_lt_of_le one_pos hS_tail_ge1
      let ε : ℝ := min ν₁ ((1 - S_p) * ν₁ / (2 * C_star * S_tail))
      have hε_pos : 0 < ε := lt_min hν₁_pos (div_pos (mul_pos (by linarith) hν₁_pos) (by positivity))
      have hε_le_ν₁ : ε ≤ ν₁ := min_le_left _ _
      -- Elementary exponential tilt estimate: (e^{ε |y|} - 1) p u y ≤ (ε / ν₁) C_star g_half y
      have htilt_diff : ∀ y : ZLat d,
          (Real.exp (ε * l2NormR (zToR y)) - 1) * p u y ≤
            ((ε / ν₁) * C_star) * g_half y := by
        intro y
        let r : ℝ := l2NormR (zToR y)
        have hr_nn : 0 ≤ r := l2NormR_nonneg _
        have h1 : 1 - ε * r ≤ Real.exp (-(ε * r)) := by
          linarith [Real.add_one_le_exp (-(ε * r))]
        have h2 : Real.exp (ε * r) - 1 ≤ (ε * r) * Real.exp (ε * r) := by
          have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (ε * r)).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
          nlinarith
        have h3 : ν₁ * r ≤ Real.exp (ν₁ * r) := by
          linarith [Real.add_one_le_exp (ν₁ * r)]
        have h4 : Real.exp (ε * r) ≤ Real.exp (ν₁ * r) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hε_le_ν₁ hr_nn)
        have h5 : (ε * r) * Real.exp (ε * r) ≤ (ε / ν₁) * Real.exp (2 * ν₁ * r) := by
          have heq : (ε * r) * Real.exp (ε * r) = (ε / ν₁) * ((ν₁ * r) * Real.exp (ε * r)) := by
            field_simp [hν₁_pos.ne']
          rw [heq]
          have hmul : (ν₁ * r) * Real.exp (ε * r) ≤ Real.exp (2 * ν₁ * r) := by
            calc (ν₁ * r) * Real.exp (ε * r)
                ≤ Real.exp (ν₁ * r) * Real.exp (ν₁ * r) :=
                  mul_le_mul h3 h4 (Real.exp_pos _).le (Real.exp_pos _).le
              _ = Real.exp (2 * ν₁ * r) := by rw [← Real.exp_add]; congr 1; ring
          exact mul_le_mul_of_nonneg_left hmul (div_pos hε_pos hν₁_pos).le
        have hp_le : p u y ≤ C_star * Real.exp (-ν_star * r) :=
          (le_max_right _ _).trans (htails_ii y)
        have hexp_diff_nn : 0 ≤ Real.exp (ε * r) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hε_pos.le hr_nn))
        calc (Real.exp (ε * r) - 1) * p u y
            ≤ ((ε / ν₁) * Real.exp (2 * ν₁ * r)) * (C_star * Real.exp (-ν_star * r)) :=
              mul_le_mul (h2.trans h5) hp_le (hmeasures_nn y).2.2
                (mul_nonneg (div_pos hε_pos hν₁_pos).le (Real.exp_pos _).le)
          _ = ((ε / ν₁) * C_star) * g_half y := by
              have hexp_eq : Real.exp (2 * ν₁ * r) * Real.exp (-ν_star * r) = g_half y := by
                rw [← Real.exp_add]
                dsimp [g_half, ν₁, r]
                congr 1; ring
              calc (ε / ν₁ * Real.exp (2 * ν₁ * r)) * (C_star * Real.exp (-ν_star * r))
                  = (ε / ν₁ * C_star) * (Real.exp (2 * ν₁ * r) * Real.exp (-ν_star * r)) := by ring
                _ = (ε / ν₁ * C_star) * g_half y := by rw [hexp_eq]
      have htilt_all : ∀ (f : ZLat d → ℝ),
          (∀ y, 0 ≤ f y) →
          (∀ y, f y ≤ C_star * Real.exp (-ν_star * l2NormR (zToR y))) →
          Summable (fun y : ZLat d => Real.exp (ε * l2NormR (zToR y)) * f y) := by
        intro f hf_nn hf_le
        refine Summable.of_nonneg_of_le
          (fun y => mul_nonneg (Real.exp_pos _).le (hf_nn y))
          (fun y => ?_) (hg_half_sum.mul_left C_star)
        calc Real.exp (ε * l2NormR (zToR y)) * f y
            ≤ Real.exp (ε * l2NormR (zToR y)) * (C_star * Real.exp (-ν_star * l2NormR (zToR y))) :=
              mul_le_mul_of_nonneg_left (hf_le y) (Real.exp_pos _).le
          _ = C_star * Real.exp ((ε - ν_star) * l2NormR (zToR y)) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
          _ ≤ C_star * g_half y := by
              dsimp [g_half]
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_star_pos.le
              have : ε ≤ ν_star / 4 := hε_le_ν₁
              nlinarith [l2NormR_nonneg (zToR y)]
      have hsum_L_ε : Summable (fun y : ZLat d => Real.exp (ε * l2NormR (zToR y)) * ρL u y) :=
        htilt_all (ρL u) (fun y => (hmeasures_nn y).1)
          (fun y => (le_trans (le_max_left _ _) (le_max_left _ _)).trans (htails_ii y))
      have hsum_R_ε : Summable (fun y : ZLat d => Real.exp (ε * l2NormR (zToR y)) * ρR u y) :=
        htilt_all (ρR u) (fun y => (hmeasures_nn y).2.1)
          (fun y => (le_trans (le_max_right _ _) (le_max_left _ _)).trans (htails_ii y))
      have hsum_p_ε : Summable (fun y : ZLat d => Real.exp (ε * l2NormR (zToR y)) * p u y) :=
        htilt_all (p u) (fun y => (hmeasures_nn y).2.2)
          (fun y => (le_max_right _ _).trans (htails_ii y))
      let r_p : ℝ := ∑' y : ZLat d, Real.exp (ε * l2NormR (zToR y)) * p u y
      have hr_p_nn : 0 ≤ r_p :=
        tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hmeasures_nn y).2.2
      have hr_p_lt1 : r_p < 1 := by
        have hdiff_sum : Summable (fun y : ZLat d =>
            (Real.exp (ε * l2NormR (zToR y)) - 1) * p u y) := by
          refine (hsum_p_ε.sub hp_sum).congr fun y => by ring
        have hsplit_rp : r_p = S_p + ∑' y : ZLat d, (Real.exp (ε * l2NormR (zToR y)) - 1) * p u y := by
          dsimp [r_p, S_p]
          rw [← Summable.tsum_add hp_sum hdiff_sum]
          exact tsum_congr fun y => by ring
        have hdiff_le : (∑' y : ZLat d, (Real.exp (ε * l2NormR (zToR y)) - 1) * p u y) ≤
            (1 - S_p) / 2 := by
          have h1 := Summable.tsum_le_tsum htilt_diff hdiff_sum
            (hg_half_sum.mul_left ((ε / ν₁) * C_star))
          rw [tsum_mul_left] at h1
          have h2 : ((ε / ν₁) * C_star) * S_tail ≤ (1 - S_p) / 2 := by
            have hε_b : ε ≤ (1 - S_p) * ν₁ / (2 * C_star * S_tail) := min_le_right _ _
            have hdiv_b : ε / ν₁ ≤ (1 - S_p) / (2 * C_star * S_tail) := by
              rw [div_le_iff₀ hν₁_pos]
              calc ε ≤ (1 - S_p) * ν₁ / (2 * C_star * S_tail) := hε_b
                _ = ((1 - S_p) / (2 * C_star * S_tail)) * ν₁ := by ring
            calc ((ε / ν₁) * C_star) * S_tail
                ≤ (((1 - S_p) / (2 * C_star * S_tail)) * C_star) * S_tail :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hdiv_b hC_star_pos.le) hS_tail_pos.le
              _ = (1 - S_p) / 2 := by field_simp [hC_star_pos.ne', hS_tail_pos.ne']
          exact h1.trans h2
        linarith
      -- Uniform super-critical exponential decay of G_inf d u x
      let A_Lε : ℝ := ∑' y : ZLat d, Real.exp (ε * l2NormR (zToR y)) * ρL u y
      let A_Rε : ℝ := ∑' y : ZLat d, Real.exp (ε * l2NormR (zToR y)) * ρR u y
      have hALR_nn : 0 ≤ A_Lε * A_Rε := mul_nonneg
        (tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hmeasures_nn y).1)
        (tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (hmeasures_nn y).2.1)
      have hcLR_ε := tsum_exp_mul_convZ_le hε_pos.le
        (fun y => (hmeasures_nn y).1) (fun y => (hmeasures_nn y).2.1) hsum_L_ε hsum_R_ε
      let K_bd : ℝ := (A_Lε * A_Rε) / (1 - r_p) + C_star + 1
      have hK_bd_pos : 0 < K_bd := by
        have : 0 ≤ (A_Lε * A_Rε) / (1 - r_p) := div_nonneg hALR_nn (by linarith)
        dsimp [K_bd]; linarith
      have hG_ε_bound : ∀ x : ZLat d,
          Real.exp (ε * l2NormR (zToR x)) * (Real.exp (dotR t_u (zToR x)) * G_inf d u x) ≤ K_bd := by
        intro x
        have hM_pt : ∀ M : ℕ,
            Real.exp (ε * l2NormR (zToR x)) *
              convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x ≤
            (A_Lε * A_Rε) * r_p ^ M := by
          intro M
          have hit_ε := tsum_exp_mul_iterConvZ_le hε_pos.le (fun y => (hmeasures_nn y).2.2) hsum_p_ε M
          have htot_ε := tsum_exp_mul_convZ_le hε_pos.le hcLR_ε.1 hit_ε.1 hcLR_ε.2.1 hit_ε.2.1
          have hsingle := htot_ε.2.1.le_tsum x fun z _ =>
            mul_nonneg (Real.exp_pos _).le (htot_ε.1 z)
          calc Real.exp (ε * l2NormR (zToR x)) *
                convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x
              ≤ (∑' y, Real.exp (ε * l2NormR (zToR y)) * convZ (ρL u) (ρR u) y) *
                (∑' z, Real.exp (ε * l2NormR (zToR z)) * iterConvZ (p u) M z) :=
                hsingle.trans htot_ε.2.2
            _ ≤ (A_Lε * A_Rε) * r_p ^ M :=
                mul_le_mul hcLR_ε.2.2 hit_ε.2.2
                  (tsum_nonneg fun z => mul_nonneg (Real.exp_pos _).le (hit_ε.1 z)) hALR_nn
        have hgeom_sum : Summable (fun M : ℕ => (A_Lε * A_Rε) * r_p ^ M) :=
          (summable_geometric_of_lt_one hr_p_nn hr_p_lt1).mul_left (A_Lε * A_Rε)
        have hser_le : Real.exp (ε * l2NormR (zToR x)) *
            (∑' M : ℕ, convZ (convZ (ρL u) (ρR u)) (iterConvZ (p u) M) x) ≤
            (A_Lε * A_Rε) / (1 - r_p) := by
          rw [← tsum_mul_left]
          have hts := Summable.tsum_le_tsum hM_pt
            (((hrenewal_ext x).1).mul_left (Real.exp (ε * l2NormR (zToR x)))) hgeom_sum
          have hgeom_val : (∑' M : ℕ, A_Lε * A_Rε * r_p ^ M) = A_Lε * A_Rε / (1 - r_p) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr_p_nn hr_p_lt1, div_eq_mul_inv]
          exact hts.trans hgeom_val.le
        have hE_ε_le : Real.exp (ε * l2NormR (zToR x)) * E u x ≤ C_star := by
          have hc_eq : c_star = ν_star := rfl
          calc Real.exp (ε * l2NormR (zToR x)) * E u x
              ≤ Real.exp (ε * l2NormR (zToR x)) * (C_star * Real.exp (-c_star * l2NormR (zToR x))) :=
                mul_le_mul_of_nonneg_left (hrenewal_i x).2.2 (Real.exp_pos _).le
            _ = C_star * Real.exp ((ε - ν_star) * l2NormR (zToR x)) := by
                rw [hc_eq, mul_left_comm, ← Real.exp_add]
                congr 1; congr 1; ring
            _ ≤ C_star * 1 := mul_le_mul_of_nonneg_left
                (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
                  (sub_nonpos.mpr (hε_le_ν₁.trans (div_le_self hν_star_pos.le (by norm_num))))
                  (l2NormR_nonneg (zToR x)))) hC_star_pos.le
            _ = C_star := mul_one _
        rw [(hrenewal_i x).1, mul_add]
        have hadd := add_le_add hser_le hE_ε_le
        have hK_eq : K_bd = A_Lε * A_Rε / (1 - r_p) + C_star + 1 := rfl
        rw [hK_eq]
        linarith only [hadd]
      -- Force (1 + θ) • t_u ∈ polarBody d u, contradicting tauDual d u t_u = 1
      have htu_ne0 : t_u ≠ 0 := by
        intro h0
        have hle0 : tauDual d u t_u ≤ 0 := by simpa [h0, l2NormR_zero] using (htd_u.1 0).2.2.2
        linarith
      have htu_pos : 0 < l2NormR t_u := l2NormR_pos_of_ne_zero htu_ne0
      let θ : ℝ := ε / (2 * l2NormR t_u)
      have hθ_pos : 0 < θ := div_pos hε_pos (mul_pos (by norm_num) htu_pos)
      let ξ' : RVec d := (1 + θ) • t_u
      have hG_pos : ∀ x : ZLat d, 0 < G_inf d u x :=
        G_inf_pos_all ext hu_pos hq_u_pos (fun x => (hG_hasSum u huQ x).1)
      have hG_ξ'_le : ∀ x : ZLat d,
          G_inf d u x ≤ K_bd * Real.exp (-dotR ξ' (zToR x)) := by
        intro x
        have hθ_dot : dotR (θ • t_u) (zToR x) ≤ ε * l2NormR (zToR x) := by
          have h1 : dotR (θ • t_u) (zToR x) ≤ l2NormR (θ • t_u) * l2NormR (zToR x) :=
            (le_abs_self _).trans (abs_dotR_le _ _)
          rw [l2NormR_smul, abs_of_pos hθ_pos] at h1
          have h2 : θ * l2NormR t_u = ε / 2 := by
            dsimp [θ]; field_simp [htu_pos.ne']
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (by linarith only [hε_pos]) (l2NormR_nonneg (zToR x)))
        have hmul : Real.exp (dotR ξ' (zToR x)) * G_inf d u x ≤ K_bd := by
          have hsplit_ξ : dotR ξ' (zToR x) = dotR (θ • t_u) (zToR x) + dotR t_u (zToR x) := by
            have : ξ' = θ • t_u + t_u := by dsimp [ξ']; ext i; simp; ring
            rw [this, dotR_add_left]
          calc Real.exp (dotR ξ' (zToR x)) * G_inf d u x
              = Real.exp (dotR (θ • t_u) (zToR x)) *
                (Real.exp (dotR t_u (zToR x)) * G_inf d u x) := by
                rw [hsplit_ξ, Real.exp_add, mul_assoc]
            _ ≤ Real.exp (ε * l2NormR (zToR x)) *
                (Real.exp (dotR t_u (zToR x)) * G_inf d u x) :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hθ_dot)
                  (mul_pos (Real.exp_pos _) (hG_pos x)).le
            _ ≤ K_bd := hG_ε_bound x
        calc G_inf d u x
            = (Real.exp (dotR ξ' (zToR x)) * G_inf d u x) * Real.exp (-dotR ξ' (zToR x)) := by
              rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel,
                Real.exp_zero, mul_one]
          _ ≤ K_bd * Real.exp (-dotR ξ' (zToR x)) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      have hξ'_in_W : ξ' ∈ polarBody d u := by
        intro y
        obtain ⟨L_tau, hL_tend⟩ := ext.ott_thm12_tau_exists u hu_nz y
        have htau_eq : tau d u y = L_tau := hL_tend.limUnder_eq
        rw [htau_eq]
        have hshift_tend : Tendsto
            (fun n : ℕ => -(1 / (((n + 1 : ℕ) : ℝ))) * Real.log (G_inf d u (floorVec (n + 1) y)))
            atTop (nhds L_tau) :=
          hL_tend.comp (tendsto_add_atTop_nat 1)
        let M_err : ℝ := l2NormR ξ' * Real.sqrt (d : ℝ)
        have hlow_tend : Tendsto
            (fun n : ℕ => dotR ξ' y - (Real.log K_bd + M_err) * (1 / ((n : ℝ) + 1)))
            atTop (nhds (dotR ξ' y)) := by
          simpa using tendsto_const_nhds.sub
            (tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        refine le_of_tendsto_of_tendsto hlow_tend hshift_tend (Eventually.of_forall fun n => ?_)
        let xn : ZLat d := floorVec (n + 1) y
        have hfl_err : l2NormR (((n + 1 : ℕ) : ℝ) • y - zToR xn) ≤ Real.sqrt (d : ℝ) := by
          have hpi : ‖(((n + 1 : ℕ) : ℝ) • y - zToR xn)‖ ≤ 1 := by
            rw [pi_norm_le_iff_of_nonneg zero_le_one]
            intro i
            rw [Real.norm_eq_abs]
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            dsimp [xn, floorVec, zToR]
            push_cast
            rw [abs_le]
            exact ⟨by linarith only [Int.fract_nonneg (((n : ℝ) + 1) * y i)],
              (Int.fract_lt_one (((n : ℝ) + 1) * y i)).le⟩
          calc l2NormR (((n + 1 : ℕ) : ℝ) • y - zToR xn)
              ≤ Real.sqrt (d : ℝ) * ‖(((n + 1 : ℕ) : ℝ) • y - zToR xn)‖ :=
                l2NormR_le_sqrt_mul_pi_norm _
            _ ≤ Real.sqrt (d : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _)
            _ = Real.sqrt (d : ℝ) := mul_one _
        have hdot_xn : ((n + 1 : ℕ) : ℝ) * dotR ξ' y - M_err ≤ dotR ξ' (zToR xn) := by
          have hdiff : ((n + 1 : ℕ) : ℝ) * dotR ξ' y - dotR ξ' (zToR xn) =
              dotR ξ' (((n + 1 : ℕ) : ℝ) • y - zToR xn) := by
            rw [dotR_sub_right, dotR_smul_right]
          have hcs : dotR ξ' (((n + 1 : ℕ) : ℝ) • y - zToR xn) ≤ M_err :=
            ((le_abs_self _).trans (abs_dotR_le _ _)).trans
              (mul_le_mul_of_nonneg_left hfl_err (l2NormR_nonneg _))
          linarith
        have hlog_le : Real.log (G_inf d u xn) ≤
            Real.log K_bd + M_err - ((n + 1 : ℕ) : ℝ) * dotR ξ' y := by
          have h1 := Real.log_le_log (hG_pos xn) (hG_ξ'_le xn)
          rw [Real.log_mul hK_bd_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
          linarith
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hn1_eq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        have hdiv : -(Real.log (G_inf d u xn)) / ((n + 1 : ℕ) : ℝ) ≥
            (((n + 1 : ℕ) : ℝ) * dotR ξ' y - (Real.log K_bd + M_err)) / ((n + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn1_pos.le
        have hlhs_rw : (((n + 1 : ℕ) : ℝ) * dotR ξ' y - (Real.log K_bd + M_err)) / ((n + 1 : ℕ) : ℝ) =
            dotR ξ' y - (Real.log K_bd + M_err) * (1 / ((n : ℝ) + 1)) := by
          rw [hn1_eq]
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
        have hrhs_rw : -(1 / (((n + 1 : ℕ) : ℝ))) * Real.log (G_inf d u (floorVec (n + 1) y)) =
            -(Real.log (G_inf d u xn)) / ((n + 1 : ℕ) : ℝ) := by dsimp [xn]; ring
        dsimp only
        rw [hrhs_rw]
        linarith only [hdiv, hlhs_rw]
      have htd_le1 : tauDual d u ξ' ≤ 1 := (htd_u.2.2.2.1 ξ').mp hξ'_in_W
      have htd_eq : tauDual d u ξ' = 1 + θ := by
        dsimp [ξ']
        rw [htd_u.2.1 (1 + θ) (by positivity), htd_tu, mul_one]
      linarith
  -- Step 4.2: Second-moment summability, directed mean, and uniform positive definite covariance
  have hmom2_sum : Summable (fun y : ZLat d => (1 + (l2NormR (zToR y)) ^ 2) * p u y) := by
    let c_h : ℝ := ν_star / 2
    have hc_h : 0 < c_h := half_pos hν_star_pos
    let K_m : ℝ := (1 + 4 / (c_h ^ 2)) * C_star
    refine Summable.of_nonneg_of_le
      (fun y => mul_nonneg (by positivity) (hmeasures_nn y).2.2)
      (fun y => ?_)
      ((summable_exp_neg_l2NormR hc_h).mul_left K_m)
    let r : ℝ := l2NormR (zToR y)
    have hr_nn : 0 ≤ r := l2NormR_nonneg _
    have hexp_half : c_h * (r / 2) ≤ Real.exp (c_h * (r / 2)) := by
      linarith [Real.add_one_le_exp (c_h * (r / 2))]
    have hsq_exp : r ^ 2 ≤ (4 / (c_h ^ 2)) * Real.exp (c_h * r) := by
      have h1 : (c_h * (r / 2)) ^ 2 ≤ (Real.exp (c_h * (r / 2))) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (Real.exp_pos _).le]
          exact hexp_half)
      have h2 : (Real.exp (c_h * (r / 2))) ^ 2 = Real.exp (c_h * r) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [h2] at h1
      have h3 : c_h ^ 2 * r ^ 2 ≤ 4 * Real.exp (c_h * r) := by linarith
      calc r ^ 2 = (c_h ^ 2 * r ^ 2) / (c_h ^ 2) := by field_simp [hc_h.ne']
        _ ≤ (4 * Real.exp (c_h * r)) / (c_h ^ 2) :=
            div_le_div_of_nonneg_right h3 (sq_nonneg c_h)
        _ = (4 / (c_h ^ 2)) * Real.exp (c_h * r) := by ring
    have h1_r2 : 1 + r ^ 2 ≤ (1 + 4 / (c_h ^ 2)) * Real.exp (c_h * r) := by
      have h1_exp : 1 ≤ Real.exp (c_h * r) := Real.one_le_exp (by positivity)
      linarith only [h1_exp, hsq_exp]
    have hp_le : p u y ≤ C_star * Real.exp (-ν_star * r) :=
      (le_max_right _ _).trans (htails_ii y)
    calc (1 + r ^ 2) * p u y
        ≤ ((1 + 4 / (c_h ^ 2)) * Real.exp (c_h * r)) * (C_star * Real.exp (-ν_star * r)) :=
          mul_le_mul h1_r2 hp_le (hmeasures_nn y).2.2 (by positivity)
      _ = K_m * Real.exp (-c_h * r) := by
          have hexp : Real.exp (c_h * r) * Real.exp (-ν_star * r) = Real.exp (-c_h * r) := by
            rw [← Real.exp_add]; dsimp [c_h]; congr 1; ring
          calc ((1 + 4 / c_h ^ 2) * Real.exp (c_h * r)) * (C_star * Real.exp (-ν_star * r))
              = K_m * (Real.exp (c_h * r) * Real.exp (-ν_star * r)) := by dsimp [K_m]; ring
            _ = K_m * Real.exp (-c_h * r) := by rw [hexp]
  have hcoord_sum : ∀ i : Fin d, Summable (fun y : ZLat d => (y i : ℝ) * p u y) := by
    intro i
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => ?_) hmom2_sum)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmeasures_nn y).2.2]
    refine mul_le_mul_of_nonneg_right ?_ (hmeasures_nn y).2.2
    have h1 : |(y i : ℝ)| ≤ l2NormR (zToR y) := abs_coord_le_l2NormR (zToR y) i
    have h2 : l2NormR (zToR y) ≤ 1 + (l2NormR (zToR y)) ^ 2 := by
      nlinarith only [sq_nonneg (l2NormR (zToR y) - 1)]
    exact h1.trans h2
  have hmean_dot_ge : m₁ ≤ dotR t_u (meanZ (p u)) := by
    have hdot_eq : dotR t_u (meanZ (p u)) = ∑' y : ZLat d, dotR t_u (zToR y) * p u y := by
      unfold dotR meanZ
      have h1 : ∀ i : Fin d, t_u i * (∑' y : ZLat d, (y i : ℝ) * p u y) =
          ∑' y : ZLat d, t_u i * ((y i : ℝ) * p u y) := fun _ => (tsum_mul_left).symm
      simp_rw [h1]
      rw [← tsum_finset_sum Finset.univ (fun i y => t_u i * ((y i : ℝ) * p u y))
        (fun i _ => (hcoord_sum i).mul_left (t_u i))]
      refine tsum_congr fun y => ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      rfl
    have hdot_sum : Summable (fun y : ZLat d => dotR t_u (zToR y) * p u y) := by
      have hs := summable_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun i (y : ZLat d) => t_u i * ((y i : ℝ) * p u y))
        (fun i _ => (hcoord_sum i).mul_left (t_u i))
      refine hs.congr fun y => ?_
      unfold dotR
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      rfl
    have hpt : ∀ y : ZLat d, m₁ * p u y ≤ dotR t_u (zToR y) * p u y := by
      intro y
      by_cases hy : zToR y ∈ Y
      · exact mul_le_mul_of_nonneg_right (hdot_tu_Y y hy) (hmeasures_nn y).2.2
      · rw [hp_supp_Y y hy, mul_zero, mul_zero]
    rw [hdot_eq]
    calc m₁ = m₁ * (∑' y : ZLat d, p u y) := by rw [hp_norm_eq1, mul_one]
      _ = ∑' y : ZLat d, m₁ * p u y := (tsum_mul_left).symm
      _ ≤ ∑' y : ZLat d, dotR t_u (zToR y) * p u y :=
          Summable.tsum_le_tsum hpt (hp_sum.mul_left m₁) hdot_sum
  have hmean_norm_ge : m₀ ≤ l2NormR (meanZ (p u)) := by
    have h1 : m₁ ≤ (l2NormR ξ₀ + 1) * l2NormR (meanZ (p u)) := by
      calc m₁ ≤ dotR t_u (meanZ (p u)) := hmean_dot_ge
        _ ≤ l2NormR t_u * l2NormR (meanZ (p u)) := (le_abs_self _).trans (abs_dotR_le _ _)
        _ ≤ (l2NormR ξ₀ + 1) * l2NormR (meanZ (p u)) :=
            mul_le_mul_of_nonneg_right htu_norm (l2NormR_nonneg _)
    dsimp [m₀]
    rw [div_le_iff₀ (by linarith [l2NormR_nonneg ξ₀]), mul_comm]
    exact h1
  -- Step 4.3: Uniform lower bound p u γ.y ≥ pieceLB γ for every γ : AIrr Y, and positive covariance
  have hpiece_le_p : ∀ γ : AIrr Y, pieceLB γ ≤ p u γ.y := by
    intro γ
    let blk1 : CutFreeMid Y :=
      { L := [γ]
        I := [0]
        L_pos := le_rfl
        len_eq := rfl
        bound := fun k hk => by
          have hk0 : k = 0 := by simpa using hk
          subst hk0; simp
        no_cut := fun _ hc1 hc2 => by simp at hc2; omega }
    have hd1 : dispMid blk1 = γ.y := by simp [dispMid, blk1, sufDisp]
    have hle_p : weightMid d u t_u blk1 ≤ p u γ.y := by
      have h1 := (hfiber_tails γ.y).2.2.1.le_tsum blk1
        (fun b _ => by split_ifs <;> [exact hwM_nn b; exact le_rfl])
      rwa [ite_eq_left_iff.mpr (fun h => (h hd1).elim)] at h1
    have hexp1 : 1 ≤ Real.exp (dotR t_u (zToR γ.y)) :=
      Real.one_le_exp (hm₁_pos.le.trans (hdot_tu_Y γ.y γ.y_cone))
    have ha_ge : a_cluster d β_min γ.C γ.y ≤ a_cluster d u.1 γ.C γ.y :=
      a_cluster_mono hβ0.le huQ.1 γ.C γ.y
    have hdel_γ := q_inf_deletion_bounds {(0 : ZLat d)} γ.C.verts hβ_u hh_u
      (hq_props ({(0 : ZLat d)} ∪ γ.C.verts) u huQ).1
      (hq_props {(0 : ZLat d)} u huQ).1
      (hq_u_pos {(0 : ZLat d)})
    have hphi_ge : q₀ ^ γ.C.verts.card ≤
        phiTrans d u γ.C.verts ((Hist.base (emptyBL Y)).appendList []) := by
      dsimp [Hist.appendList]
      unfold phiTrans
      rw [emptyBL_hist_verts]
      have hpow_eq : q₀ ^ γ.C.verts.card =
          Real.exp (-2 * (2 * (d : ℝ) * β_max + h_max) * (γ.C.verts.card : ℝ)) := by
        dsimp [q₀]; rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [hpow_eq]
      exact hdel_γ.1
    have hdelta0_ge : b₀ ^ 2 * q₀ ^ γ.C.verts.card ≤
        deltaStep d u γ.C.verts (emptyBL Y) [] 0 := by
      have h1 := ((hdelta_u γ.C.verts γ.zero_mem (fun y hy => (γ.verts_mid y hy).1)).2.2.1
        (emptyBL Y) []).1
      exact (mul_le_mul_of_nonneg_left hphi_ge hε₀_pos.le).trans h1
    have hw1_eq : weightMid d u t_u blk1 =
        Real.exp (dotR t_u (zToR γ.y)) *
          (a_cluster d u.1 γ.C γ.y * deltaStep d u γ.C.verts (emptyBL Y) [] 0) := by
      unfold weightMid
      rw [hd1]
      dsimp [blk1, listMidProdA, midDeltaProd]
      ring
    calc pieceLB γ
        = 1 * (a_cluster d β_min γ.C γ.y * (b₀ ^ 2 * q₀ ^ γ.C.verts.card)) := by
          dsimp [pieceLB]; ring
      _ ≤ Real.exp (dotR t_u (zToR γ.y)) *
            (a_cluster d u.1 γ.C γ.y * deltaStep d u γ.C.verts (emptyBL Y) [] 0) :=
          mul_le_mul hexp1
            (mul_le_mul ha_ge hdelta0_ge
              (mul_nonneg hε₀_pos.le (pow_nonneg hq₀_pos.le _))
              (a_cluster_nonneg hu_pos.1.le _ _))
            (mul_nonneg (a_cluster_nonneg hβ0.le _ _)
              (mul_nonneg hε₀_pos.le (pow_nonneg hq₀_pos.le _)))
            (Real.exp_pos _).le
      _ = weightMid d u t_u blk1 := hw1_eq.symm
      _ ≤ p u γ.y := hle_p
  have hp_γ0_ge : ε_star ≤ p u γ_0.y :=
    (hε_min (pieceLB γ_0) (Finset.mem_insert_self _ _)).trans (hpiece_le_p γ_0)
  have hp_γalt_ge : ∀ r : Fin d, ε_star ≤ p u (γ_alt r).y := fun r =>
    (hε_min (pieceLB (γ_alt r))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r)))).trans
      (hpiece_le_p (γ_alt r))
  -- Covariance quadratic form lower bound
  have hcov_ge : ∀ v : RVec d, c_curv * (l2NormR v) ^ 2 ≤ covQuadZ (p u) v := by
    intro v
    -- Summability of double series in covQuadZ (p u) v
    let F_cov : ZLat d × ZLat d → ℝ := fun q =>
      p u q.1 * p u q.2 * (dotR v (zToR (q.1 - q.2))) ^ 2
    have hF_cov_nn : 0 ≤ F_cov := fun q =>
      mul_nonneg (mul_nonneg (hmeasures_nn q.1).2.2 (hmeasures_nn q.2).2.2) (sq_nonneg _)
    have hF_cov_sum : Summable F_cov := by
      let M_mom : ZLat d → ℝ := fun y => (1 + (l2NormR (zToR y)) ^ 2) * p u y
      have hM_nn : ∀ y, 0 ≤ M_mom y := fun y => mul_nonneg (by positivity) (hmeasures_nn y).2.2
      have hprod_mom : Summable (fun q : ZLat d × ZLat d =>
          (4 * (l2NormR v) ^ 2) * (M_mom q.1 * M_mom q.2)) :=
        (Summable.mul_of_nonneg hmom2_sum hmom2_sum hM_nn hM_nn).mul_left (4 * (l2NormR v) ^ 2)
      refine Summable.of_nonneg_of_le (fun q => hF_cov_nn q) (fun q => ?_) hprod_mom
      have hdiff_norm : l2NormR (zToR (q.1 - q.2)) ≤ l2NormR (zToR q.1) + l2NormR (zToR q.2) := by
        rw [zToR_sub, sub_eq_add_neg]
        exact (l2NormR_add_le _ _).trans_eq (by rw [l2NormR_neg])
      have hcs_sq : (dotR v (zToR (q.1 - q.2))) ^ 2 ≤
          (l2NormR v) ^ 2 * (l2NormR (zToR q.1) + l2NormR (zToR q.2)) ^ 2 := by
        have h1 : |dotR v (zToR (q.1 - q.2))| ≤
            l2NormR v * (l2NormR (zToR q.1) + l2NormR (zToR q.2)) :=
          (abs_dotR_le _ _).trans (mul_le_mul_of_nonneg_left hdiff_norm (l2NormR_nonneg v))
        have h2 : (dotR v (zToR (q.1 - q.2))) ^ 2 ≤
            (l2NormR v * (l2NormR (zToR q.1) + l2NormR (zToR q.2))) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (mul_nonneg (l2NormR_nonneg v)
              (add_nonneg (l2NormR_nonneg _) (l2NormR_nonneg _)))]
            exact h1)
        exact h2.trans_eq (mul_pow _ _ _)
      have hquad : (l2NormR (zToR q.1) + l2NormR (zToR q.2)) ^ 2 ≤
          4 * (1 + (l2NormR (zToR q.1)) ^ 2) * (1 + (l2NormR (zToR q.2)) ^ 2) := by
        nlinarith only [sq_nonneg (l2NormR (zToR q.1) - l2NormR (zToR q.2)),
          sq_nonneg (l2NormR (zToR q.1) * l2NormR (zToR q.2))]
      have hsq_le : (dotR v (zToR (q.1 - q.2))) ^ 2 ≤
          (4 * (l2NormR v) ^ 2) * ((1 + (l2NormR (zToR q.1)) ^ 2) * (1 + (l2NormR (zToR q.2)) ^ 2)) := by
        calc (dotR v (zToR (q.1 - q.2))) ^ 2
            ≤ (l2NormR v) ^ 2 *
                (4 * (1 + (l2NormR (zToR q.1)) ^ 2) * (1 + (l2NormR (zToR q.2)) ^ 2)) :=
              hcs_sq.trans (mul_le_mul_of_nonneg_left hquad (sq_nonneg _))
          _ = _ := by ring
      calc F_cov q
          ≤ p u q.1 * p u q.2 *
              ((4 * (l2NormR v) ^ 2) *
                ((1 + (l2NormR (zToR q.1)) ^ 2) * (1 + (l2NormR (zToR q.2)) ^ 2))) :=
            mul_le_mul_of_nonneg_left hsq_le
              (mul_nonneg (hmeasures_nn q.1).2.2 (hmeasures_nn q.2).2.2)
        _ = (4 * (l2NormR v) ^ 2) * (M_mom q.1 * M_mom q.2) := by dsimp [M_mom]; ring
    rcases (summable_prod_of_nonneg hF_cov_nn).mp hF_cov_sum with ⟨hcov_inner, hcov_outer⟩
    -- Quantitative spanning bound (l2NormR v)^2 ≤ 6 * d * ∑_r (v · Δ_r)^2
    let Δ : Fin d → RVec d := fun r => zToR ((γ_alt r).y - γ_0.y)
    have hγ0_y : γ_0.y = e := rfl
    have hdot_e_sq : (dotR v (zToR e)) ^ 2 = (v i_max) ^ 2 := by
      rcases he_cases with he1 | he2
      · rw [he1, dotR_stdLatBasis]
      · rw [he2, zToR_neg, dotR_neg_right, dotR_stdLatBasis, neg_sq]
    have hdot_fSigned_sq : ∀ k : Fin d, (dotR v (zToR (fSigned k))) ^ 2 = (v k) ^ 2 := by
      intro k; dsimp [fSigned]; split_ifs
      · rw [dotR_stdLatBasis]
      · rw [zToR_neg, dotR_neg_right, dotR_stdLatBasis, neg_sq]
    have himax_sq_le : (v i_max) ^ 2 ≤ 2 * ∑ r : Fin d, (dotR v (Δ r)) ^ 2 := by
      have hΔ_imax : (γ_alt i_max).y = γ_imax.y := by dsimp [γ_alt]; simp only [↓reduceIte]
      by_cases hex : ∃ k : Fin d, k ≠ i_max ∧ ξ₀ k ≠ 0
      · let k := hex.choose
        have hk_ne : k ≠ i_max := hex.choose_spec.1
        have hk_nz : ξ₀ k ≠ 0 := hex.choose_spec.2
        have hy_imax : (γ_alt i_max).y = e + fSigned k := by
          rw [hΔ_imax]; dsimp [γ_imax]; rw [dif_pos hex]; rfl
        have hy_k : (γ_alt k).y = fSigned k := by
          dsimp [γ_alt]; simp only [hk_ne, hk_nz, ↓reduceIte]; rfl
        have hΔ1 : Δ i_max = zToR (fSigned k) := by
          dsimp [Δ]; rw [hy_imax, hγ0_y, add_sub_cancel_left]
        have hΔ2 : Δ k = zToR (fSigned k) - zToR e := by
          dsimp [Δ]; rw [hy_k, hγ0_y, zToR_sub]
        have he_diff : dotR v (zToR e) = dotR v (Δ i_max) - dotR v (Δ k) := by
          rw [hΔ1, hΔ2, dotR_sub_right]; ring
        have hpair_le : (dotR v (Δ i_max)) ^ 2 + (dotR v (Δ k)) ^ 2 ≤
            ∑ r : Fin d, (dotR v (Δ r)) ^ 2 := by
          rw [← Finset.sum_pair hk_ne.symm (f := fun r => (dotR v (Δ r)) ^ 2)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => sq_nonneg _)
        rw [← hdot_e_sq, he_diff]
        nlinarith only [hpair_le, sq_nonneg (dotR v (Δ i_max) + dotR v (Δ k))]
      · have hy_imax : (γ_alt i_max).y = e + e := by
          rw [hΔ_imax]; dsimp [γ_imax]; rw [dif_neg hex]; rfl
        have hΔ1 : Δ i_max = zToR e := by
          dsimp [Δ]; rw [hy_imax, hγ0_y, add_sub_cancel_right]
        have hsingle_le : (dotR v (Δ i_max)) ^ 2 ≤ ∑ r : Fin d, (dotR v (Δ r)) ^ 2 :=
          Finset.single_le_sum (f := fun r => (dotR v (Δ r)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i_max)
        have hsum_nn : 0 ≤ ∑ r : Fin d, (dotR v (Δ r)) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [← hdot_e_sq, ← hΔ1]
        linarith only [hsingle_le, hsum_nn]
    have hcoord_sq_le : ∀ r : Fin d,
        (v r) ^ 2 ≤ 2 * (dotR v (Δ r)) ^ 2 + 2 * (v i_max) ^ 2 := by
      intro r
      by_cases hr : r = i_max
      · subst hr; nlinarith only [sq_nonneg (dotR v (Δ r)), sq_nonneg (v r)]
      · by_cases hzr : ξ₀ r ≠ 0
        · have hy_r : (γ_alt r).y = fSigned r := by
            dsimp [γ_alt]; simp only [hr, hzr, ↓reduceIte]; rfl
          have hΔ_r : Δ r = zToR (fSigned r) - zToR e := by
            dsimp [Δ]; rw [hy_r, hγ0_y, zToR_sub]
          have hfr : dotR v (zToR (fSigned r)) = dotR v (Δ r) + dotR v (zToR e) := by
            rw [hΔ_r, dotR_sub_right]; ring
          rw [← hdot_fSigned_sq r, ← hdot_e_sq, hfr]
          nlinarith only [sq_nonneg (dotR v (Δ r) - dotR v (zToR e))]
        · have hy_r : (γ_alt r).y = e + (e + stdLatBasis r) := by
            dsimp [γ_alt]; simp only [hr, hzr, ↓reduceIte]; rfl
          have hΔ_r : Δ r = zToR e + zToR (stdLatBasis r) := by
            dsimp [Δ]; rw [hy_r, hγ0_y]
            have : e + (e + stdLatBasis r) - e = e + stdLatBasis r := by abel
            rw [this, zToR_add]
          have hvr : v r = dotR v (Δ r) - dotR v (zToR e) := by
            rw [hΔ_r, dotR_add_right, dotR_stdLatBasis]; ring
          rw [← hdot_e_sq]
          conv_lhs => rw [hvr]
          nlinarith only [sq_nonneg (dotR v (Δ r) + dotR v (zToR e))]
    have hnorm_v_le : (l2NormR v) ^ 2 ≤ 6 * (d : ℝ) * ∑ r : Fin d, (dotR v (Δ r)) ^ 2 := by
      have hv_sq : (l2NormR v) ^ 2 = ∑ r : Fin d, (v r) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg (v r))
      have hsum1 : ∑ r : Fin d, (v r) ^ 2 ≤
          2 * (∑ r : Fin d, (dotR v (Δ r)) ^ 2) + 2 * (d : ℝ) * (v i_max) ^ 2 := by
        calc ∑ r : Fin d, (v r) ^ 2
            ≤ ∑ r : Fin d, (2 * (dotR v (Δ r)) ^ 2 + 2 * (v i_max) ^ 2) :=
              Finset.sum_le_sum fun r _ => hcoord_sq_le r
          _ = 2 * (∑ r : Fin d, (dotR v (Δ r)) ^ 2) + 2 * (d : ℝ) * (v i_max) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hsum_nn : 0 ≤ ∑ r : Fin d, (dotR v (Δ r)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [hv_sq]
      nlinarith only [hsum1, himax_sq_le, hd_ge2, hsum_nn]
    -- Relate ∑_r ε_star^2 (v · Δ_r)^2 to 2 * d * covQuadZ (p u) v
    let g_y0 : ZLat d → ℝ := fun y => F_cov (y, γ_0.y)
    have hg_y0_nn : ∀ y, 0 ≤ g_y0 y := fun y => hF_cov_nn (y, γ_0.y)
    have hg_y0_le : ∀ y : ZLat d, g_y0 y ≤ ∑' z : ZLat d, F_cov (y, z) :=
      fun y => (hcov_inner y).le_tsum γ_0.y fun z _ => hF_cov_nn (y, z)
    have hg_y0_sum : Summable g_y0 := Summable.of_nonneg_of_le hg_y0_nn hg_y0_le hcov_outer
    let S_pts : Finset (ZLat d) := (Finset.univ : Finset (Fin d)).image (fun r => (γ_alt r).y)
    have hsum_r_le : ε_star ^ 2 * (∑ r : Fin d, (dotR v (Δ r)) ^ 2) ≤
        2 * (d : ℝ) * covQuadZ (p u) v := by
      have hr_pt : ∀ r : Fin d,
          ε_star ^ 2 * (dotR v (Δ r)) ^ 2 ≤ ∑ y ∈ S_pts, g_y0 y := by
        intro r
        have h1 : ε_star ^ 2 * (dotR v (Δ r)) ^ 2 ≤ g_y0 (γ_alt r).y := by
          dsimp [g_y0, F_cov, Δ]
          have hp_prod : ε_star ^ 2 ≤ p u (γ_alt r).y * p u γ_0.y := by
            rw [sq]
            exact mul_le_mul (hp_γalt_ge r) hp_γ0_ge hε_star_pos.le
              (hmeasures_nn (γ_alt r).y).2.2
          exact mul_le_mul_of_nonneg_right hp_prod (sq_nonneg _)
        have hmem : (γ_alt r).y ∈ S_pts := Finset.mem_image_of_mem _ (Finset.mem_univ r)
        exact h1.trans (Finset.single_le_sum (fun y _ => hg_y0_nn y) hmem)
      have hfin_le_cov : ∑ y ∈ S_pts, g_y0 y ≤ 2 * covQuadZ (p u) v := by
        have h1 : ∑ y ∈ S_pts, g_y0 y ≤ ∑' y : ZLat d, g_y0 y :=
          hg_y0_sum.sum_le_tsum S_pts (fun y _ => hg_y0_nn y)
        have h2 : (∑' y : ZLat d, g_y0 y) ≤ ∑' y : ZLat d, ∑' z : ZLat d, F_cov (y, z) :=
          Summable.tsum_le_tsum hg_y0_le hg_y0_sum hcov_outer
        unfold covQuadZ
        change ∑ y ∈ S_pts, g_y0 y ≤ 2 * ((1 / 2 : ℝ) * ∑' y : ZLat d, ∑' z : ZLat d, F_cov (y, z))
        linarith only [h1, h2]
      calc ε_star ^ 2 * (∑ r : Fin d, (dotR v (Δ r)) ^ 2)
          = ∑ r : Fin d, ε_star ^ 2 * (dotR v (Δ r)) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ _r : Fin d, (∑ y ∈ S_pts, g_y0 y) := Finset.sum_le_sum fun r _ => hr_pt r
        _ = (d : ℝ) * (∑ y ∈ S_pts, g_y0 y) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (d : ℝ) * (2 * covQuadZ (p u) v) :=
            mul_le_mul_of_nonneg_left hfin_le_cov (Nat.cast_nonneg d)
        _ = 2 * (d : ℝ) * covQuadZ (p u) v := by ring
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h12_pos : (0 : ℝ) < 12 * (d : ℝ) ^ 2 := by positivity
    dsimp [c_curv]
    rw [div_mul_eq_mul_div, div_le_iff₀ h12_pos]
    calc ε_star ^ 2 * (l2NormR v) ^ 2
        ≤ ε_star ^ 2 * (6 * (d : ℝ) * ∑ r : Fin d, (dotR v (Δ r)) ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_v_le (sq_nonneg _)
      _ = 6 * (d : ℝ) * (ε_star ^ 2 * ∑ r : Fin d, (dotR v (Δ r)) ^ 2) := by ring
      _ ≤ 6 * (d : ℝ) * (2 * (d : ℝ) * covQuadZ (p u) v) :=
          mul_le_mul_of_nonneg_left hsum_r_le (by positivity)
      _ = covQuadZ (p u) v * (12 * (d : ℝ) ^ 2) := by ring
  exact ⟨hmeasures_nn, hp_norm_eq1, hrenewal_i, htails_ii,
    hρL_tot_ge, hρR_tot_ge, hmean_dot_ge, hmean_norm_ge, hcov_ge⟩

end IsingAnalyticMass
