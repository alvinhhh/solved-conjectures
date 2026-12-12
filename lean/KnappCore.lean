import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega

/-! Feasibility, ranks, and the first increase in rank outside the singleton restriction. -/
namespace Knapp

variable {α : Type*} [DecidableEq α]

structure IntervalGreedoid (α : Type*) [DecidableEq α] where
  feasible : Finset α → Prop
  empty : feasible ∅
  accessible : ∀ A, feasible A → A.Nonempty → ∃ e ∈ A, feasible (A.erase e)
  augment : ∀ A B, feasible A → feasible B → B.card < A.card →
    ∃ e ∈ A, e ∉ B ∧ feasible (insert e B)
  interval : ∀ A B C e, feasible A → feasible B → feasible C →
    A ⊆ B → B ⊆ C → e ∉ C → feasible (insert e A) →
    feasible (insert e C) → feasible (insert e B)

/-- The interval axiom plus feasible singletons gives heredity. -/
theorem hereditary_of_singletons (G : IntervalGreedoid α)
    (hs : ∀ F e, G.feasible F → e ∈ F → G.feasible {e}) :
    ∀ F, G.feasible F → ∀ A, A ⊆ F → G.feasible A := by
  intro F
  refine Finset.strongInductionOn F ?_
  intro F ih hF A hAF
  by_cases hFe : F = ∅
  · subst F
    have : A = ∅ := Finset.subset_empty.mp hAF
    simpa [this] using G.empty
  · have hFn : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
    obtain ⟨e, heF, hdel⟩ := G.accessible F hF hFn
    have hcard : F.erase e ⊂ F := Finset.erase_ssubset heF
    have hsmall : ∀ B, B ⊆ F.erase e → G.feasible B := ih (F.erase e) hcard hdel
    by_cases heA : e ∈ A
    · have hsub : A.erase e ⊆ F.erase e := Finset.erase_subset_erase e hAF
      have hbase := hsmall (A.erase e) hsub
      have hsingle := hs F e hF heF
      have hwhole : G.feasible (insert e (F.erase e)) := by
        simpa [Finset.insert_erase heF] using hF
      have hresult := G.interval ∅ (A.erase e) (F.erase e) e G.empty hbase hdel
        (Finset.empty_subset _) hsub (Finset.notMem_erase e F) hsingle hwhole
      simpa [Finset.insert_erase heA] using hresult
    · apply hsmall A
      intro a ha
      exact Finset.mem_erase.mpr ⟨by intro h; subst a; exact heA ha, hAF ha⟩

/-- A larger feasible subset of U ∪ J must unlock an element of J from
    any maximum feasible subset B of U. This uses only augmentation. -/
theorem larger_iff_unlock (G : IntervalGreedoid α) (U J B : Finset α)
    (hB : G.feasible B) (hBU : B ⊆ U)
    (hmax : ∀ C, G.feasible C → C ⊆ U → C.card ≤ B.card)
    (hdis : Disjoint U J) :
    (∃ C, G.feasible C ∧ C ⊆ U ∪ J ∧ B.card < C.card) ↔
      ∃ e ∈ J, G.feasible (insert e B) := by
  constructor
  · rintro ⟨C, hC, hCU, hlt⟩
    obtain ⟨e, heC, heB, hext⟩ := G.augment C B hC hB hlt
    have heUJ := hCU heC
    rcases Finset.mem_union.mp heUJ with heU | heJ
    · have hsub : insert e B ⊆ U := Finset.insert_subset heU hBU
      have hle := hmax (insert e B) hext hsub
      have hcard : (insert e B).card = B.card + 1 := Finset.card_insert_of_notMem heB
      omega
    · exact ⟨e, heJ, hext⟩
  · rintro ⟨e, heJ, hext⟩
    have heU : e ∉ U := by
      intro heU
      exact Finset.disjoint_left.mp hdis heU heJ
    have heB : e ∉ B := fun h => heU (hBU h)
    refine ⟨insert e B, hext, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haB
      · exact Finset.mem_union_right U heJ
      · exact Finset.mem_union_left J (hBU haB)
    · rw [Finset.card_insert_of_notMem heB]
      omega

/-- Feasible subsets of a finite set. -/
noncomputable def feasibleWithin (G : IntervalGreedoid α) (U : Finset α) : Finset (Finset α) :=
  by classical exact U.powerset.filter G.feasible

noncomputable def rank (G : IntervalGreedoid α) (U : Finset α) : Nat :=
  (feasibleWithin G U).sup Finset.card

def IsBasis (G : IntervalGreedoid α) (B U : Finset α) : Prop :=
  G.feasible B ∧ B ⊆ U ∧ ∀ C, G.feasible C → C ⊆ U → C.card ≤ B.card

@[simp] theorem mem_feasibleWithin (G : IntervalGreedoid α) (B U : Finset α) :
    B ∈ feasibleWithin G U ↔ B ⊆ U ∧ G.feasible B := by
  classical
  simp [feasibleWithin]

theorem feasibleWithin_nonempty (G : IntervalGreedoid α) (U : Finset α) :
    (feasibleWithin G U).Nonempty := by
  refine ⟨∅, ?_⟩
  exact (mem_feasibleWithin G ∅ U).mpr ⟨Finset.empty_subset _, G.empty⟩

theorem card_le_rank (G : IntervalGreedoid α) {B U : Finset α}
    (hB : G.feasible B) (hBU : B ⊆ U) : B.card ≤ rank G U := by
  exact Finset.le_sup ((mem_feasibleWithin G B U).mpr ⟨hBU, hB⟩)

theorem rank_le_card (G : IntervalGreedoid α) (U : Finset α) : rank G U ≤ U.card := by
  apply Finset.sup_le
  intro B hB
  exact Finset.card_le_card ((mem_feasibleWithin G B U).mp hB).1

theorem rank_mono (G : IntervalGreedoid α) {U V : Finset α} (hUV : U ⊆ V) :
    rank G U ≤ rank G V := by
  apply Finset.sup_le
  intro B hB
  obtain ⟨hBU, hBF⟩ := (mem_feasibleWithin G B U).mp hB
  exact card_le_rank G hBF (hBU.trans hUV)

theorem rank_eq_card (G : IntervalGreedoid α) {B : Finset α} (hB : G.feasible B) :
    rank G B = B.card := by
  exact Nat.le_antisymm (rank_le_card G B) (card_le_rank G hB (Finset.Subset.refl _))

theorem exists_basis (G : IntervalGreedoid α) (U : Finset α) : ∃ B, IsBasis G B U := by
  classical
  obtain ⟨B, hB, heq⟩ := Finset.exists_mem_eq_sup (feasibleWithin G U)
    (feasibleWithin_nonempty G U) Finset.card
  obtain ⟨hBU, hBF⟩ := (mem_feasibleWithin G B U).mp hB
  refine ⟨B, hBF, hBU, ?_⟩
  intro C hC hCU
  have hle := card_le_rank G hC hCU
  simpa [rank, heq] using hle

theorem IsBasis.card_eq_rank (G : IntervalGreedoid α) {B U : Finset α}
    (hB : IsBasis G B U) : B.card = rank G U := by
  apply Nat.le_antisymm (card_le_rank G hB.1 hB.2.1)
  apply Finset.sup_le
  intro C hC
  obtain ⟨hCU, hCF⟩ := (mem_feasibleWithin G C U).mp hC
  exact hB.2.2 C hCF hCU

noncomputable def basis (G : IntervalGreedoid α) (U : Finset α) : Finset α :=
  Classical.choose (exists_basis G U)

theorem basis_spec (G : IntervalGreedoid α) (U : Finset α) : IsBasis G (basis G U) U :=
  Classical.choose_spec (exists_basis G U)

noncomputable def singletons (G : IntervalGreedoid α) (E : Finset α) : Finset α :=
  by classical exact E.filter (fun e => G.feasible {e})

noncomputable def contractionRank (G : IntervalGreedoid α) (_A B U : Finset α) : Nat :=
  rank G (B ∪ U) - B.card

theorem rank_zero_iff_no_singletons (G : IntervalGreedoid α) (U : Finset α) :
    rank G U = 0 ↔ ∀ e ∈ U, ¬G.feasible {e} := by
  constructor
  · intro hr e heU he
    have hle := card_le_rank G he (Finset.singleton_subset_iff.mpr heU)
    simp only [Finset.card_singleton, hr] at hle
    omega
  · intro hs
    obtain ⟨B, hB⟩ := exists_basis G U
    have hBR := IsBasis.card_eq_rank G hB
    by_contra hr
    have hpos : 0 < B.card := by omega
    obtain ⟨e, heB, _, hsingle⟩ := G.augment B ∅ hB.1 G.empty (by simpa using hpos)
    exact hs e (hB.2.1 heB) (by simpa using hsingle)

theorem rank_unlock_iff (G : IntervalGreedoid α) (U J B : Finset α)
    (hB : IsBasis G B U) (hdis : Disjoint U J) :
    rank G U < rank G (U ∪ J) ↔ ∃ e ∈ J, G.feasible (insert e B) := by
  rw [← larger_iff_unlock G U J B hB.1 hB.2.1 hB.2.2 hdis]
  constructor
  · intro hlt
    obtain ⟨C, hC⟩ := exists_basis G (U ∪ J)
    exact ⟨C, hC.1, hC.2.1, by
      rw [IsBasis.card_eq_rank G hB, IsBasis.card_eq_rank G hC]
      exact hlt⟩
  · rintro ⟨C, hC, hCU, hlt⟩
    have hle := card_le_rank G hC hCU
    rw [IsBasis.card_eq_rank G hB] at hlt
    omega

def restriction (G : IntervalGreedoid α) (S : Finset α) : IntervalGreedoid α where
  feasible X := G.feasible X ∧ X ⊆ S
  empty := ⟨G.empty, Finset.empty_subset _⟩
  accessible A hA hn := by
    obtain ⟨e, heA, he⟩ := G.accessible A hA.1 hn
    exact ⟨e, heA, he, (Finset.erase_subset e A).trans hA.2⟩
  augment A B hA hB hlt := by
    obtain ⟨e, heA, heB, he⟩ := G.augment A B hA.1 hB.1 hlt
    exact ⟨e, heA, heB, he, Finset.insert_subset (hA.2 heA) hB.2⟩
  interval A B C e hA hB hC hAB hBC heC heA heC' := by
    refine ⟨G.interval A B C e hA.1 hB.1 hC.1 hAB hBC heC heA.1 heC'.1, ?_⟩
    exact (Finset.insert_subset_insert e hBC).trans heC'.2

theorem singleton_restriction_hereditary (G : IntervalGreedoid α) (E : Finset α) :
    ∀ F, (restriction G (singletons G E)).feasible F →
      ∀ A, A ⊆ F → (restriction G (singletons G E)).feasible A := by
  classical
  apply hereditary_of_singletons
  intro F e hF heF
  have heS : e ∈ singletons G E := hF.2 heF
  have heG : G.feasible {e} := (Finset.mem_filter.mp heS).2
  exact ⟨heG, Finset.singleton_subset_iff.mpr heS⟩

theorem rank_restriction (G : IntervalGreedoid α) (S U : Finset α) (hUS : U ⊆ S) :
    rank (restriction G S) U = rank G U := by
  classical
  unfold rank
  congr 1
  ext B
  rw [mem_feasibleWithin, mem_feasibleWithin]
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · intro h
    exact ⟨h.1, h.2, h.1.trans hUS⟩

theorem exists_basis_superset (G : IntervalGreedoid α) (U B : Finset α)
    (hBF : G.feasible B) (hBU : B ⊆ U) :
    ∃ D, IsBasis G D U ∧ B ⊆ D := by
  classical
  let fs := (feasibleWithin G U).filter (fun D => B ⊆ D)
  have hBmem : B ∈ fs := by
    simp only [fs, Finset.mem_filter, mem_feasibleWithin]
    exact ⟨⟨hBU, hBF⟩, Finset.Subset.refl _⟩
  obtain ⟨D, hDmem, hDsup⟩ := Finset.exists_mem_eq_sup fs ⟨B, hBmem⟩ Finset.card
  obtain ⟨hDold, hBD⟩ := Finset.mem_filter.mp hDmem
  obtain ⟨hDU, hDF⟩ := (mem_feasibleWithin G D U).mp hDold
  refine ⟨D, ⟨hDF, hDU, ?_⟩, hBD⟩
  intro C hCF hCU
  by_contra hn
  have hlt : D.card < C.card := Nat.lt_of_not_ge hn
  obtain ⟨e, heC, heD, heF⟩ := G.augment C D hCF hDF hlt
  have heMem : insert e D ∈ fs := by
    simp only [fs, Finset.mem_filter, mem_feasibleWithin]
    exact ⟨⟨Finset.insert_subset (hCU heC) hDU, heF⟩,
      hBD.trans (Finset.subset_insert _ _)⟩
  have hle : (insert e D).card ≤ fs.sup Finset.card := Finset.le_sup heMem
  rw [hDsup, Finset.card_insert_of_notMem heD] at hle
  omega

/-- A basis of W extends to a basis of U without using new elements of W,
    when all feasible subsets inside S are hereditary. -/
theorem basis_extension_avoids (G : IntervalGreedoid α) (S U W B : Finset α)
    (hUS : U ⊆ S) (hWU : W ⊆ U) (hB : IsBasis G B W)
    (hher : ∀ D, G.feasible D → D ⊆ S → ∀ A, A ⊆ D → G.feasible A) :
    ∃ D, IsBasis G D U ∧ D ⊆ B ∪ (U \ W) := by
  obtain ⟨D, hD, hBD⟩ := exists_basis_superset G U B hB.1 (hB.2.1.trans hWU)
  refine ⟨D, hD, ?_⟩
  intro e heD
  by_cases heB : e ∈ B
  · exact Finset.mem_union_left _ heB
  · apply Finset.mem_union_right
    apply Finset.mem_sdiff.mpr
    refine ⟨hD.2.1 heD, ?_⟩
    intro heW
    have hext : G.feasible (insert e B) :=
      hher D hD.1 (hD.2.1.trans hUS) (insert e B) (Finset.insert_subset heD hBD)
    have hle := hB.2.2 (insert e B) hext (Finset.insert_subset heW hB.2.1)
    rw [Finset.card_insert_of_notMem heB] at hle
    omega

/-- The only contraction-rank comparison required at the first discrepancy.
    No closure axiom is assumed. -/
theorem basis_threshold (G : IntervalGreedoid α) (S U W B J : Finset α)
    (hUS : U ⊆ S) (hWU : W ⊆ U) (hB : IsBasis G B W)
    (hher : ∀ D, G.feasible D → D ⊆ S → ∀ A, A ⊆ D → G.feasible A)
    (hdis : Disjoint U J) :
    rank G U < rank G ((B ∪ (U \ W)) ∪ J) ↔
      rank G U < rank G (U ∪ J) := by
  obtain ⟨D, hD, hDX⟩ := basis_extension_avoids G S U W B hUS hWU hB hher
  let X := B ∪ (U \ W)
  have hXU : X ⊆ U := Finset.union_subset (hB.2.1.trans hWU) Finset.sdiff_subset
  have hDb : IsBasis G D X := ⟨hD.1, hDX, fun C hC hCX => hD.2.2 C hC (hCX.trans hXU)⟩
  have hEq : rank G X = rank G U :=
    (IsBasis.card_eq_rank G hDb).symm.trans (IsBasis.card_eq_rank G hD)
  have hdisX : Disjoint X J := Finset.disjoint_left.mpr (fun _ ha hJ =>
    Finset.disjoint_left.mp hdis (hXU ha) hJ)
  change rank G U < rank G (X ∪ J) ↔ _
  calc
    rank G U < rank G (X ∪ J) ↔ rank G X < rank G (X ∪ J) := by rw [hEq]
    _ ↔ ∃ e ∈ J, G.feasible (insert e D) := rank_unlock_iff G X J D hDb hdisX
    _ ↔ rank G U < rank G (U ∪ J) := (rank_unlock_iff G U J D hD hdis).symm

theorem basis_threshold_eq (G : IntervalGreedoid α) (S U W B J : Finset α)
    (hUS : U ⊆ S) (hWU : W ⊆ U) (hB : IsBasis G B W)
    (hher : ∀ D, G.feasible D → D ⊆ S → ∀ A, A ⊆ D → G.feasible A)
    (hdis : Disjoint U J) :
    rank G ((B ∪ (U \ W)) ∪ J) = rank G U ↔
      rank G (U ∪ J) = rank G U := by
  have hiff := basis_threshold G S U W B J hUS hWU hB hher hdis
  obtain ⟨D, hD, hDX⟩ := basis_extension_avoids G S U W B hUS hWU hB hher
  have hDXJ : D ⊆ (B ∪ (U \ W)) ∪ J := hDX.trans (Finset.subset_union_left)
  have hle1 := card_le_rank G hD.1 hDXJ
  rw [IsBasis.card_eq_rank G hD] at hle1
  have hle2 := rank_mono G (Finset.subset_union_left : U ⊆ U ∪ J)
  omega

theorem basis_of_rank_eq (G : IntervalGreedoid α) {B U V : Finset α}
    (hB : IsBasis G B U) (hUV : U ⊆ V) (hr : rank G U = rank G V) : IsBasis G B V := by
  refine ⟨hB.1, hB.2.1.trans hUV, ?_⟩
  intro C hC hCV
  have hle := card_le_rank G hC hCV
  rw [← hr, ← IsBasis.card_eq_rank G hB] at hle
  exact hle

theorem rank_insert_gt_iff (G : IntervalGreedoid α) (U B : Finset α) (e : α)
    (hB : IsBasis G B U) :
    rank G U < rank G (insert e U) ↔ e ∉ B ∧ G.feasible (insert e B) := by
  constructor
  · intro hr
    obtain ⟨C, hC⟩ := exists_basis G (insert e U)
    have hlt : B.card < C.card := by
      rw [IsBasis.card_eq_rank G hB, IsBasis.card_eq_rank G hC]
      exact hr
    obtain ⟨d, hdC, hdB, hdF⟩ := G.augment C B hC.1 hB.1 hlt
    have hdnotU : d ∉ U := by
      intro hdU
      have hle := hB.2.2 (insert d B) hdF (Finset.insert_subset hdU hB.2.1)
      rw [Finset.card_insert_of_notMem hdB] at hle
      omega
    have hde : d = e := (Finset.mem_insert.mp (hC.2.1 hdC)).resolve_right hdnotU
    simpa [hde] using And.intro hdB hdF
  · rintro ⟨heB, heF⟩
    have hle := card_le_rank G heF (Finset.insert_subset_insert e hB.2.1)
    rw [Finset.card_insert_of_notMem heB, IsBasis.card_eq_rank G hB] at hle
    omega

noncomputable def unlocked (G : IntervalGreedoid α) (N U : Finset α) : Finset α :=
  by classical exact N.filter (fun e => rank G U < rank G (insert e U))

noncomputable def closure (G : IntervalGreedoid α) (S U : Finset α) : Finset α :=
  by classical exact S.filter (fun e => rank G (insert e U) = rank G U)

@[simp] theorem mem_unlocked (G : IntervalGreedoid α) (N U : Finset α) (e : α) :
    e ∈ unlocked G N U ↔ e ∈ N ∧ rank G U < rank G (insert e U) := by
  classical
  simp [unlocked]

@[simp] theorem mem_closure (G : IntervalGreedoid α) (S U : Finset α) (e : α) :
    e ∈ closure G S U ↔ e ∈ S ∧ rank G (insert e U) = rank G U := by
  classical
  simp [closure]

theorem subset_closure (G : IntervalGreedoid α) {S U : Finset α} (hUS : U ⊆ S) :
    U ⊆ closure G S U := by
  intro e heU
  exact (mem_closure G S U e).mpr ⟨hUS heU, by rw [Finset.insert_eq_of_mem heU]⟩

theorem closure_subset (G : IntervalGreedoid α) (S U : Finset α) : closure G S U ⊆ S := by
  intro e he
  exact ((mem_closure G S U e).mp he).1

theorem unlocked_eq_of_rank_eq (G : IntervalGreedoid α) (N U V : Finset α)
    (hUV : U ⊆ V) (hr : rank G U = rank G V) : unlocked G N U = unlocked G N V := by
  classical
  obtain ⟨B, hB⟩ := exists_basis G U
  have hBV := basis_of_rank_eq G hB hUV hr
  ext e
  simp only [mem_unlocked, rank_insert_gt_iff G U B e hB, rank_insert_gt_iff G V B e hBV]

theorem closure_eq_of_rank_eq (G : IntervalGreedoid α) (S U V : Finset α)
    (hUV : U ⊆ V) (hr : rank G U = rank G V) : closure G S U = closure G S V := by
  classical
  obtain ⟨B, hB⟩ := exists_basis G U
  have hBV := basis_of_rank_eq G hB hUV hr
  ext e
  have hiff : (rank G U < rank G (insert e U)) ↔ (rank G V < rank G (insert e V)) := by
    rw [rank_insert_gt_iff G U B e hB, rank_insert_gt_iff G V B e hBV]
  simp only [mem_closure]
  have hleU := rank_mono G (Finset.subset_insert e U)
  have hleV := rank_mono G (Finset.subset_insert e V)
  constructor
  · rintro ⟨heS, heq⟩
    refine ⟨heS, ?_⟩
    omega
  · rintro ⟨heS, heq⟩
    refine ⟨heS, ?_⟩
    omega

theorem rank_closure (G : IntervalGreedoid α) (S U : Finset α) (hUS : U ⊆ S) :
    rank G (closure G S U) = rank G U := by
  obtain ⟨B, hB⟩ := exists_basis G U
  have hBC : B ⊆ closure G S U := hB.2.1.trans (subset_closure G hUS)
  have hb : IsBasis G B (closure G S U) := by
    refine ⟨hB.1, hBC, ?_⟩
    intro C hC hCC
    by_contra hn
    have hlt : B.card < C.card := Nat.lt_of_not_ge hn
    obtain ⟨e, heC, heB, heF⟩ := G.augment C B hC hB.1 hlt
    have heq := ((mem_closure G S U e).mp (hCC heC)).2
    have hgt := (rank_insert_gt_iff G U B e hB).mpr ⟨heB, heF⟩
    omega
  exact (IsBasis.card_eq_rank G hb).symm.trans (IsBasis.card_eq_rank G hB)

theorem closure_idem (G : IntervalGreedoid α) (S U : Finset α) (hUS : U ⊆ S) :
    closure G S (closure G S U) = closure G S U :=
  (closure_eq_of_rank_eq G S U (closure G S U) (subset_closure G hUS)
    (rank_closure G S U hUS).symm).symm

def HereditaryOn (G : IntervalGreedoid α) (E : Finset α) : Prop :=
  ∀ F, G.feasible F → F ⊆ E → ∀ A, A ⊆ F → G.feasible A

theorem nonhereditary_witness (G : IntervalGreedoid α) (E : Finset α)
    (hn : ¬HereditaryOn G E) :
    ∃ F, G.feasible F ∧ F ⊆ E ∧ ∃ e ∈ F, ¬G.feasible {e} := by
  classical
  by_contra hno
  apply hn
  intro F hF hFE A hAF
  have hs : ∀ D e, (restriction G E).feasible D → e ∈ D →
      (restriction G E).feasible {e} := by
    intro D e hD heD
    have heF : G.feasible {e} := by
      by_contra hne
      exact hno ⟨D, hD.1, hD.2, e, heD, hne⟩
    exact ⟨heF, Finset.singleton_subset_iff.mpr (hD.2 heD)⟩
  exact (hereditary_of_singletons (restriction G E) hs F ⟨hF, hFE⟩ A hAF).1

theorem exists_unlock_of_nonhereditary (G : IntervalGreedoid α) (E : Finset α)
    (hn : ¬HereditaryOn G E) :
    ∃ U, U ⊆ singletons G E ∧ (unlocked G (E \ singletons G E) U).Nonempty := by
  classical
  obtain ⟨F, hF, hFE, e, heF, he⟩ := nonhereditary_witness G E hn
  let S := singletons G E
  let U := F ∩ S
  let J := F \ S
  have heNS : e ∉ S := by
    intro heS
    exact he (Finset.mem_filter.mp heS).2
  have hUS : U ⊆ S := Finset.inter_subset_right
  have hUF : U ⊆ F := Finset.inter_subset_left
  have hUFne : U ≠ F := by
    intro heq
    have heU : e ∈ U := heq.symm ▸ heF
    exact heNS (Finset.mem_inter.mp heU).2
  have hcard : U.card < F.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hUF, hUFne⟩)
  have hunion : U ∪ J = F := by
    ext d
    by_cases hdS : d ∈ S <;> simp [U, J, hdS]
  have hgt : rank G U < rank G (U ∪ J) := by
    rw [hunion, rank_eq_card G hF]
    exact Nat.lt_of_le_of_lt (rank_le_card G U) hcard
  have hdis : Disjoint U J := Finset.disjoint_left.mpr (by
    intro d hdU hdJ
    exact (Finset.mem_sdiff.mp hdJ).2 (hUS hdU))
  obtain ⟨B, hB⟩ := exists_basis G U
  obtain ⟨d, hdJ, hdext⟩ := (rank_unlock_iff G U J B hB hdis).mp hgt
  have hdN : d ∈ E \ S :=
    Finset.mem_sdiff.mpr ⟨hFE (Finset.mem_sdiff.mp hdJ).1, (Finset.mem_sdiff.mp hdJ).2⟩
  have hdB : d ∉ B := fun hd => (Finset.mem_sdiff.mp hdJ).2 (hUS (hB.2.1 hd))
  refine ⟨U, hUS, d, ?_⟩
  exact (mem_unlocked G (E \ S) U d).mpr
    ⟨hdN, (rank_insert_gt_iff G U B d hB).mpr ⟨hdB, hdext⟩⟩

theorem exists_minimal_unlocking_flat (G : IntervalGreedoid α) (E : Finset α)
    (hn : ¬HereditaryOn G E) :
    ∃ k F, 0 < k ∧ k < rank G E ∧ F ⊆ singletons G E ∧
      closure G (singletons G E) F = F ∧ rank G F = k ∧
      (unlocked G (E \ singletons G E) F).Nonempty ∧
      ∀ U, U ⊆ singletons G E → (unlocked G (E \ singletons G E) U).Nonempty →
        k ≤ rank G U := by
  classical
  let S := singletons G E
  let N := E \ S
  have hS : S ⊆ E := Finset.filter_subset _ _
  have hp : ∃ k, ∃ U, U ⊆ S ∧ rank G U = k ∧ (unlocked G N U).Nonempty := by
    obtain ⟨U, hUS, hu⟩ := exists_unlock_of_nonhereditary G E hn
    exact ⟨rank G U, U, hUS, rfl, hu⟩
  let k := Nat.find hp
  obtain ⟨U, hUS, hrU, hu⟩ := Nat.find_spec hp
  let F := closure G S U
  have hFS : F ⊆ S := closure_subset G S U
  have hrF : rank G F = k := (rank_closure G S U hUS).trans hrU
  have hUF : U ⊆ F := subset_closure G hUS
  have hUF_rank : rank G U = rank G F := (rank_closure G S U hUS).symm
  have huF : (unlocked G N F).Nonempty := by
    rw [← unlocked_eq_of_rank_eq G N U F hUF hUF_rank]
    exact hu
  obtain ⟨e, he⟩ := huF
  obtain ⟨heN, hegt⟩ := (mem_unlocked G N F e).mp he
  have heE : e ∈ E := (Finset.mem_sdiff.mp heN).1
  have heNS : e ∉ S := (Finset.mem_sdiff.mp heN).2
  have hpos : 0 < k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    obtain ⟨B, hB⟩ := exists_basis G F
    have hBc : B.card = 0 := (IsBasis.card_eq_rank G hB).trans (hrF.trans hk0)
    have hBe : B = ∅ := Finset.card_eq_zero.mp hBc
    have heF := ((rank_insert_gt_iff G F B e hB).mp hegt).2
    have hesingle : G.feasible {e} := by simpa [hBe] using heF
    exact heNS (Finset.mem_filter.mpr ⟨heE, hesingle⟩)
  have hklt : k < rank G E := by
    have hsub : insert e F ⊆ E := Finset.insert_subset heE (hFS.trans hS)
    have hle := rank_mono G hsub
    rw [hrF] at hegt
    omega
  refine ⟨k, F, hpos, hklt, hFS, closure_idem G S U hUS, hrF, ?_, ?_⟩
  · exact ⟨e, he⟩
  · intro V hVS hv
    exact Nat.find_min' hp ⟨V, hVS, rfl, hv⟩

#print axioms hereditary_of_singletons
#print axioms larger_iff_unlock
#print axioms exists_basis
#print axioms IsBasis.card_eq_rank
#print axioms rank_zero_iff_no_singletons
#print axioms rank_unlock_iff
#print axioms singleton_restriction_hereditary
#print axioms rank_restriction
#print axioms exists_basis_superset
#print axioms basis_extension_avoids
#print axioms basis_threshold
#print axioms basis_threshold_eq
#print axioms rank_insert_gt_iff
#print axioms unlocked_eq_of_rank_eq
#print axioms closure_eq_of_rank_eq
#print axioms rank_closure
#print axioms closure_idem
#print axioms exists_unlock_of_nonhereditary
#print axioms exists_minimal_unlocking_flat

end Knapp
