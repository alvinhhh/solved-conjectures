import LaminarModel
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace LaminarConsistency
open Finset
open scoped Classical

variable {B C : Type} [Fintype B] [DecidableEq C]
  {A : B → Finset C} {p q : B → ℕ} {k l : ℕ} {W Z : Finset C}

private theorem mem_active_iff {c : C} :
    c ∈ active A p ↔ ∃ b, 0 < p b ∧ c ∈ A b := by
  simp [active]

private theorem pop_add : pop (p + q) = pop p + pop q := by
  simp [pop, sum_add_distrib]

private theorem occupied_of_pop (hn : 0 < pop p) : ∃ b, 0 < p b := by
  by_contra! hz
  have he : pop p = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hz i)
  exact hn.ne' he

theorem LP.properties (h : LP A p k W) :
    0 < pop p ∧ W ⊆ active A p ∧ W.card = k := by
  induction h with
  | @leaf A p k W D hn _ hu hw hs =>
    refine ⟨hn, ?_, hs⟩
    obtain ⟨b, hb⟩ := occupied_of_pop hn
    intro c hc
    exact mem_active_iff.mpr ⟨b, hb, by rw [hu b hb]; exact hw hc⟩
  | @up A A' p k W c _ _ hf ha ih =>
    obtain ⟨hn, hw, hs⟩ := ih
    refine ⟨hn, ?_, by rw [card_insert_of_notMem (fun h => hf (hw h)), hs]⟩
    intro d hd
    rcases mem_insert.mp hd with rfl | hd
    · obtain ⟨b, hb⟩ := occupied_of_pop hn
      exact mem_active_iff.mpr ⟨b, hb, by rw [ha b hb]; exact mem_insert_self ..⟩
    · obtain ⟨b, hb, hd'⟩ := mem_active_iff.mp (hw hd)
      exact mem_active_iff.mpr ⟨b, hb, by rw [ha b hb]; exact mem_insert_of_mem hd'⟩
  | join _ _ hd _ ih ig =>
    obtain ⟨hn, hw, hs⟩ := ih
    obtain ⟨_, hz, ht⟩ := ig
    refine ⟨by rw [pop_add]; exact Nat.add_pos_left hn _, ?_, ?_⟩
    · intro c hc
      rcases mem_union.mp hc with hc | hc
      · obtain ⟨b, hb, hc'⟩ := mem_active_iff.mp (hw hc)
        exact mem_active_iff.mpr ⟨b, Nat.add_pos_left hb _, hc'⟩
      · obtain ⟨b, hb, hc'⟩ := mem_active_iff.mp (hz hc)
        exact mem_active_iff.mpr ⟨b, Nat.add_pos_right _ hb, hc'⟩
    · rw [card_union_of_disjoint (Disjoint.mono hw hz hd), hs, ht]

private theorem supp_of_all {c : C} (hc : ∀ b, 0 < p b → c ∈ A b) :
    supp A p c = pop p := by
  apply sum_congr rfl
  intro b _
  by_cases hb : 0 < p b
  · simp [hc b hb]
  · simp [Nat.eq_zero_of_not_pos hb]

private theorem supp_join {c : C} (hd : Disjoint (active A p) (active A q))
    (hc : c ∈ active A p) : supp A (p + q) c = supp A p c := by
  apply sum_congr rfl
  intro i _
  by_cases hi : c ∈ A i
  · have hq : q i = 0 := Nat.eq_zero_of_not_pos fun h =>
      disjoint_left.mp hd hc (mem_active_iff.mpr ⟨i, h, hi⟩)
    simp [hi, hq]
  · simp [hi]

private theorem payment_join (hn : 0 < pop p) (hz : Z ⊆ active A q)
    (hd : Disjoint (active A p) (active A q)) (hr : pop p * l = pop q * k)
    {b : B} (hb : 0 < p b) {w : C → ℕ} {D : ℕ}
    (hw : ∀ c ∈ A b, supp A (p + q) c * w c = D)
    (ih : (∀ c ∈ A b, supp A p c * w c = D) →
      pop p * (∑ c ∈ W ∩ A b, w c) = k * D) :
    pop (p + q) * (∑ c ∈ (W ∪ Z) ∩ A b, w c) = (k + l) * D := by
  have ha : A b ⊆ active A p := fun _ hc => mem_active_iff.mpr ⟨b, hb, hc⟩
  have he : (W ∪ Z) ∩ A b = W ∩ A b := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp
      (Disjoint.mono hz ha hd.symm), union_empty]
  have hp := ih fun c hc => by rw [← supp_join hd (ha hc)]; exact hw c hc
  rw [he, pop_add]
  apply Nat.eq_of_mul_eq_mul_left hn
  rw [Nat.mul_left_comm, hp, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_mul,
    Nat.mul_add, hr]

theorem LP.payment (h : LP A p k W) (b : B) (hb : 0 < p b) (w : C → ℕ) (D : ℕ)
    (hw : ∀ c ∈ A b, supp A p c * w c = D) :
    pop p * (∑ c ∈ W ∩ A b, w c) = k * D := by
  induction h generalizing b w D with
  | @leaf A p k W S _ _ hu hs hk =>
    have hsub : W ⊆ A b := by rw [hu b hb]; exact hs
    rw [inter_eq_left.mpr hsub, mul_sum]
    calc
      _ = ∑ _c ∈ W, D := by
        apply sum_congr rfl
        intro c hc
        have ha : ∀ i, 0 < p i → c ∈ A i := fun i hi => by rw [hu i hi]; exact hs hc
        rw [← supp_of_all ha, hw c (hsub hc)]
      _ = k * D := by rw [sum_const, smul_eq_mul, hk]
  | @up A A' p k W c h _ hf ha ih =>
    have hc : c ∉ W := fun hc => hf (h.properties.2.1 hc)
    have hall : ∀ i, 0 < p i → c ∈ A i := fun i hi => by
      rw [ha i hi]; exact mem_insert_self ..
    have hnew := hw c (hall b hb)
    rw [supp_of_all hall] at hnew
    have hold : ∀ d ∈ A' b, supp A' p d * w d = D := by
      intro d hd
      have hne : d ≠ c := by
        rintro rfl
        exact hf (mem_active_iff.mpr ⟨b, hb, hd⟩)
      have he : supp A' p d = supp A p d := by
        apply sum_congr rfl
        intro i _
        by_cases hi : 0 < p i
        · simp [ha i hi, hne]
        · simp [Nat.eq_zero_of_not_pos hi]
      rw [he]
      exact hw d (by rw [ha b hb]; exact mem_insert_of_mem hd)
    have he : insert c W ∩ A b = insert c (W ∩ A' b) := by
      rw [ha b hb]
      ext d
      simp only [mem_insert, mem_inter]
      exact or_and_left.symm
    rw [he, sum_insert (fun h => hc (mem_inter.mp h).1), Nat.mul_add,
      hnew, ih b hb w D hold, Nat.succ_mul, Nat.add_comm]
  | @join A p q k l W Z h g hd hr ih ig =>
    rcases Nat.add_pos_iff_pos_or_pos.mp (show 0 < p b + q b from hb) with hp | hq
    · exact payment_join h.properties.1 g.properties.2.1 hd hr hp hw (ih b hp w D)
    · rw [add_comm p q] at hw ⊢
      rw [union_comm W Z, add_comm k l]
      exact payment_join g.properties.1 h.properties.2.1 hd.symm hr.symm hq hw (ig b hq w D)


end LaminarConsistency
