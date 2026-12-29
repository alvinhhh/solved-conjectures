import RankCapacity
import RankQuota
import RankPlaces

/-! The two committees have complete assignments. To check any prefix
of any ballot, bound the number of voters supporting an outside name who
have yet to reach the name to which they are assigned. -/

set_option autoImplicit false
noncomputable section
namespace RankElection
open scoped Classical
open RankCuts Finset

variable {s : ℕ} {P : Poll s}

private theorem fiber (f : Voter s → Voter s) (hf : Function.Injective f)
    (a : Row s → Name s) (ha : Function.Injective a)
    (y : Name s) (T : Finset (Voter s)) (ht : ∀ v ∈ T, a (f v).1 = y) :
    T.card ≤ quota s := by
  have hi : Set.InjOn (fun v => (f v).2) (T : Set (Voter s)) := by
    intro v hv w hw he
    exact hf (Prod.ext (ha ((ht v hv).trans (ht w hw).symm)) he)
  have hc := card_le_univ (T.image fun v => (f v).2)
  rwa [card_image_iff.mpr hi, spot_card] at hc

private theorem upper_row (v : Voter s) : rowPos v ≤ finish s := by
  unfold rowPos
  split <;> omega

private theorem upper_next (v : Voter s) : nextPos v ≤ finish s := by
  unfold nextPos
  rcases zone v with _ | (_ | i)
  · exact Nat.zero_le _
  · exact le_rfl
  · exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right _ _)

theorem Layout.rows_assignment (h : Layout P) (hs : 1 ≤ s) :
    Assignment P (quota s) (rows s) (fun v => rowName v.1) := by
  refine ⟨fun v => mem_image.mpr ⟨v.1,mem_univ _,rfl⟩,
    fiber id Function.injective_id rowName (fun _ _ he => Sum.inl.inj (Sum.inl.inj he)), ?_⟩
  intro d x hx T ht
  by_cases hn : T.Nonempty
  · obtain ⟨v,hv⟩ := hn
    have hd := (le_of_not_gt fun ha => (ht v hv).2 (h.row_approved v ha)).trans (upper_row v)
    have hp (w : Voter s) (hw : w ∈ T) : zone w = none := by
      by_contra hc
      have ht' : (P w x).val < d := (ht w hw).1
      exact (ht w hw).2 (h.row_approved w (by simp [rowPos, hc]; omega))
    apply Nat.lt_succ_of_le
    rcases x with (j | (j | t)) | ⟨u,i⟩
    · exact (hx (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).elim
    · exact (h.pool_next hd j T fun w hw => ⟨hp w hw,(ht w hw).1⟩).trans (by omega)
    · exact h.test_bound hd t T none fun w hw => ⟨hp w hw,(ht w hw).1⟩
    · exact (h.pad_bound hd u i T fun w hw => (ht w hw).1).trans (by omega)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, quota]
    omega

theorem Layout.next_assignment (h : Layout P) (hs : 1 ≤ s) :
    Assignment P (quota s) (nexts s) (fun v => nextName (dest v)) := by
  have hi : Function.Injective (rotate (s := s)) :=
    Function.LeftInverse.injective rotate_twice
  refine ⟨fun v => mem_image.mpr ⟨dest v,mem_univ _,rfl⟩,
    fiber rotate hi nextName (fun _ _ he => Sum.inl.inj (Sum.inr.inj (Sum.inl.inj he))), ?_⟩
  intro d x hx T ht
  by_cases hn : T.Nonempty
  · obtain ⟨v,hv⟩ := hn
    have late (w : Voter s) (hw : w ∈ T) : d ≤ nextPos w :=
      le_of_not_gt fun ha => (ht w hw).2 (h.next_approved w ha)
    have hd := (late v hv).trans (upper_next v)
    have out (w : Voter s) (hw : w ∈ T) : zone w ≠ none := by
      intro he
      have ht' : (P w x).val < d := (ht w hw).1
      have he' := late w hw
      rw [nextPos, he] at he'
      exact (Nat.not_lt_zero _) (ht'.trans_le he')
    apply Nat.lt_succ_of_le
    rcases x with (j | (j | t)) | ⟨u,i⟩
    · exact nonpool_row T j fun w hw =>
        ⟨((h.row (Nat.le_succ_of_le hd) w j).mp (ht w hw).1).1.symm, out w hw⟩
    · exact (hx (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).elim
    · have hl := ((h.probe (Nat.le_succ_of_le hd) v t).mp (ht v hv).1).2
      have hd' := (testPos_range t).1.trans_lt hl
      have hz (w : Voter s) (hw : w ∈ T) : zone w = some none := by
        have he := late w hw
        rcases e : zone w with _ | (_ | i)
        · exact (out w hw e).elim
        · rfl
        · simp [nextPos, e] at he
          omega
      refine (h.test_bound hd t T (some none) fun w hw => ⟨hz w hw,(ht w hw).1⟩).trans ?_
      rw [cap]
      cases side t.1 <;> simp only [special] <;> omega
    · exact (h.pad_bound hd u i T fun w hw => (ht w hw).1).trans (by omega)
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty, quota]
    omega

end RankElection
