import RankAxioms
import Mathlib.Data.Finset.Card

set_option autoImplicit false

namespace RankElection

theorem assignment_pjr {V C : Type} [Fintype C] {P : Profile V C} {q : ℕ}
    {W : Finset C} {f : V → C} (h : Assignment P q W f) : PJR P q W := by
  classical
  intro r ℓ S x _ hsize hx htop
  obtain ⟨hmem, hquota, hlost⟩ := h
  -- Remove one assignment fiber at a time. With no voices left, every
  -- remaining voter ranks the assigned name outside the prefix.
  have bound : ∀ (A : Finset C) (T : Finset V), T ⊆ S →
      (∀ v ∈ T, Top P v r (f v) → f v ∈ A) → T.card < (A.card + 1) * q := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro T hsub hcover
      rw [Finset.card_empty, zero_add, one_mul]
      exact hlost r x hx T fun v hv =>
        ⟨htop v (hsub hv), fun ht => Finset.notMem_empty _ (hcover v hv ht)⟩
    | @insert y A hy ih =>
      intro T hsub hcover
      have hle : (T.filter fun v => f v = y).card ≤ q :=
        hquota y (T.filter fun v => f v = y) fun v hv => (Finset.mem_filter.mp hv).2
      have hlt : (T.filter fun v => f v ≠ y).card < (A.card + 1) * q := by
        apply ih
        · intro v hv
          exact hsub (Finset.mem_filter.mp hv).1
        · intro v hv ht
          obtain ⟨hvT, hne⟩ := Finset.mem_filter.mp hv
          exact (Finset.mem_insert.mp (hcover v hvT ht)).resolve_left hne
      have hsplit : (T.filter fun v => f v = y).card +
          (T.filter fun v => f v ≠ y).card = T.card := by
        apply Finset.card_filter_add_card_filter_not
      rw [← hsplit, Finset.card_insert_of_notMem hy, Nat.add_mul (A.card + 1) 1 q,
        one_mul, Nat.add_comm ((A.card + 1) * q) q]
      exact add_lt_add_of_le_of_lt hle hlt
  have hbound := bound (voices P W S r) S (Finset.Subset.refl S) (by
    intro v hv ht
    unfold voices
    exact Finset.mem_filter.mpr ⟨hmem v, v, hv, ht⟩)
  apply le_of_not_gt
  intro hlt
  have hmul := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hlt)
  exact (not_lt_of_ge (hmul.trans hsize)) hbound

theorem pjr_jr {V C : Type} [Fintype C] {P : Profile V C} {q : ℕ}
    {W : Finset C} (hq : 0 < q) (h : PJR P q W) : JR P q 1 W := by
  classical
  intro r S x htop hnone
  rw [one_mul]
  apply Nat.cast_lt.mpr
  apply lt_of_not_ge
  intro hsize
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le hq hsize)
  have hx : x ∉ W := fun hxW => hnone v hv x hxW (htop v hv)
  have hpos := h r 1 S x le_rfl (by rwa [one_mul]) hx htop
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  unfold voices at hy
  obtain ⟨hyW, u, hu, ht⟩ := Finset.mem_filter.mp hy
  exact hnone u hu y hyW ht

end RankElection
