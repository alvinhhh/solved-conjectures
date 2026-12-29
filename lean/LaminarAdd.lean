import LaminarPart

/-! Adding fresh common approvals to a nonunanimous electorate. -/

noncomputable section
namespace LaminarConsistency
open Finset
open scoped Classical

variable {B C : Type} [Fintype B] [DecidableEq C]
  {A A' : B → Finset C} {p : B → ℕ} {k n : ℕ} {D : Finset C}

private theorem active_relabel (hp : ∀ b, 0 < p b → A' b = A b) :
    active A' p = active A p := by
  ext c
  rw [active_at, active_at]
  constructor
  · rintro ⟨b, hb, hc⟩
    exact ⟨b, hb, (hp b hb) ▸ hc⟩
  · rintro ⟨b, hb, hc⟩
    exact ⟨b, hb, (hp b hb).symm ▸ hc⟩

private theorem LP.relabel {W : Finset C} (h : LP A p k W)
    (hp : ∀ b, 0 < p b → A' b = A b) : LP A' p k W := by
  induction h generalizing A' with
  | leaf hn hk hu hw hs =>
    exact .leaf hn hk (fun b hb => (hp b hb).trans (hu b hb)) hw hs
  | up h hd hf ha _ =>
    exact .up h hd hf (fun b hb => (hp b hb).trans (ha b hb))
  | @join A p q k l W Z h g hd hr ih ig =>
    have hl : ∀ b, 0 < p b → A' b = A b :=
      fun b hb => hp b (by rw [Pi.add_apply]; omega)
    have hr' : ∀ b, 0 < q b → A' b = A b :=
      fun b hb => hp b (by rw [Pi.add_apply]; omega)
    exact .join (ih hl) (ig hr') (by rw [active_relabel hl, active_relabel hr']; exact hd) hr

theorem Split.addOne (h : Split A p k n D) (c : C) (hf : c ∉ D)
    (hp : ∀ b, 0 < p b → A' b = insert c (A b)) :
    Split A' p (k+1) n (insert c D) := by
  have fresh : c ∉ active A p := fun hc => hf (h.inside hc)
  obtain ⟨W, hw⟩ := h.feasible
  refine ⟨⟨⟨insert c W, .up hw h.different fresh hp⟩, h.voters, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := active_at.mp hx
    rw [hp b hb, mem_insert] at hxb
    exact mem_insert.mpr (hxb.imp_right fun hx' => h.inside (active_at.mpr ⟨b, hb, hx'⟩))
  · obtain ⟨x, hx⟩ := h.used
    obtain ⟨b, hb, _⟩ := active_at.mp hx
    exact ⟨c, active_at.mpr ⟨b, hb, by rw [hp b hb]; exact mem_insert_self ..⟩⟩
  · rintro ⟨E, he⟩
    apply h.different
    refine ⟨E.erase c, fun b hb => ?_⟩
    have hc : c ∉ A b := fun hx => fresh (active_at.mpr ⟨b, hb, hx⟩)
    rw [← he b hb, hp b hb, erase_insert hc]

theorem Split.addAll (h : Split A p k n D) (X : Finset C) (hd : Disjoint X D)
    (hp : ∀ b, 0 < p b → A' b = X ∪ A b) :
    Split A' p (k + X.card) n (X ∪ D) := by
  induction X using Finset.induction_on generalizing A' with
  | empty =>
    simp only [empty_union, card_empty, Nat.add_zero] at hp ⊢
    obtain ⟨W, hw⟩ := h.feasible
    have ha := active_relabel hp
    refine ⟨⟨⟨W, hw.relabel hp⟩, h.voters, ha.symm ▸ h.inside, ha.symm ▸ h.used⟩, ?_⟩
    rintro ⟨E, he⟩
    exact h.different ⟨E, fun b hb => (hp b hb).symm.trans (he b hb)⟩
  | @insert c X hc ih =>
    obtain ⟨hf, hd'⟩ := disjoint_insert_left.mp hd
    have hs := ih (A' := fun b => X ∪ A b) hd' (fun _ _ => rfl)
    rw [card_insert_of_notMem hc, ← Nat.add_assoc, insert_union]
    exact hs.addOne c (by simp [hc, hf]) (fun b hb => by rw [hp b hb, insert_union])


end LaminarConsistency
end
