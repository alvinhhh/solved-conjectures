import OuterGraph

namespace PeripheralCut

open SimpleGraph

variable {A : Type} [Fintype A]

private theorem survives (D : Finset (Vertex A)) (hD : D.card < Fintype.card A)
    (g : A → Vertex A) (hg : Function.Injective g) : ∃ a, g a ∉ D := by
  classical
  by_contra! h
  have hsub : Finset.univ.image g ⊆ D := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact h a
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ] at hc
  exact (Nat.not_le_of_lt hD) hc

omit [Fintype A] in
private theorem linked_reachable (f : A → Tag) (D : Finset (Vertex A))
    {r s : Room} {a b : A}
    (ha : Sum.inr (r, a) ∉ D) (hb : Sum.inr (s, b) ∉ D) (hrs : link r s) :
    ((graph f).induce {v | v ∉ D}).Reachable
      ⟨Sum.inr (r, a), ha⟩ ⟨Sum.inr (s, b), hb⟩ := by
  by_cases h : Sum.inr (r, a) = (Sum.inr (s, b) : Vertex A)
  · have he : (⟨Sum.inr (r, a), ha⟩ : {v : Vertex A // v ∉ D}) =
        ⟨Sum.inr (s, b), hb⟩ := Subtype.ext h
    rw [he]
  · exact (show ((graph f).induce {v | v ∉ D}).Adj
        ⟨Sum.inr (r, a), ha⟩ ⟨Sum.inr (s, b), hb⟩ from ⟨h, hrs⟩).reachable

omit [Fintype A] in
private theorem internal_to_core (f : A → Tag) (D : Finset (Vertex A))
    (c : Room → A) (hc : ∀ r, Sum.inr (r, c r) ∉ D)
    (r : Room) (a : A) (ha : Sum.inr (r, a) ∉ D) :
    ((graph f).induce {v | v ∉ D}).Reachable
      ⟨Sum.inr (r, a), ha⟩
      ⟨Sum.inr ((r.1, 0, false), c (r.1, 0, false)), hc _⟩ := by
  rcases r with ⟨side, i, leaf⟩
  cases leaf with
  | false =>
      exact linked_reachable f D ha (hc _) (by simp [link])
  | true =>
      exact (linked_reachable f D ha (hc (side, i, false)) (by simp [link])).trans
        (linked_reachable f D (hc (side, i, false)) (hc (side, 0, false))
          (by simp [link]))

private theorem near_on_side (t : Tag) (side : Bool) :
    ∃ r : Room, r.1 = side ∧ near t r := by
  rcases t with ⟨sign, i⟩
  cases sign with
  | false =>
      by_cases hi : i = 0
      · exact ⟨(side, 1, false), rfl, by simp [near, hi]⟩
      · exact ⟨(side, 0, false), rfl, by simpa [near] using Ne.symm hi⟩
  | true => exact ⟨(side, i, true), rfl, by simp [near]⟩

omit [Fintype A] in
private theorem terminal_to_core (f : A → Tag) (D : Finset (Vertex A))
    (c : Room → A) (hc : ∀ r, Sum.inr (r, c r) ∉ D)
    (a : A) (ha : Sum.inl a ∉ D) (side : Bool) :
    ((graph f).induce {v | v ∉ D}).Reachable
      ⟨Sum.inl a, ha⟩
      ⟨Sum.inr ((side, 0, false), c (side, 0, false)), hc _⟩ := by
  obtain ⟨r, hrs, hn⟩ := near_on_side (f a) side
  have he : ((graph f).induce {v | v ∉ D}).Adj
      ⟨Sum.inl a, ha⟩ ⟨Sum.inr (r, c r), hc r⟩ := by
    exact ⟨by simp, hn⟩
  have hi := internal_to_core f D c hc r (c r) (hc r)
  rw [hrs] at hi
  exact he.reachable.trans hi

theorem robust (f : A → Tag) (hf : Function.Surjective f) :
    connectedAt (graph f) (Fintype.card A) := by
  classical
  obtain ⟨a, _⟩ := hf (false, 0)
  have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨a⟩
  constructor
  · simp only [Vertex, Room, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    omega
  · intro D hD
    have room_survives : ∀ r : Room, ∃ b : A, Sum.inr (r, b) ∉ D := by
      intro r
      exact survives D hD (fun b => Sum.inr (r, b)) (by
        intro b b' h
        exact (Prod.mk.inj (Sum.inr.inj h)).2)
    choose c hc using room_survives
    obtain ⟨b, hb⟩ := survives D hD Sum.inl Sum.inl_injective
    have hall : ∀ v : {x : Vertex A // x ∉ D},
        ((graph f).induce {x | x ∉ D}).Reachable v ⟨Sum.inl b, hb⟩ := by
      rintro ⟨v, hv⟩
      cases v with
      | inl x =>
          exact (terminal_to_core f D c hc x hv false).trans
            (terminal_to_core f D c hc b hb false).symm
      | inr p =>
          rcases p with ⟨r, x⟩
          exact (internal_to_core f D c hc r x hv).trans
            (terminal_to_core f D c hc b hb r.1).symm
    exact { preconnected := fun u v => (hall u).trans (hall v).symm,
            nonempty := ⟨⟨Sum.inl b, hb⟩⟩ }

private theorem walk_invariant {V : Type} {G : SimpleGraph V} (p : V → Bool)
    (hp : ∀ {u v}, G.Adj u v → p u = p v) {u v : V} (w : G.Walk u v) :
    p u = p v := by
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hp h).trans ih

private def side_bit : Vertex A → Bool
  | .inl _ => false
  | .inr (r, _) => r.1

theorem separate [DecidableEq A] (f : A → Tag) (hf : Function.Surjective f) :
    ¬ remains (graph f) (Finset.univ.image (Sum.inl : A → Vertex A)) := by
  classical
  let D := Finset.univ.image (Sum.inl : A → Vertex A)
  have hp : ∀ {u v : {x : Vertex A // x ∉ D}},
      ((graph f).induce {x | x ∉ D}).Adj u v → side_bit u.val = side_bit v.val := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    cases u with
    | inl a => exact (hu (by simp [D])).elim
    | inr p =>
      cases v with
      | inl a => exact (hv (by simp [D])).elim
      | inr q => exact h.2.1
  obtain ⟨a, _⟩ := hf (false, 0)
  let u : {x : Vertex A // x ∉ D} := ⟨Sum.inr ((false, 0, false), a), by simp [D]⟩
  let v : {x : Vertex A // x ∉ D} := ⟨Sum.inr ((true, 0, false), a), by simp [D]⟩
  intro hconn
  change ((graph f).induce {x | x ∉ D}).Connected at hconn
  obtain ⟨w⟩ := hconn u v
  have h := walk_invariant (fun x => side_bit x.val) hp w
  change false = true at h
  cases h

end PeripheralCut

#print axioms PeripheralCut.robust
#print axioms PeripheralCut.separate
