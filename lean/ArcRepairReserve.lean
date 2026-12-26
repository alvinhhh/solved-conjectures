import ArcRepairSwap

set_option autoImplicit false

namespace ArcRepair

variable {V W : Type*} {A : Digraph V} {B : Digraph W}

def Digraph.Isolated (A : Digraph V) (x : V) : Prop := ∀ w, ¬ A.Adj x w

/-- Exactly one incident directed arc, in either orientation. -/
structure Digraph.Leaf (A : Digraph V) (x y : V) : Prop where
  incident : A.Adj x y
  single : ¬ (A.arc x y ∧ A.arc y x)
  parent : ∀ w, A.Adj x w → w = y

variable {f : V ≃ W} {a b p v y z : V}

/-- Every coincidence touching a leaf also touches its parent. -/
theorem Digraph.Leaf.transfer (hz : A.Leaf z p) (h : Covers A B f z) :
    Covers A B f p := by
  intro c d hc
  rcases h c d hc with rfl | rfl
  · exact .inr (hz.parent d (.inl hc.1))
  · exact .inl (hz.parent c (.inr hc.1))

namespace Scheme

variable {L : Scheme A B}

theorem free_of_marked_neighbor (hz : L.marked z) (hp : A.Adj z p) : L.Free p := by
  constructor
  · intro he
    subst p
    exact L.apart z hz hp.symm
  · intro hm
    exact hp.elim (L.independent z p hz hm) (L.independent p z hm hz)

theorem free_parent (hx : A.Leaf L.x y) : L.Free y := by
  refine ⟨?_, fun hm => L.apart y hm hx.incident⟩
  intro he
  subst y
  exact hx.incident.elim (A.loopless _) (A.loopless _)

/-- For a single marked neighbor, match the direction of its leaf arc to
the missing target direction. More marked neighbors require the full Safe test. -/
theorem leaf_parent_safe_iff (hz : L.marked z) (hl : A.Leaf z p)
    (only : ∀ w, L.marked w → A.Adj p w → w = z) :
    L.Safe p ↔ (A.arc z p ∧ ¬ B.arc (L.pin z) L.u) ∨
      (A.arc p z ∧ ¬ B.arc L.u (L.pin z)) := by
  constructor
  · intro h
    rcases hl.incident with ha | ha
    · exact .inl ⟨ha, (h z hz).2 ha⟩
    · exact .inr ⟨ha, (h z hz).1 ha⟩
  · intro h w hw
    constructor
    · intro ha
      obtain rfl := only w hw (.inl ha)
      exact h.elim (fun g => (hl.single ⟨g.1, ha⟩).elim) And.right
    · intro ha
      obtain rfl := only w hw (.inr ha)
      exact h.elim And.right (fun g => (hl.single ⟨ha, g.1⟩).elim)

/-- For a leaf reserve only its parent can obstruct the vacated position. -/
theorem reserve_leaf_iff (hx : A.Leaf L.x y) (f : V ≃ W) (v : V) :
    L.ReserveOK f v ↔ Clear A B L.x y (f v) (f y) := by
  refine ⟨fun h => h y, ?_⟩
  intro h w
  constructor
  · intro ha
    obtain rfl := hx.parent w (.inl ha)
    exact h.1 ha
  · intro ha
    obtain rfl := hx.parent w (.inr ha)
    exact h.2 ha

theorem reserve_in_iff (hx : A.Leaf L.x y) (hin : A.arc y L.x) (f : V ≃ W) (v : V) :
    L.ReserveOK f v ↔ ¬ B.arc (f y) (f v) := by
  rw [reserve_leaf_iff hx]
  exact ⟨fun h => h.2 hin, fun h => ⟨fun ha => (hx.single ⟨ha, hin⟩).elim, fun _ => h⟩⟩

theorem reserve_out_iff (hx : A.Leaf L.x y) (hout : A.arc L.x y) (f : V ≃ W) (v : V) :
    L.ReserveOK f v ↔ ¬ B.arc (f v) (f y) := by
  rw [reserve_leaf_iff hx]
  exact ⟨fun h => h.1 hout, fun h => ⟨fun _ => h, fun ha => (hx.single ⟨hout, ha⟩).elim⟩⟩

theorem parent_eligible (hx : A.Leaf L.x y) (hy : L.Safe y) (f : V ≃ W) :
    L.Eligible f y := by
  refine ⟨hy, (reserve_leaf_iff hx f y).mpr ?_⟩
  exact ⟨fun _ => B.loopless _, fun _ => B.loopless _⟩

/-- The parent itself can move. The exchanged arc uses u and the parent's
old free image, which are nonadjacent by the prescription. -/
theorem Prescribed.move_parent (hf : L.Prescribed f) (hx : A.Leaf L.x y)
    (hy : L.Safe y) (hc : Covers A B f y) : Packs A B (exchange f L.x y) :=
  (hf.exchange_iff y).mpr ⟨hc, parent_eligible hx hy f⟩

/-- A marker is automatically safe. Only the reserve at its pin needs testing. -/
theorem Prescribed.swap_marker_iff (hf : L.Prescribed f) (hz : L.marked z)
    (hc : Covers A B f z) :
    Packs A B (exchange f L.x z) ↔ ∀ w, Clear A B L.x w (L.pin z) (f w) := by
  rw [hf.exchange_iff, and_iff_right hc, Eligible, and_iff_right (marked_safe hz),
    ReserveOK, hf.2 z hz]

/-- A coincidence at any marker can instead be repaired by moving the free
endpoint when both local tests there pass. All pins then stay fixed. -/
theorem Prescribed.transfer_to_free (hf : L.Prescribed f) (hz : L.marked z)
    (hc : Sole A B f z p ∨ Sole A B f p z) (hp : L.Safe p) (hr : L.ReserveOK f p) :
    L.Free p ∧ Packs A B (exchange f L.x p) ∧
      ∀ w, L.marked w → exchange f L.x p w = L.pin w := by
  have hzp : A.Adj z p := hc.elim (fun h => .inl h.1.1) (fun h => .inr h.1.1)
  have hcover : Covers A B f p :=
    hc.elim (fun h => h.covers (.inr rfl)) (fun h => h.covers (.inl rfl))
  have hfree := free_of_marked_neighbor hz hzp
  refine ⟨hfree, (hf.exchange_iff p).mpr ⟨hcover, hp, hr⟩, ?_⟩
  intro w hw
  have hwp : w ≠ p := fun e => hfree.2 (e ▸ hw)
  exact (exchange_fixed f (marked_ne hw) hwp).trans (hf.2 w hw)

/-- In the orientation y → x, the two choices at a prescribed leaf are
tested by specific target arcs. This includes the shared-parent case p = y. -/
theorem Prescribed.leaf_moves (hf : L.Prescribed f) (hx : A.Leaf L.x y)
    (hin : A.arc y L.x) (hz : L.marked z) (hl : A.Leaf z p) (hc : Covers A B f z) :
    (Packs A B (exchange f L.x z) ↔ ¬ B.arc (f y) (L.pin z)) ∧
    (Packs A B (exchange f L.x p) ↔ L.Safe p ∧ ¬ B.arc (f y) (f p)) := by
  constructor
  · rw [hf.exchange_iff, and_iff_right hc, Eligible, and_iff_right (marked_safe hz),
      reserve_in_iff hx hin, hf.2 z hz]
  · rw [hf.exchange_iff, and_iff_right (hl.transfer hc), Eligible, reserve_in_iff hx hin]

/-- Only free arcs need the independence hypothesis. -/
def UnsafeIndependent (L : Scheme A B) : Prop :=
  ∀ c d, L.Free c → L.Free d → ¬ L.Safe c → ¬ L.Safe d → ¬ A.arc c d

theorem Prescribed.safe_endpoint (hf : L.Prescribed f) (hi : L.UnsafeIndependent)
    (hc : Coincides A B f a b) : L.Safe a ∨ L.Safe b := by
  by_cases ha : L.Safe a
  · exact .inl ha
  by_cases hb : L.Safe b
  · exact .inr hb
  obtain ⟨ax, bx⟩ := hf.ends_ne hc
  exact (hi a b ⟨ax, fun h => ha (marked_safe h)⟩
    ⟨bx, fun h => hb (marked_safe h)⟩ ha hb hc.1).elim

theorem isolated_ok (hx : A.Isolated L.x) (f : V ≃ W) (v : V) :
    L.ReserveOK f v :=
  fun w => ⟨fun ha => (hx w (.inl ha)).elim, fun ha => (hx w (.inr ha)).elim⟩

theorem Prescribed.swap_isolate (hf : L.Prescribed f) (hx : A.Isolated L.x)
    (hi : L.UnsafeIndependent) (h : Sole A B f a b) :
    Packs A B (exchange f L.x a) ∨ Packs A B (exchange f L.x b) := by
  rcases hf.safe_endpoint hi h.1 with ha | hb
  · exact .inl ((hf.single_iff h (.inl rfl)).mpr ⟨ha, isolated_ok hx f a⟩)
  · exact .inr ((hf.single_iff h (.inr rfl)).mpr ⟨hb, isolated_ok hx f b⟩)

end Scheme

end ArcRepair

#print axioms ArcRepair.Scheme.leaf_parent_safe_iff
#print axioms ArcRepair.Scheme.Prescribed.move_parent
#print axioms ArcRepair.Scheme.Prescribed.swap_marker_iff
#print axioms ArcRepair.Scheme.Prescribed.transfer_to_free
#print axioms ArcRepair.Scheme.Prescribed.leaf_moves
#print axioms ArcRepair.Scheme.Prescribed.swap_isolate
