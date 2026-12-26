import ArcRepairReserve
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace ArcRepair

variable {V W : Type*} {A : Digraph V} {B : Digraph W} {f : V ≃ W} {a b y z p v : V}

namespace Scheme

/-- A concrete clash at a marked position after moving v to u, or at the
new position of x against one of its old neighbors. -/
def Blocked (L : Scheme A B) (f : V ≃ W) (v : V) : Prop :=
  (∃ z, L.marked z ∧ ((A.arc v z ∧ B.arc L.u (L.pin z)) ∨
    (A.arc z v ∧ B.arc (L.pin z) L.u))) ∨
  (∃ w, (A.arc L.x w ∧ B.arc (f v) (f w)) ∨ (A.arc w L.x ∧ B.arc (f w) (f v)))

variable {L : Scheme A B}

theorem unblocked_iff (L : Scheme A B) (f : V ≃ W) (v : V) :
    ¬ L.Blocked f v ↔ L.Eligible f v := by
  simp only [Blocked, not_or, not_exists, not_and, Eligible, Safe, ReserveOK, Clear]

theorem blocked_in_iff (hx : A.Leaf L.x y) (hin : A.arc y L.x) (f : V ≃ W) (v : V) :
    L.Blocked f v ↔ (L.Safe v → B.arc (f y) (f v)) := by
  rw [← not_iff_not, L.unblocked_iff, Eligible, reserve_in_iff hx hin, not_imp]

end Scheme

variable [Fintype V]

/-- Count ordered source arcs, including opposite arcs separately. -/
noncomputable def coincidences (A : Digraph V) (B : Digraph W) (f : V ≃ W) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e => Coincides A B f e.1 e.2

theorem mem_coincidences : (a, b) ∈ coincidences A B f ↔ Coincides A B f a b := by
  simp [coincidences]

theorem empty_iff_packs : coincidences A B f = ∅ ↔ Packs A B f := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h c d ha hb
    exact h (c, d) (mem_coincidences.mpr ⟨ha, hb⟩)
  · rintro hp ⟨c, d⟩ h
    obtain ⟨ha, hb⟩ := mem_coincidences.mp h
    exact hp c d ha hb

theorem singleton_iff_sole : coincidences A B f = {(a, b)} ↔ Sole A B f a b := by
  constructor
  · intro h
    constructor
    · apply mem_coincidences.mp
      rw [h]
      exact Finset.mem_singleton_self _
    · intro c d hc
      have hm := mem_coincidences.mpr hc
      rw [h, Finset.mem_singleton] at hm
      exact Prod.mk.inj hm
  · intro h
    apply Finset.ext
    rintro ⟨c, d⟩
    rw [mem_coincidences, Finset.mem_singleton]
    exact ⟨fun hc => Prod.ext (h.2 c d hc).1 (h.2 c d hc).2, fun he => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact h.1⟩

namespace Scheme

/-- One extra unit exactly when both endpoints of the coincidence are blocked. -/
noncomputable def extras (L : Scheme A B) (f : V ≃ W) : Finset (V × V) := by
  classical
  exact (coincidences A B f).filter fun e => L.Blocked f e.1 ∧ L.Blocked f e.2

noncomputable def cost (L : Scheme A B) (f : V ≃ W) : ℕ :=
  (coincidences A B f).card + (L.extras f).card

variable {L : Scheme A B}

theorem mem_extras : (a, b) ∈ L.extras f ↔
    Coincides A B f a b ∧ L.Blocked f a ∧ L.Blocked f b := by
  classical
  rw [extras, Finset.mem_filter, mem_coincidences]

/-- In the orientation y → x, every safe endpoint of a charged arc must
receive an arc from the image of y. -/
theorem extra_in_iff (hx : A.Leaf L.x y) (hin : A.arc y L.x) :
    (a, b) ∈ L.extras f ↔ Coincides A B f a b ∧
      (L.Safe a → B.arc (f y) (f a)) ∧ (L.Safe b → B.arc (f y) (f b)) := by
  rw [mem_extras, blocked_in_iff hx hin, blocked_in_iff hx hin]

/-- With a safe parent, an extra charge involves three distinct images. -/
theorem extra_distinct (hx : A.Leaf L.x y) (hy : L.Safe y) (h : (a, b) ∈ L.extras f) :
    f a ≠ f b ∧ f a ≠ f y ∧ f b ≠ f y := by
  obtain ⟨hc, ha, hb⟩ := mem_extras.mp h
  have hny := (L.unblocked_iff f y).mpr (parent_eligible hx hy f)
  refine ⟨?_, fun he => hny (f.injective he ▸ ha), fun he => hny (f.injective he ▸ hb)⟩
  intro he
  exact B.loopless (f b) (he ▸ hc.2)

/-- At a marker the first obstruction is compulsory. The other endpoint is
free, and when safe it forces the second target arc as well. -/
theorem Prescribed.marked_extra (hf : L.Prescribed f) (hx : A.Leaf L.x y)
    (hin : A.arc y L.x) (hz : L.marked z) (h : (z, p) ∈ L.extras f ∨ (p, z) ∈ L.extras f) :
    L.Free p ∧ B.arc (f y) (L.pin z) ∧ (L.Safe p → B.arc (f y) (f p)) := by
  rw [← hf.2 z hz]
  rcases h with h | h
  · obtain ⟨hc, hz', hp⟩ := (extra_in_iff hx hin).mp h
    exact ⟨free_of_marked_neighbor hz (.inl hc.1), hz' (marked_safe hz), hp⟩
  · obtain ⟨hc, hp, hz'⟩ := (extra_in_iff hx hin).mp h
    exact ⟨free_of_marked_neighbor hz (.inr hc.1), hz' (marked_safe hz), hp⟩

theorem Prescribed.isolated_cost (hf : L.Prescribed f) (hx : A.Isolated L.x)
    (hi : L.UnsafeIndependent) : L.cost f = (coincidences A B f).card := by
  have he : L.extras f = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨c, d⟩ h
    obtain ⟨hc, ha, hb⟩ := mem_extras.mp h
    rcases hf.safe_endpoint hi hc with h | h
    · exact (L.unblocked_iff f c).mpr ⟨h, isolated_ok hx f c⟩ ha
    · exact (L.unblocked_iff f d).mpr ⟨h, isolated_ok hx f d⟩ hb
  rw [cost, he, Finset.card_empty, Nat.add_zero]

theorem Prescribed.single_cost_iff (hf : L.Prescribed f) (h : Sole A B f a b) :
    L.cost f < 2 ↔ Packs A B (exchange f L.x a) ∨ Packs A B (exchange f L.x b) := by
  classical
  rw [hf.single_iff h (.inl rfl), hf.single_iff h (.inr rfl),
    ← L.unblocked_iff, ← L.unblocked_iff, cost, extras, singleton_iff_sole.mpr h,
    Finset.filter_singleton]
  by_cases ha : L.Blocked f a <;> by_cases hb : L.Blocked f b <;> simp [ha, hb]

/-- The cost detects the zero-coincidence and one-repair outcomes exactly. -/
theorem Prescribed.cost_lt_two_iff (hf : L.Prescribed f) :
    L.cost f < 2 ↔ Packs A B f ∨ ∃ c d, Sole A B f c d ∧
      (Packs A B (exchange f L.x c) ∨ Packs A B (exchange f L.x d)) := by
  constructor
  · intro h
    by_cases hz : (coincidences A B f).card = 0
    · exact .inl (empty_iff_packs.mp (Finset.card_eq_zero.mp hz))
    have ho : (coincidences A B f).card = 1 := by
      unfold cost at h
      omega
    obtain ⟨⟨c, d⟩, he⟩ := Finset.card_eq_one.mp ho
    have hs := singleton_iff_sole.mp he
    exact .inr ⟨c, d, hs, (hf.single_cost_iff hs).mp h⟩
  · rintro (hp | ⟨c, d, hs, hr⟩)
    · simp [cost, extras, empty_iff_packs.mpr hp]
    · exact (hf.single_cost_iff hs).mpr hr

/-- The strict integer inequality expresses an average below two without
division. Distinct indices may specify the same bijection. -/
theorem repair_of_average {ι : Type*} (I : Finset ι) (F : ι → V ≃ W)
    (hp : ∀ i ∈ I, L.Prescribed (F i))
    (havg : ∑ i ∈ I, L.cost (F i) < 2 * I.card) :
    ∃ i ∈ I, Packs A B (F i) ∨ ∃ c d, Sole A B (F i) c d ∧
      (Packs A B (exchange (F i) L.x c) ∨ Packs A B (exchange (F i) L.x d)) := by
  have hsum : ∑ i ∈ I, L.cost (F i) < ∑ _i ∈ I, (2 : ℕ) := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    exact havg
  obtain ⟨i, hi, h⟩ := Finset.exists_lt_of_sum_lt hsum
  exact ⟨i, hi, (hp i hi).cost_lt_two_iff.mp h⟩

/-- Existence of a packing from the two local counts alone. -/
theorem packing_of_average {ι : Type*} (I : Finset ι) (F : ι → V ≃ W)
    (hp : ∀ i ∈ I, L.Prescribed (F i))
    (havg : ∑ i ∈ I, L.cost (F i) < 2 * I.card) :
    ∃ g : V ≃ W, Packs A B g := by
  obtain ⟨i, _, hpack | ⟨c, d, _, hc | hd⟩⟩ := repair_of_average I F hp havg
  · exact ⟨F i, hpack⟩
  · exact ⟨exchange (F i) L.x c, hc⟩
  · exact ⟨exchange (F i) L.x d, hd⟩

/-- For an isolate and independent exposed vertices only the ordinary number
of coincident arcs enters the average. -/
theorem packing_of_isolated_average {ι : Type*} (I : Finset ι) (F : ι → V ≃ W)
    (hp : ∀ i ∈ I, L.Prescribed (F i)) (hx : A.Isolated L.x) (hi : L.UnsafeIndependent)
    (havg : ∑ i ∈ I, (coincidences A B (F i)).card < 2 * I.card) :
    ∃ g : V ≃ W, Packs A B g := by
  apply packing_of_average I F hp
  exact lt_of_eq_of_lt (Finset.sum_congr rfl fun i h => (hp i h).isolated_cost hx hi) havg

end Scheme

end ArcRepair

#print axioms ArcRepair.Scheme.extra_in_iff
#print axioms ArcRepair.Scheme.extra_distinct
#print axioms ArcRepair.Scheme.Prescribed.marked_extra
#print axioms ArcRepair.Scheme.Prescribed.isolated_cost
#print axioms ArcRepair.Scheme.Prescribed.cost_lt_two_iff
#print axioms ArcRepair.Scheme.repair_of_average
#print axioms ArcRepair.Scheme.packing_of_average
#print axioms ArcRepair.Scheme.packing_of_isolated_average
