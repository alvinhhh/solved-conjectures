import WheelGraph

/-! With at most one extra edge over sources, deleting either branch
exit makes all remaining choices deterministic. -/
namespace RationalPower.Wheels
open Finset Circuits
variable {α : Type*} [LinearOrder α] {j p q r a b : ℕ} {X Y Z : ℕ → α}
  {E V D : Finset (List α)} {f : List α}

structure Exit (j : ℕ) (D : Finset (List α)) (X : ℕ → α) (p a : ℕ) (f : List α) : Prop where
  loop : Route j D X p
  small : p ≤ j
  eq : List.take j (arc j X a) = List.take j f
  other : f ∉ track j X p
  det : Determined j (D.erase f)

theorem make_exit (size : D.card ≤ (D.image (List.take j)).card+1)
    (hx : Route j D X p) (small : p ≤ j) (hf : f ∈ D)
    (eq : List.take j (arc j X a) = List.take j f) (ne : arc j X a ≠ f) :
    Exit j D X p a f := by
  have inD : arc j X a ∈ D.erase f := mem_erase.mpr ⟨ne,hx.edge a⟩
  have sub : D.image (List.take j) ⊆ (D.erase f).image (List.take j) := by
    refine image_subset_iff.mpr ?_
    intro u hu
    by_cases h : u = f
    · rw [h,← eq]
      exact mem_image_of_mem _ inD
    exact mem_image_of_mem _ (mem_erase.mpr ⟨h,hu⟩)
  have card : ((D.erase f).image (List.take j)).card = (D.erase f).card := by
    have := card_le_card sub
    have := card_erase_add_one hf
    exact le_antisymm card_image_le (by omega)
  exact ⟨hx,small,eq,fun h => ne (hx.least.simple small _ (hx.least.inside j a) _ h eq),
    fun _ ha _ hb he => card_image_iff.mp card ha hb he⟩

theorem Determined.apart_impossible (h : Determined j (track j X p ∪ track j Y q))
    (hx : Least X p) (hy : Least Y q) (hz : Route j (track j X p ∪ track j Y q) Z r)
    (dx : Apart X Z) (dy : Apart Y Z) : False := by
  have rx : Route j (track j X p ∪ track j Y q) X p :=
    ⟨hx,fun i => mem_union_left _ (hx.inside _ i)⟩
  have ry : Route j (track j X p ∪ track j Y q) Y q :=
    ⟨hy,fun i => mem_union_right _ (hy.inside _ i)⟩
  rcases mem_union.mp (hz.edge 0) with e|e
  · obtain ⟨i,hi⟩ := closed_track e
    obtain ⟨d,hd⟩ := dx i 0
    exact hd (h.same rx hz (congrArg (List.take j) hi.symm) d)
  · obtain ⟨i,hi⟩ := closed_track e
    obtain ⟨d,hd⟩ := dy i 0
    exact hd (h.same ry hz (congrArg (List.take j) hi.symm) d)

theorem find_branch (hx : Least X p) (hy : Least Y q) (sx : p ≤ j) (sy : q ≤ j)
    (hz : Route j (track j X p ∪ track j Y q) Z r)
    (dx : Apart X Z) (dy : Apart Y Z) :
    ∃ a b, List.take j (arc j X a) = List.take j (arc j Y b) ∧ arc j X a ≠ arc j Y b := by
  by_contra! det
  have cross (u v : List α) (hu : u ∈ track j X p) (hv : v ∈ track j Y q)
      (eq : u.take j = v.take j) : u = v := by
    obtain ⟨i,rfl⟩ := closed_track hu
    obtain ⟨l,rfl⟩ := closed_track hv
    exact det i l eq
  apply Determined.apart_impossible _ hx hy hz dx dy
  intro u hu v hv eq
  rcases mem_union.mp hu with hux|huy <;> rcases mem_union.mp hv with hvx|hvy
  · exact hx.simple sx _ hux _ hvx eq
  · exact cross _ _ hux hvy eq
  · exact (cross _ _ hvx huy eq.symm).symm
  · exact hy.simple sy _ huy _ hvy eq

theorem Exit.off (u : Exit j D X p a f) (i : ℕ) : arc j X i ≠ f :=
  fun eq => u.other (eq ▸ u.loop.least.inside j i)

theorem Exit.either (u : Exit j D X p a f) {z : List α} (hz : z ∈ D)
    (hs : z.take j = (arc j X a).take j) : z = arc j X a ∨ z = f := by
  by_cases h : z = f
  · exact Or.inr h
  exact Or.inl (u.det _ (mem_erase.mpr ⟨h,hz⟩) _ (mem_erase.mpr ⟨u.off _,u.loop.edge _⟩) hs)

theorem Exit.hit (u : Exit j D X p a f) (hz : Route j D Z r)
    (over : ∃ i, arc j Z i ∈ track j X p) (dx : Apart X Z) : ∃ i, arc j Z i = f := by
  by_contra! hn
  obtain ⟨i,hi⟩ := over
  obtain ⟨l,hl⟩ := closed_track hi
  obtain ⟨t,ht⟩ := dx l i
  have h' : Route j (D.erase f) Z r :=
    ⟨hz.least,fun d => mem_erase.mpr ⟨hn d,hz.edge d⟩⟩
  exact ht (u.det.same (u.loop.avoid u.other) h' (congrArg (List.take j) hl.symm) t)

end RationalPower.Wheels

#print axioms RationalPower.Wheels.Exit
#print axioms RationalPower.Wheels.make_exit
#print axioms RationalPower.Wheels.Determined.apart_impossible
#print axioms RationalPower.Wheels.find_branch
#print axioms RationalPower.Wheels.Exit.off
#print axioms RationalPower.Wheels.Exit.either
#print axioms RationalPower.Wheels.Exit.hit
