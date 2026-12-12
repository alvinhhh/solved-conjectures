import WheelArc

/-! When the graph has at most as many edges as vertices, a recurrent
walk determines every recurrent walk, and uses at least one vertex per
position of its primitive period. -/
namespace RationalPower.Wheels
open Finset Circuits
variable {α : Type*} [LinearOrder α] {j p q r : ℕ} {X Y Z : ℕ → α}
  {E V D : Finset (List α)}

structure Network (j : ℕ) (V E : Finset (List α)) : Prop where
  cut : Cut (List.take j) List.tail V E
  ends : Ends (List.take j) List.tail V E

theorem Network.remove (g : Network j V E) (hx : Route j E X p) (i : ℕ) :
    Network j V (E.erase (arc j X i)) :=
  ⟨cut_erase g.cut hx.trace i,fun _ ha => g.ends _ (mem_erase.mp ha).2⟩

theorem Route.avoid (h : Route j E X p) {a : List α} (ha : a ∉ track j X p) :
    Route j (E.erase a) X p :=
  ⟨h.least,fun i => mem_erase.mpr ⟨fun eq => ha (eq ▸ h.least.inside j i),h.edge i⟩⟩

theorem Network.surplus (g : Network j V E) (sub : D ⊆ E) (non : D.Nonempty)
    (closed : ∀ a ∈ D, List.tail a ∈ D.image (List.take j)) :
    V.card + D.card ≤ E.card + (D.image (List.take j)).card := by
  refine grow_bound g.cut g.ends (non.image _) ?_ sub ?_
  · exact image_subset_iff.mpr fun a ha => (g.ends _ (sub ha)).1
  · exact fun a ha => ⟨mem_image_of_mem _ ha,closed _ ha⟩

theorem Route.closed (h : Route j E X p) :
    ∀ a ∈ track j X p, List.tail a ∈ (track j X p).image (List.take j) := by
  intro a ha
  obtain ⟨i,rfl⟩ := closed_track ha
  rw [arc_next]
  exact mem_image_of_mem _ (h.least.inside _ _)

theorem Network.unique (g : Network j V E) (small : E.card ≤ V.card) (hx : Route j E X p) :
    Determined j (track j X p) := by
  have h := g.surplus hx.sub ⟨_,hx.least.inside j 0⟩ hx.closed
  have eq : ((track j X p).image (List.take j)).card = (track j X p).card :=
    le_antisymm card_image_le (by omega)
  exact fun _ ha _ hb he => card_image_iff.mp eq ha hb he

theorem Network.sole (g : Network j V E) (small : E.card ≤ V.card)
    (hx : Route j E X p) (hy : Route j E Y q) (diff : Apart X Y) : False := by
  have sub (i : ℕ) : arc j Y i ∈ track j X p := by
    by_contra hn
    have g' := g.remove hy i
    have hv : V.Nonempty := ⟨_,(g.ends _ (hx.edge 0)).1⟩
    have h := trace_exists g'.cut g'.ends hv (hx.avoid hn).trace
    have := card_erase_add_one (hy.edge i)
    omega
  obtain ⟨a,ha⟩ := closed_track (sub 0)
  obtain ⟨d,hd⟩ := diff a 0
  exact hd ((g.unique small hx).same hx.localize (Y:=Y) ⟨hy.least,sub⟩
    (congrArg (List.take j) ha.symm) d)

theorem Network.period_bound (g : Network j V E) (small : E.card ≤ V.card)
    (hx : Route j E X p) : p ≤ V.card :=
  (g.unique small hx).size hx.localize (fun _ h => g.ends _ (hx.sub h))

theorem Network.pair_union (g : Network j V E) (small : E.card ≤ V.card+1)
    (hx : Route j E X p) (hy : Route j E Y q) (diff : Apart X Y)
    (hz : Route j E Z r) (i : ℕ) : arc j Z i ∈ track j X p ∪ track j Y q := by
  by_contra hn
  have bound : (E.erase (arc j Z i)).card ≤ V.card := by
    have := card_erase_add_one (hz.edge i)
    omega
  exact (g.remove hz i).sole bound
    (hx.avoid (fun h => hn (mem_union_left _ h))) (hy.avoid (fun h => hn (mem_union_right _ h))) diff

theorem Network.pair_size (g : Network j V E) (small : E.card ≤ V.card+1)
    (hx : Route j E X p) (hy : Route j E Y q) :
    (track j X p ∪ track j Y q).card ≤
      ((track j X p ∪ track j Y q).image (List.take j)).card + 1 := by
  have h := g.surplus (union_subset hx.sub hy.sub)
    ⟨_,mem_union_left _ (hx.least.inside j 0)⟩ (by
      intro a ha
      rw [image_union]
      exact (mem_union.mp ha).elim (fun h => mem_union_left _ (hx.closed _ h))
        (fun h => mem_union_right _ (hy.closed _ h)))
  omega

end RationalPower.Wheels

#print axioms RationalPower.Wheels.Network
#print axioms RationalPower.Wheels.Network.remove
#print axioms RationalPower.Wheels.Route.avoid
#print axioms RationalPower.Wheels.Network.surplus
#print axioms RationalPower.Wheels.Route.closed
#print axioms RationalPower.Wheels.Network.unique
#print axioms RationalPower.Wheels.Network.sole
#print axioms RationalPower.Wheels.Network.period_bound
#print axioms RationalPower.Wheels.Network.pair_union
#print axioms RationalPower.Wheels.Network.pair_size
