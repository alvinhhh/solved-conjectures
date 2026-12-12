import WheelFork

/-! Starting down an exit forces one entire simple circuit before there
can be a choice again. Any distinct periodic walk using the exit must
eventually switch to the other one. -/
namespace RationalPower.Wheels
open Finset
variable {α : Type*} [LinearOrder α] {j p q r a b i : ℕ} {X Y Z : ℕ → α}
  {D : Finset (List α)} {f : List α}

theorem Exit.follow (u : Exit j D X p a f) (hz : Route j D Z r)
    (start : arc j Z i = arc j X a) (d : ℕ) (lt : d < p) :
    arc j Z (i+d) = arc j X (a+d) := by
  induction d with
  | zero => exact start
  | succ d ih =>
    have eq : List.take j (arc j Z (i+(d+1))) = List.take j (arc j X (a+(d+1))) := by
      rw [← Nat.add_assoc,← Nat.add_assoc,← arc_next,← arc_next,ih (by omega)]
    have ne : arc j Z (i+(d+1)) ≠ f := by
      intro he
      apply u.loop.least.no_return u.small (i:=a) (Nat.succ_pos d) lt
      exact eq.symm.trans ((congrArg (List.take j) he).trans u.eq.symm)
    exact u.det _ (mem_erase.mpr ⟨ne,hz.edge _⟩) _
      (mem_erase.mpr ⟨u.off _,u.loop.edge _⟩) eq

theorem Exit.endpoints (u : Exit j D X p a f) (hz : Route j D Z r)
    (start : arc j Z i = arc j X a) :
    arc j Z (i+p) = arc j X a ∨ arc j Z (i+p) = f := by
  have lt := u.loop.least.pos
  apply u.either (hz.edge _)
  have aux := congrArg List.tail (u.follow hz start (p-1) (by omega))
  rwa [arc_next,arc_next,Nat.add_assoc,Nat.add_assoc,Nat.sub_add_cancel lt,route_per u.loop.least] at aux

theorem Exit.return_time (u : Exit j D X p a f) (hz : Route j D Z r)
    (start : arc j Z i = arc j X a) {d : ℕ} (pos : 0 < d)
    (back : (arc j Z (i+d)).take j = (arc j X a).take j) : p ≤ d := by
  by_contra! lt
  rw [u.follow hz start d lt] at back
  exact u.loop.least.no_return u.small pos lt back

theorem Exit.switch (u : Exit j D X p a f) (hz : Route j D Z r)
    (start : arc j Z i = arc j X a) (diff : Apart X Z) :
    ∃ l, arc j Z l = arc j X a ∧ arc j Z (l+p) = f := by
  by_contra! never
  have same (d : ℕ) : ∀ k, arc j Z k = arc j X a →
      arc j Z (k+d) = arc j X (a+d) := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k hk
      by_cases lt : d < p
      · exact u.follow hz hk _ lt
      have hnext := (u.endpoints hz hk).resolve_right (never k hk)
      have prev := ih (d-p) (by have := u.loop.least.pos; omega) _ hnext
      rw [show k+p+(d-p)=k+d by omega] at prev
      rw [prev]
      exact (show arc j X (a+d) = arc j X (a+(d-p)) by
        rw [show a+d=a+(d-p)+p by omega,route_per u.loop.least]).symm
  obtain ⟨d,hd⟩ := diff a i
  exact hd (arc_letter (same d i start).symm)

theorem leaves_track (hx : Least X p) (sx : p ≤ j)
    (hz : Least Z r) (diff : Apart X Z) : ∃ i, arc j Z i ∉ track j X p := by
  by_contra! all
  obtain ⟨a,ha⟩ := closed_track (all 0)
  obtain ⟨d,hd⟩ := diff a 0
  have hx' : Route j (track j X p) X p := ⟨hx,hx.inside j⟩
  have hz' : Route j (track j X p) Z r := ⟨hz,all⟩
  exact hd ((hx.simple sx).same hx' hz' (congrArg (List.take j) ha.symm) d)

theorem traverse_pair
    (u : Exit j (track j X p ∪ track j Y q) X p a (arc j Y b))
    (v : Exit j (track j X p ∪ track j Y q) Y q b (arc j X a))
    (hz : Route j (track j X p ∪ track j Y q) Z r) (dx : Apart X Z) (dy : Apart Y Z) :
    ∃ i, arc j Z i = arc j X a ∧ arc j Z (i+p) = arc j Y b := by
  obtain ⟨t,ht⟩ := leaves_track u.loop.least u.small hz.least dx
  have ht' := (mem_union.mp (hz.edge t)).resolve_left ht
  obtain ⟨l,hl⟩ := v.hit hz ⟨t,ht'⟩ dy
  exact u.switch hz hl dx

end RationalPower.Wheels

#print axioms RationalPower.Wheels.Exit.follow
#print axioms RationalPower.Wheels.Exit.endpoints
#print axioms RationalPower.Wheels.Exit.return_time
#print axioms RationalPower.Wheels.Exit.switch
#print axioms RationalPower.Wheels.leaves_track
#print axioms RationalPower.Wheels.traverse_pair
