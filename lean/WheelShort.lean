import WheelTraverse

/-! Any third circuit has to visit both exits. If its period is less
than the cost of three visits, its cyclic word is uniquely determined. -/
namespace RationalPower.Wheels
open Finset Circuits
variable {α : Type*} [LinearOrder α] {j p q r s a b i : ℕ} {X Y Z W : ℕ → α}
  {V E D : Finset (List α)}

omit [LinearOrder α] in
theorem overlap (hx : Least X p) (hy : Least Y q) (diff : Apart X Y)
    (eq : List.take j (arc j X a) = List.take j (arc j Y b)) : j < p+q := by
  by_contra! ge
  rw [arc,arc,(windows _ _ _).1,(windows _ _ _).1] at eq
  have same (d : ℕ) : X (a+d) = Y (b+d) := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases lt : d < j
      · exact (block_agree _ _ _ _ _).mp eq d lt
      have := hx.pos
      have := hy.pos
      calc
        _ = X (a+(d-p)) := by rw [show a+d=a+(d-p)+p by omega,hx.per _]
        _ = Y (b+(d-p)) := ih _ (by omega)
        _ = Y (b+(d-p-q)) := by rw [show b+(d-p)=b+(d-p-q)+q by omega,hy.per _]
        _ = X (a+(d-p-q)) := (ih _ (by omega)).symm
        _ = X (a+(d-q)) := by rw [show a+(d-q)=a+(d-p-q)+p by omega,hx.per _]
        _ = Y (b+(d-q)) := ih _ (by omega)
        _ = _ := by rw [show b+d=b+(d-q)+q by omega,hy.per _]
  obtain ⟨d,hd⟩ := diff a b
  exact hd (same d)

theorem visit_length (u : Exit j D X p a (arc j Y b))
    (v : Exit j D Y q b (arc j X a)) (hz : Route j D Z r)
    (hi : arc j Z i = arc j X a) (hq : arc j Z (i+p) = arc j Y b) :
    p+q ≤ r := by
  have hr := (route_per hz.least j i).trans hi
  have ge := u.return_time hz hi hz.least.pos (congrArg (List.take j) hr)
  have ne : r ≠ p := by
    rintro rfl
    exact u.off _ (hr.symm.trans hq)
  have h := v.return_time hz hq (d:=r-p) (by omega) (by
    rw [show i+p+(r-p)=i+r by omega,hr,u.eq])
  omega

theorem short_visit (u : Exit j D X p a (arc j Y b))
    (v : Exit j D Y q b (arc j X a)) (hz : Route j D Z r)
    (hi : arc j Z i = arc j X a) (hq : arc j Z (i+p) = arc j Y b)
    (ord : q ≤ p) (short : r < p+q+q) (t : ℕ) :
    Z (i+t) = if t%(p+q) < p then X (a+t%(p+q)) else Y (b+(t%(p+q)-p)) := by
  have he : r = p+q := by
    have ge := visit_length u v hz hi hq
    by_contra ne
    have hr : (arc j Z (i+p+q+(r-(p+q)))).take j = (arc j X a).take j := by
      rw [show i+p+q+(r-(p+q))=i+r by omega,route_per hz.least,hi]
    rcases v.endpoints hz hq with e|e
    · have := v.return_time hz e (d:=r-(p+q)) (by omega) (hr.trans u.eq)
      omega
    · have := u.return_time hz e (d:=r-(p+q)) (by omega) hr
      omega
  subst r
  rw [Nat.add_comm i,hz.least.per.reduce hz.least.pos t i,Nat.add_comm _ i]
  split
  · exact arc_letter (u.follow hz hi _ ‹_›)
  · have lt := Nat.mod_lt t hz.least.pos
    rw [show i+t%(p+q) = i+p+(t%(p+q)-p) by omega]
    exact arc_letter (v.follow hz hq _ (by omega))

theorem Network.visibility (g : Network j V E) (small : E.card ≤ V.card+1)
    (hx : Route j E X p) (hy : Route j E Y q) (diff : Apart X Y)
    (ord : q ≤ p) (sx : p ≤ j) (hz : Route j E Z r) (dx : Apart X Z) (dy : Apart Y Z) :
    j < p+q ∧ p+q ≤ r ∧ (r < p+q+q →
      ∀ {W : ℕ → α} {s : ℕ}, Route j E W s → Apart X W → Apart Y W → Apart Z W → p+q+q ≤ s) := by
  have h : Route j (track j X p ∪ track j Y q) Z r :=
    ⟨hz.least,g.pair_union small hx hy diff hz⟩
  obtain ⟨a,b,eq,ne⟩ := find_branch hx.least hy.least sx (ord.trans sx) h dx dy
  have card := g.pair_size small hx hy
  have hX := hx.localize.mono (subset_union_left (s₂:=track j Y q))
  have hY := hy.localize.mono (subset_union_right (s₁:=track j X p))
  have u := make_exit card hX sx (hY.edge b) eq ne
  have v := make_exit card hY (ord.trans sx) (hX.edge a) eq.symm ne.symm
  obtain ⟨l,hl,hl'⟩ := traverse_pair u v h dx dy
  refine ⟨overlap hx.least hy.least diff eq,visit_length u v h hl hl',?_⟩
  intro lt W s hw dxw dyw dzw
  by_contra! lt'
  have h' : Route j (track j X p ∪ track j Y q) W s :=
    ⟨hw.least,g.pair_union small hx hy diff hw⟩
  obtain ⟨k,hk,hk'⟩ := traverse_pair u v h' dxw dyw
  obtain ⟨t,ht⟩ := dzw l k
  exact ht ((short_visit u v h hl hl' ord lt t).trans (short_visit u v h' hk hk' ord lt' t).symm)

end RationalPower.Wheels

#print axioms RationalPower.Wheels.overlap
#print axioms RationalPower.Wheels.visit_length
#print axioms RationalPower.Wheels.short_visit
#print axioms RationalPower.Wheels.Network.visibility
