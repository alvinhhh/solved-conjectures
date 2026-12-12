import WheelShift

namespace RationalPower.Wheels
open Finset Circuits
variable {α : Type*} [LinearOrder α] {j p q r : ℕ} {X Y Z : ℕ → α}
  {E V D : Finset (List α)}

def arc (j : ℕ) (X : ℕ → α) (i : ℕ) := block X i (j+1)
def track (j : ℕ) (X : ℕ → α) (p : ℕ) := (range p).image (arc j X)
def Determined (j : ℕ) (D : Finset (List α)) :=
  ∀ a ∈ D, ∀ b ∈ D, List.take j a = List.take j b → a = b

structure Route (j : ℕ) (E : Finset (List α)) (X : ℕ → α) (p : ℕ) : Prop where
  least : Least X p
  edge : ∀ i, arc j X i ∈ E

omit [LinearOrder α] in
theorem arc_next (j : ℕ) (X : ℕ → α) (i : ℕ) :
    (arc j X i).tail = (arc j X (i+1)).take j :=
  (windows X j i).2.trans (windows X j (i+1)).1.symm

omit [LinearOrder α] in
theorem arc_letter {a b : ℕ} (h : arc j X a = arc j Y b) : X a = Y b := by
  simpa only [Nat.add_zero] using (block_agree _ _ _ _ _).mp h 0 (Nat.succ_pos _)

omit [LinearOrder α] in
theorem route_per (h : Least X p) (j i : ℕ) :
    arc j X (i+p) = arc j X i := by
  apply (block_agree _ _ _ _ _).mpr
  intro t _
  rw [show i+p+t=i+t+p by omega,h.per _]

theorem Least.inside (h : Least X p) (j i : ℕ) : arc j X i ∈ track j X p := by
  refine mem_image.mpr ⟨i%p,mem_range.mpr (Nat.mod_lt _ h.pos),?_⟩
  exact ((block_agree _ _ _ _ _).mpr (fun t _ => h.per.reduce h.pos i t)).symm

omit [LinearOrder α] in
theorem Route.trace (h : Route j E X p) : Trace (List.take j) List.tail E (arc j X) p :=
  ⟨h.least.pos,route_per h.least j,h.edge,arc_next j X⟩

theorem Route.sub (h : Route j E X p) : track j X p ⊆ E :=
  image_subset_iff.mpr fun i _ => h.edge i

omit [LinearOrder α] in
theorem Route.mono (h : Route j E X p) (sub : E ⊆ D) : Route j D X p :=
  ⟨h.least,fun i => sub (h.edge i)⟩

theorem Route.localize (h : Route j E X p) : Route j (track j X p) X p :=
  ⟨h.least,h.least.inside _⟩

theorem closed_track {a : List α} (ha : a ∈ track j X p) :
    ∃ i, a = arc j X i := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  exact ⟨i,rfl⟩

omit [LinearOrder α] in
theorem Determined.same (h : Determined j D) (hx : Route j D X p)
    (hy : Route j D Y q) {a b : ℕ}
    (eq : List.take j (arc j X a) = List.take j (arc j Y b)) :
    ∀ t, X (a+t) = Y (b+t) := by
  have step : ∀ t, arc j X (a+t) = arc j Y (b+t) := by
    intro t
    induction t with
    | zero => exact h _ (hx.edge a) _ (hy.edge b) eq
    | succ t ih =>
      apply h _ (hx.edge _) _ (hy.edge _)
      rw [← Nat.add_assoc,← Nat.add_assoc,← arc_next,← arc_next,ih]
  exact fun t => arc_letter (step t)

theorem Determined.size (h : Determined j D) (hx : Route j D X p)
    (he : Ends (List.take j) List.tail V D) : p ≤ V.card := by
  let f := fun i => List.take j (arc j X i)
  have inj : Set.InjOn f (range p : Finset ℕ) := by
    intro a ha b hb eq
    by_contra ne
    exact hx.least.primitive.2.2 _ _ (mem_range.mp ha) (mem_range.mp hb) ne
      ((block_agree _ _ _ _ _).mpr fun t _ => h.same hx hx eq t)
  have bound : (image f (range p)).card ≤ V.card :=
    card_le_card (image_subset_iff.mpr fun i _ => (he _ (hx.edge i)).1)
  rwa [card_image_of_injOn inj,card_range] at bound

omit [LinearOrder α] in
theorem Least.no_return (h : Least X p) (hj : p ≤ j) {i d : ℕ}
    (hd : 0 < d) (lt : d < p) :
    (arc j X (i+d)).take j ≠ (arc j X i).take j := by
  intro eq
  rw [arc,arc,(windows _ _ _).1,(windows _ _ _).1] at eq
  exact h.separated (i:=i) (j:=i+d) (by omega) (by omega)
    ((block_agree _ _ _ _ _).mpr fun t ht => (block_agree _ _ _ _ _).mp eq.symm t (by omega))

theorem Least.simple (h : Least X p) (hj : p ≤ j) : Determined j (track j X p) := by
  rintro a ha b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hb
  intro eq
  rw [arc,arc,(windows _ _ _).1,(windows _ _ _).1] at eq
  by_cases il : i=l
  · rw [il]
  exact (h.primitive.2.2 _ _ (mem_range.mp hi) (mem_range.mp hl) il
    ((block_agree _ _ _ _ _).mpr fun t ht => (block_agree _ _ _ _ _).mp eq t (by omega))).elim

end RationalPower.Wheels

#print axioms RationalPower.Wheels.arc
#print axioms RationalPower.Wheels.track
#print axioms RationalPower.Wheels.Determined
#print axioms RationalPower.Wheels.Route
#print axioms RationalPower.Wheels.arc_next
#print axioms RationalPower.Wheels.arc_letter
#print axioms RationalPower.Wheels.route_per
#print axioms RationalPower.Wheels.Least.inside
#print axioms RationalPower.Wheels.Route.trace
#print axioms RationalPower.Wheels.Route.sub
#print axioms RationalPower.Wheels.Route.mono
#print axioms RationalPower.Wheels.Route.localize
#print axioms RationalPower.Wheels.closed_track
#print axioms RationalPower.Wheels.Determined.same
#print axioms RationalPower.Wheels.Determined.size
#print axioms RationalPower.Wheels.Least.no_return
#print axioms RationalPower.Wheels.Least.simple
