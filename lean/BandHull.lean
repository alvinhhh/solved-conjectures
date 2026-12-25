import BandDomains

/-! The equalizer hull of a domain, and its behaviour under local inner maps. -/
namespace BandTables
open InnerMatrix InnerCuts
variable {X : Type} {S : Submonoid (Function.End X)}

/-- Points at which any two members of `S` agreeing on the domain must agree. -/
def hull (D : Set S) : Set X := {a | ∀ f g : S, (∀ x ∈ D, f*x=g*x) → f.val a = g.val a}

theorem support_hull (D : Set S) : support D ⊆ hull D := by
  rintro _ ⟨x,hx,i,rfl⟩ f g e
  exact congrArg (fun t : S => t.val i) (e x hx)

theorem hull_recover {D : Set S} (hd : Cut S D) (x : S) : x ∈ D ↔ (∀ i, x.val i ∈ hull D) ∧ ∀ i j, ker D i j → x.val i=x.val j := by
  constructor
  · exact fun hx => ⟨fun i => support_hull D ⟨x,hx,i,rfl⟩, fun _ _ e => e x hx⟩
  induction hd with
  | all => exact fun _ => Set.mem_univ _
  | @add D g h a _ ih =>
    rintro ⟨im,eq⟩
    constructor
    · apply ih
      constructor
      · exact fun i f k e => im i f k fun y hy => e y hy.1
      · exact fun i j u => eq i j fun y hy => u y hy.1
    · apply (test_iff g h a x).mpr
      refine ⟨?_,?_,?_,?_⟩
      · exact fun i => im i (g*h) 1 fun y hy => by rw [one_mul]; exact hy.2.1.1
      · exact fun i => eq _ _ fun y hy => ((test_iff _ _ _ _).mp hy.2).2.1 i
      · exact fun i => im i (a*h) h fun y hy =>
          Subtype.ext (funext ((test_iff _ _ _ _).mp hy.2).2.2.1)
      · exact fun i => eq _ _ fun y hy => ((test_iff _ _ _ _).mp hy.2).2.2.2 i

theorem hull_unit {D : Set S} {g h : S} (p : localPair D g h) (a : X) (ha : a ∈ hull D) : g.val (h.val a) = a :=
  ha (g*h) 1 fun x hx => by rw [one_mul]; exact (p x hx).1

theorem hull_transport {D E : Set S} {g h : S} (p : localPair D g h) (m : ∀ x ∈ D, h*x*g ∈ E) (a : X) (ha : a ∈ hull D) : h.val a ∈ hull E := by
  intro f k e
  refine ha (f*h) (k*h) fun x hx => ?_
  have cancel (t : S) : t*(h*x*g)*h = t*h*x := by
    calc
      t*(h*x*g)*h = t*h*(x*(g*h)) := by simp only [mul_assoc]
      _ = t*h*x := by rw [(p x hx).2]
  rw [← cancel f, ← cancel k, e _ (m x hx)]

theorem ker_transport {D E : Set S} {g h : S} (p : localPair D g h) (m : ∀ x ∈ D, h*x*g ∈ E) (i j : X) (hij : ker E i j) : ker D (g.val i) (g.val j) := by
  intro x hx
  have q (z : X) : g.val (h.val (x.val z)) = x.val z :=
    congrArg (fun t : S => t.val z) (p x hx).1
  have e : g.val (h.val (x.val (g.val i))) = g.val (h.val (x.val (g.val j))) :=
    congrArg g.val (hij _ (m x hx))
  rwa [q,q] at e

end BandTables

#print axioms BandTables.hull
#print axioms BandTables.support_hull
#print axioms BandTables.hull_recover
#print axioms BandTables.hull_unit
#print axioms BandTables.hull_transport
#print axioms BandTables.ker_transport
