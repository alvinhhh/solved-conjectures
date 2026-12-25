import BandArrows

/-! The ambiguity in pairs of isomorphisms is an ordinary centralizer condition. -/
namespace BandTables

open InnerMatrix InnerCuts

variable {X : Type} {S : Submonoid (Function.End X)}
variable {D E U V : Set S} {g h k l : S}

/-- Compare two arrows by the action of their difference at the source. -/
theorem stabilizer (hd : Cut S D) (he : Cut S E) (hu : Cut S U) (hv : Cut S V)
    (p : square D E g h) (q : square U V k l) :
    graph D g h = graph U k l ↔ D = U ∧ E = V ∧ ∀ x ∈ D, (k*h)*x = x*(k*h) := by
  rw [graph_eq]
  constructor
  · rintro ⟨rfl,a⟩
    have e (x : S) (hx : x ∈ D) : h*x*g = l*x*k :=
      Subtype.ext (funext (a x hx))
    refine ⟨rfl,?_,?_⟩
    · rw [← square_image hd he p, ← square_image hd hv q]
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,(e x hx).symm⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,e x hx⟩
    · intro x hx
      calc
        k*h*x = k*h*(x*(g*h)) := by rw [(square_local p x hx).2]
        _ = k*(h*x*g)*h := by simp only [mul_assoc]
        _ = k*(l*x*k)*h := by rw [e x hx]
        _ = (k*l*x)*(k*h) := by simp only [mul_assoc]
        _ = x*(k*h) := by rw [(square_local q x hx).1]
  · rintro ⟨rfl,rfl,a⟩
    refine ⟨rfl,?_⟩
    intro x hx i
    have u := square_local (square_swap q) _ (carries_to he p.1 x hx)
    have v := square_local (square_swap p) _ (carries_to he q.1 x hx)
    have e : h*x*g = l*x*k := by
      calc
        h*x*g = (l*k)*(h*x*g) := u.1.symm
        _ = l*((k*h)*x)*g := by simp only [mul_assoc]
        _ = l*(x*(k*h))*g := by rw [a x hx]
        _ = (l*x*k)*(h*g) := by simp only [mul_assoc]
        _ = l*x*k := v.2
    exact congrArg (fun z : S => z.val i) e

/-- Any operation respected by all the ambient maps restricts to the hull. -/
theorem hull_closed {J : Type} (op : (J → X) → X)
    (hop : ∀ f : S, ∀ v : J → X, f.val (op v) = op (fun i => f.val (v i)))
    (z : J → X) (hz : ∀ i, z i ∈ hull D) : op z ∈ hull D := by
  intro f g e
  rw [hop,hop]
  exact congrArg op (funext fun i => hz i f g e)

/-- The common kernel is a congruence for every such operation. -/
theorem ker_closed {J : Type} (op : (J → X) → X)
    (hop : ∀ f : S, ∀ v : J → X, f.val (op v) = op (fun i => f.val (v i)))
    (z w : J → X) (hz : ∀ i, ker D (z i) (w i)) : ker D (op z) (op w) := by
  intro x hx
  rw [hop,hop]
  exact congrArg op (funext fun i => hz i x hx)

end BandTables

#print axioms BandTables.stabilizer
#print axioms BandTables.hull_closed
#print axioms BandTables.ker_closed
