import BandHull

/-! Free bases relative to a domain: independent extension on hulls and kernel quotients. -/
namespace BandTables
open InnerMatrix InnerCuts
variable {X : Type} {S : Submonoid (Function.End X)}

/-- A free set `B` of `S` with a part `Y` inside the hull of `D` that determines the hull. -/
def bases (D : Set S) : Prop :=
  ∃ Y B : Set X, Y ⊆ B ∧ Y ⊆ hull D ∧
    (∀ f : X → X, ∃ h : S, ∀ i ∈ B, h.val i = f i) ∧
    (∀ h k : S, (∀ i ∈ Y, h.val i = k.val i) → ∀ a ∈ hull D, h.val a = k.val a) ∧
    (∀ h k : S, (∀ i ∈ B, h.val i = k.val i) → h = k)

/-- A map prescribed on the hull of `D` and a map prescribed modulo the kernel of `E`
are realised by one member of `S` exactly when they are compatible on the hull. -/
theorem simultaneous {D E : Set S} (hb : bases D) (r t : S) :
    (∃ h : S, (∀ a ∈ hull D, h.val a = r.val a) ∧ ∀ i, ker E (h.val i) (t.val i)) ↔
    (∀ a ∈ hull D, ker E (r.val a) (t.val a)) := by
  constructor
  · rintro ⟨h,p,q⟩ a ha y hy
    rw [← p a ha]
    exact q a y hy
  · intro c
    obtain ⟨Y,B,yb,yh,free,det,uniq⟩ := hb
    classical
    obtain ⟨h,e⟩ := free fun i => if i ∈ Y then r.val i else t.val i
    have e' : ∀ i ∈ B, h.val i = if i ∈ Y then r.val i else t.val i := e
    have onY : ∀ i ∈ Y, h.val i = r.val i := fun i hi => by
      simp only [e' i (yb hi), hi, ↓reduceIte]
    refine ⟨h,det h r onY,fun i y hy => ?_⟩
    have m : y*h = y*t := by
      apply uniq
      intro j hj
      change y.val (h.val j) = y.val (t.val j)
      by_cases hjy : j ∈ Y
      · rw [onY j hjy]
        exact c j (yh hjy) y hy
      · simp only [e' j hj, hjy, ↓reduceIte]
    exact congrArg (fun s : S => s.val i) m

/-- A free set `Z` with a chosen part `W` whose equalizer closure is the hull of `D`. -/
theorem bases_of_free {D : Set S} (Z W : Set X) (hw : W ⊆ Z)
    (hh : hull D = {a | ∀ h k : S, (∀ i ∈ W, h.val i = k.val i) → h.val a = k.val a})
    (hf : ∀ f : X → X, ∃ h : S, ∀ i ∈ Z, h.val i = f i)
    (hu : ∀ h k : S, (∀ i ∈ Z, h.val i = k.val i) → h = k) : bases D := by
  refine ⟨W,Z,hw,?_,hf,?_,hu⟩
  · intro a ha
    rw [hh]
    exact fun h k e => e a ha
  · intro h k e a ha
    rw [hh] at ha
    exact ha h k e

end BandTables

#print axioms BandTables.bases
#print axioms BandTables.simultaneous
#print axioms BandTables.bases_of_free
