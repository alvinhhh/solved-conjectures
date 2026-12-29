import Mathlib.Algebra.Group.Basic

/-! Recovering an abelian group law from commuting, transitive moves. -/

namespace TightCayley

variable {X D : Type}

/-- Any set containing the origin and stable under the moves is the whole space. -/
def Spans (T : D → X → X) (o : X) : Prop :=
  ∀ C : X → Prop, C o → (∀ i x, C x → C (T i x)) → ∀ x, C x

def Preserves (T : D → X → X) (f : X → X) : Prop :=
  ∀ i x, f (T i x) = T i (f x)

theorem determined {T : D → X → X} {o : X} (hs : Spans T o)
    {f g : X → X} (hf : Preserves T f) (hg : Preserves T g) (he : f o = g o) : f = g := by
  funext x
  apply hs (fun a => f a = g a) he _ x
  intro i a ha
  change f a = g a at ha
  rw [hf, hg, ha]

/-- Put the group law on the original set. Each move becomes translation
by the image of the chosen origin. No faithfulness hypothesis is needed. -/
theorem group_from_moves (T : D → X → X) (o : X) (hs : Spans T o)
    (hc : ∀ i j x, T i (T j x) = T j (T i x))
    (hi : ∀ i, Function.Surjective (T i)) :
    ∃ _inst : AddCommGroup X, (0 : X) = o ∧ ∀ i x, T i x = x + T i o := by
  have closure (i : D) {f : X → X} (hf : Preserves T f) :
      Preserves T (fun x => T i (f x)) := by
    intro j x
    dsimp only
    rw [hf, hc i j]
  have any : ∀ x, ∃ f : X → X, Preserves T f ∧ f o = x := by
    refine hs (fun x => ∃ f : X → X, Preserves T f ∧ f o = x)
      ⟨id, fun _ _ => rfl, rfl⟩ ?_
    rintro i x ⟨f, hf, rfl⟩
    exact ⟨_, closure i hf, rfl⟩
  let F (x : X) := Classical.choose (any x)
  have pres (x : X) : Preserves T (F x) := (Classical.choose_spec (any x)).1
  have right (x : X) : F x o = x := (Classical.choose_spec (any x)).2
  have left : F o = id := determined hs (pres o) (fun _ _ => rfl) (right o)
  have shift (i : D) (x : X) : F (T i x) = fun y => T i (F x y) := by
    apply determined hs (pres _) (closure i (pres x))
    exact (right _).trans (congrArg (T i) (right x).symm)
  have comm (x y : X) : F x y = F y x := by
    have h : Preserves T (fun a => F a x) := by
      intro i a
      exact congrFun (shift i a) x
    have e : F x o = F o x := by rw [left, right]; rfl
    exact congrFun (determined hs (pres x) h e) y
  have assoc (x y z : X) : F (F x y) z = F x (F y z) := by
    have h : Preserves T (fun t => F x (F y t)) := by
      intro i a
      dsimp only
      rw [pres y i a, pres x i]
    have e : F (F x y) o = F x (F y o) := by rw [right, right]
    exact congrFun (determined hs (pres _) h e) z
  have inv : ∀ x, ∃ y, F x y = o := by
    refine hs (fun x => ∃ y, F x y = o) ⟨o, right _⟩ ?_
    rintro i x ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hi i y
    refine ⟨z, ?_⟩
    rw [shift]
    dsimp only
    rw [← pres x i, hz, hy]
  let : Zero X := ⟨o⟩
  let : Add X := ⟨F⟩
  let : Neg X := ⟨fun x => Classical.choose (inv x)⟩
  let A : AddCommGroup X := {
    zero := o
    add := F
    zero_add := fun x => congrFun left x
    add_zero := right
    add_comm := comm
    add_assoc := assoc
    nsmul := nsmulRec
    neg := fun x => Classical.choose (inv x)
    neg_add_cancel := fun x => (comm _ x).trans (Classical.choose_spec (inv x))
    zsmul := zsmulRec
  }
  refine ⟨A, rfl, fun i x => ?_⟩
  change T i x = F x (T i o)
  rw [pres x i, right]

end TightCayley
