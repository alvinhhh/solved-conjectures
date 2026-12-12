import InnerDefs

namespace InnerMatrix

variable {S : Type} [Monoid S]

/-- Reverse a graph to exchange its input and output. -/
def reverseGraph {A : Type} (r : Graph A) : Graph A := ⟨fun x y => r.rel y x⟩

private theorem reverseStep (g h x y : S) (hxy : (phi g h).rel x y) :
    (phi h g).rel y x := by
  rcases hxy with ⟨hl, hr, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · calc
      h * g * (h * x * g) = h * (g * h * x) * g := by simp only [mul_assoc]
      _ = h * x * g := by rw [hl]
  · calc
      h * x * g * (h * g) = h * (x * (g * h)) * g := by simp only [mul_assoc]
      _ = h * x * g := by rw [hr]
  · calc
      g * (h * x * g) * h = (g * h * x) * (g * h) := by simp only [mul_assoc]
      _ = x := by rw [hl, hr]

theorem reverse_generator (g h : S) : reverseGraph (phi g h) = phi h g := by
  apply Graph.ext
  funext x y
  exact propext ⟨reverseStep g h y x, reverseStep h g x y⟩

theorem reverse_mem {r : Graph S} (hr : r ∈ Inn S) :
    reverseGraph r ∈ Inn S := by
  induction hr using Submonoid.closure_induction with
  | mem r h =>
    obtain ⟨g,h,rfl⟩ := h
    rw [reverse_generator]
    exact Submonoid.subset_closure ⟨h, g, rfl⟩
  | one =>
    have h : reverseGraph (1 : Graph S) = 1 := by
      apply Graph.ext
      funext x y
      exact propext eq_comm
    rw [h]
    exact (Inn S).one_mem
  | mul a b _ _ ha hb =>
    have h : reverseGraph (a * b) = reverseGraph b * reverseGraph a := by
      apply Graph.ext
      funext x y
      apply propext
      exact exists_congr (fun _ => and_comm)
    rw [h]
    exact (Inn S).mul_mem hb ha

/-- A graph is single-valued and its pairs form a multiplicatively closed set. -/
def HomGraph (r : Graph S) : Prop :=
  (∀ x y z : S, r.rel x y → r.rel x z → y = z) ∧
  (∀ x y a b : S, r.rel x y → r.rel a b → r.rel (x * a) (y * b))

private theorem generator_hom (g h : S) : HomGraph (phi g h) := by
  constructor
  · intro x y z hy hz
    exact hy.2.2.symm.trans hz.2.2
  · rintro x y a b ⟨hl, hr, rfl⟩ ⟨_, hr', rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_assoc, hl]
    · rw [mul_assoc, hr']
    · calc
        h * (x * a) * g = h * ((x * (g * h)) * a) * g := by rw [hr]
        _ = h * x * g * (h * a * g) := by simp only [mul_assoc]

theorem inner_hom {r : Graph S} (hr : r ∈ Inn S) : HomGraph r := by
  induction hr using Submonoid.closure_induction with
  | mem r h =>
    obtain ⟨g,h,rfl⟩ := h
    exact generator_hom g h
  | one =>
    constructor
    · intro x y z hy hz
      exact (show x = y from hy).symm.trans hz
    · intro x y a b hy hb
      exact congrArg₂ (· * ·) (show x = y from hy) (show a = b from hb)
  | mul a b _ _ ha hb =>
    constructor
    · rintro x y z ⟨u,hxu,huy⟩ ⟨v,hxv,hvz⟩
      have huv := ha.1 _ _ _ hxu hxv
      subst v
      exact hb.1 _ _ _ huy hvz
    · rintro x y z w ⟨u,hxu,huy⟩ ⟨v,hzv,hvw⟩
      exact ⟨u * v, ha.2 _ _ _ _ hxu hzv, hb.2 _ _ _ _ huy hvw⟩

/-- Every graph in the generated monoid is a partial isomorphism and its
inverse belongs to the same monoid. -/
theorem partial_isomorphism (r : Inn S) :
    HomGraph r.val ∧ HomGraph (reverseGraph r.val) ∧ reverseGraph r.val ∈ Inn S :=
  ⟨inner_hom r.property, inner_hom (reverse_mem r.property), reverse_mem r.property⟩

end InnerMatrix

#print axioms InnerMatrix.reverse_generator
#print axioms InnerMatrix.reverse_mem
#print axioms InnerMatrix.inner_hom
#print axioms InnerMatrix.partial_isomorphism
