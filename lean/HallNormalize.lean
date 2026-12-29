import HallPacking

/-! Mark the unique step at the origin and translate it back to zero.
This accounts for the factor between all codes and those through zero. -/

namespace HallShift

open scoped Classical

variable {I G : Type} [AddCommGroup G] (a : I → G)

abbrev All := {B : Set G // Code a B}
abbrev Fixed := {B : Set G // Code a B ∧ 0 ∈ B}

def translate (c : G) (B : Set G) : Set G := {x | x + c ∈ B}

theorem move {B : Set G} (h : Code a B) (c : G) : Code a (translate c B) := by
  intro x
  change ∃! i, x + a i + c ∈ B
  simpa only [add_right_comm x c] using h (x+c)

def shifted (z : I × Fixed a) : All a :=
  ⟨translate (-a z.1) z.2.val,move a z.2.property.1 _⟩

theorem marked (z : I × Fixed a) : 0 + a z.1 ∈ (shifted a z).val := by
  change 0 + a z.1 + -a z.1 ∈ z.2.val
  rw [zero_add,add_neg_cancel]
  exact z.2.property.2

theorem shifted_bijective : Function.Bijective (shifted a) := by
  constructor
  · rintro ⟨i,B⟩ ⟨j,C⟩ e
    have hj := marked a (j,C)
    rw [← e] at hj
    have eq : i = j := ((shifted a (i,B)).property 0).unique (marked a (i,B)) hj
    subst j
    have bc : B = C := by
      apply Subtype.ext
      ext x
      have ee := congrArg (fun z : All a => x + a i ∈ z.val) e
      change (x + a i + -a i ∈ B.val) = (x + a i + -a i ∈ C.val) at ee
      rw [add_neg_cancel_right] at ee
      exact iff_of_eq ee
    rw [bc]
  · rintro ⟨B,h⟩
    obtain ⟨i,hi,_⟩ := h 0
    refine ⟨(i,⟨translate (a i) B,move a h _,hi⟩),?_⟩
    apply Subtype.ext
    ext x
    change x + -a i + a i ∈ B ↔ x ∈ B
    rw [neg_add_cancel_right]

theorem normalize [Fintype I] [Fintype G] :
    Fintype.card I * Fintype.card (Fixed a) = Fintype.card (All a) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (Equiv.ofBijective _ (shifted_bijective a))

end HallShift
