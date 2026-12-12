import RegionDefs

noncomputable section
open Classical Finset SketchLimit
namespace SketchRegion

theorem delete_col {V : Type} [AddCommGroup V] [Module Bit V] {n : ℕ}
    (A : Cube (n+1) →ₗ[Bit] V) (i : Fin (n+1)) :
    ∃ (B : Cube n →ₗ[Bit] V) (c : V) (cut : Cube (n+1) → Cube n),
      (∀ p : ℝ, out p A = step p c (out p B)) ∧
      (∀ x, A x = B (cut x) + x i • c) ∧
      (∀ x, x i = 1 → wt x = wt (cut x) + 1) ∧
      (∀ x, x i = 0 → wt x = wt (cut x)) ∧
      ∀ x w, x i = 1 → w i = 0 → off x w = off (cut x) (cut w) + 1 := by
  let ins : Bit → Cube n → Cube (n+1) := Fin.insertNth (α := fun _ => Bit) i
  let cut : Cube (n+1) → Cube n := Fin.removeNth (α := fun _ => Bit) i
  let embed : Cube n →ₗ[Bit] Cube (n+1) :=
    { toFun := ins 0
      map_add' := by
        intro x z
        funext j
        induction j using i.succAboveCases <;> simp [ins]
      map_smul' := by
        intro u x
        funext j
        induction j using i.succAboveCases <;> simp [ins] }
  let B := A.comp embed
  let c := A (ins 1 0)
  have splitA (x : Cube (n+1)) : A x = B (cut x) + x i • c := by
    change A x = A (ins 0 (cut x)) + x i • A (ins 1 0)
    rw [← map_smul, ← map_add]
    congr 1
    funext j
    induction j using i.succAboveCases <;> simp [ins, cut]
  refine ⟨B, c, cut, ?_, splitA, ?_, ?_, ?_⟩
  · intro p
    funext y
    have hA (u : Bit) (z : Cube n) : A (ins u z) = B z + u • c := by
      rw [splitA]
      simp [cut, ins]
    have hm (u : Bit) (z : Cube n) : mass p (ins u z) = bitMass p u * mass p z := by
      unfold mass
      rw [Fin.prod_univ_succAbove _ i]
      simp [ins]
    have hc : c + c = 0 := by
      have h : (1 : Bit) + 1 = 0 := by decide
      simpa [add_smul] using congrArg (fun u : Bit => u • c) h
    have shift (v : V) : v + c = y ↔ v = y + c := by
      constructor
      · rintro rfl
        rw [add_assoc, hc, add_zero]
      · rintro rfl
        rw [add_assoc, hc, add_zero]
    unfold step out
    rw [← (Fin.insertNthEquiv (fun _ : Fin (n+1) => Bit) i).sum_comp,
      Fintype.sum_prod_type, sum_bits, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun z _ => ?_
      change (if A (ins 0 z) = y then mass p (ins 0 z) else 0) = _
      simp [hm, hA, bitMass, mul_ite]
    · refine sum_congr rfl fun z _ => ?_
      change (if A (ins 1 z) = y then mass p (ins 1 z) else 0) = _
      simp [hm, hA, bitMass, shift, mul_ite]
  · intro x hx
    rw [wt, wt, card_filter, card_filter, Fin.sum_univ_succAbove _ i, add_comm]
    rw [ite_eq_left (show x i ≠ 0 by simp [hx])]
    rfl
  · intro x hx
    rw [wt, wt, card_filter, card_filter, Fin.sum_univ_succAbove _ i]
    rw [ite_eq_right (not_not.mpr hx), zero_add]
    rfl
  · intro x w hx hw
    rw [off, off, card_filter, card_filter, Fin.sum_univ_succAbove _ i, add_comm]
    rw [ite_eq_left (show x i ≠ 0 ∧ w i = 0 by simp [hx, hw])]
    rfl

end SketchRegion
