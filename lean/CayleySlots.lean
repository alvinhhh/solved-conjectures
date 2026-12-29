import CayleyWords
import CayleyAlphabet

set_option autoImplicit false
noncomputable section
namespace CayleyAvoid

variable {n r : ℕ}

def order (z : Fin n → Slot) : Equiv.Perm (Fin n) :=
  Tuple.sort (slot ∘ z)

theorem order_symm_lt (z : Fin n → Slot) {x y : Fin n}
    (h : slot (z x) < slot (z y)) : (order z).symm x < (order z).symm y := by
  have hm : Monotone ((slot ∘ z) ∘ order z) := Tuple.monotone_sort (slot ∘ z)
  apply lt_of_not_ge
  intro hyx
  exact h.not_ge (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hm hyx)

theorem good_of_not_first (f : Word (Fin n)) (z : Fin n → Slot)
    (a b : Fin r → Fin n) (ha : StrictMono (f.val ∘ a))
    (hab : ∀ i, f.val (a i) = f.val (b i))
    (hf : ¬ First (reindex (order z) f).val) :
    Good (fun i => (z (a i), z (b i))) := by
  let p : Fin r → Pair := fun i => (z (a i), z (b i))
  have pick (i : Fin r) (hi : Split (p i)) :
      ∃ x y : Fin n, slot (z x) = (left (p i)).val ∧
        slot (z y) = 16 + (right (p i)).val ∧
        f.val x = f.val (a i) ∧ f.val y = f.val (a i) := by
    rcases split_order hi with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ⟨a i, b i, hl, hr, rfl, (hab i).symm⟩
    · exact ⟨b i, a i, hl, hr, (hab i).symm, rfl⟩
  change Good p
  intro i j k hij hjk hi hj hk incij incjk
  obtain ⟨x, u, hx, hu, fx, fu⟩ := pick i hi
  obtain ⟨y, v, hy, hv, fy, fv⟩ := pick j hj
  obtain ⟨w, t, hw, ht, fw, ft⟩ := pick k hk
  apply hf
  refine ⟨(order z).symm x, (order z).symm y, (order z).symm w,
    (order z).symm u, (order z).symm v, (order z).symm t,
    order_symm_lt z ?_, order_symm_lt z ?_, order_symm_lt z ?_,
    order_symm_lt z ?_, order_symm_lt z ?_, ?_⟩
  · rw [hx, hy]
    exact incij.1
  · rw [hy, hw]
    exact incjk.1
  · rw [hw, hu]
    exact lt_of_lt_of_le (left (p k)).isLt (Nat.le_add_right _ _)
  · rw [hu, hv]
    have hr : (right (p i)).val < (right (p j)).val := incij.2
    omega
  · rw [hv, ht]
    have hr : (right (p j)).val < (right (p k)).val := incjk.2
    omega
  · simp only [reindex, Function.comp_apply, Equiv.apply_symm_apply, fx, fy, fw, fu, fv, ft]
    exact ⟨ha hij, ha hjk, trivial, trivial, trivial⟩

end CayleyAvoid
