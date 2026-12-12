import KrotovTileU
import KrotovTileV
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Ring.Fin

noncomputable section
open Classical Fin.NatCast

namespace KrotovTwo

variable {F : Type*} [Field F] {m : ℕ}

private def plane (x : Fin m → F) (i : Fin m) : Prop :=
  x (finRotate m i) ≠ 0 ∧
  ∀ k, k ≠ (finRotate m).symm i → k ≠ i → k ≠ finRotate m i → x k = 0

private def axis (i : Fin m) : Fin m → F := fun j => if j = i then 1 else 0

private lemma plane_unique (hm : 5 ≤ m) {x : Fin m → F} {i j : Fin m}
    (hi : plane x i) (hj : plane x j) : i = j := by
  by_contra hne
  let : NeZero m := ⟨by omega⟩
  have near {u v : Fin m} (hu : plane x u) (hv : plane x v) (hne : u ≠ v) :
      finRotate m (finRotate m u) = v ∨ finRotate m u = v := by
    by_cases h₁ : finRotate m u = (finRotate m).symm v
    · exact Or.inl ((congrArg (finRotate m) h₁).trans ((finRotate m).apply_symm_apply v))
    by_cases h₂ : finRotate m u = v
    · exact Or.inr h₂
    have h₃ : finRotate m u ≠ finRotate m v := (finRotate m).injective.ne hne
    exact False.elim (hu.1 (hv.2 _ h₁ h₂ h₃))
  have hi' := near hi hj hne
  have hj' := near hj hi (Ne.symm hne)
  simp only [finRotate_apply] at hi' hj'
  have hsmall (k : ℕ) (hk : 0 < k) (hk4 : k ≤ 4) : (k : Fin m) ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (show k < m by omega)] at hv
    omega
  rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
  · apply hsmall 4 (by omega) (by omega)
    have he : i + (4 : Fin m) = i := calc
      i + 4 = (i + 1 + 1) + 1 + 1 := by
        simp only [add_assoc]
        congr 1
        apply Fin.ext
        simp [Fin.add_def, Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 2 < m by omega), Nat.mod_eq_of_lt (show 3 < m by omega),
          Nat.mod_eq_of_lt (show 4 < m by omega)]
      _ = j + 1 + 1 := by rw [hi']
      _ = i := hj'
    exact add_left_cancel (he.trans (add_zero i).symm)
  · apply hsmall 3 (by omega) (by omega)
    have he : i + (3 : Fin m) = i := calc
      i + 3 = (i + 1 + 1) + 1 := by
        simp only [add_assoc]
        congr 1
        apply Fin.ext
        simp [Fin.add_def, Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 2 < m by omega), Nat.mod_eq_of_lt (show 3 < m by omega)]
      _ = j + 1 := by rw [hi']
      _ = i := hj'
    exact add_left_cancel (he.trans (add_zero i).symm)
  · apply hsmall 3 (by omega) (by omega)
    have he : i + (3 : Fin m) = i := calc
      i + 3 = (i + 1) + 1 + 1 := by
        simp only [add_assoc]
        congr 1
        apply Fin.ext
        simp [Fin.add_def, Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 2 < m by omega), Nat.mod_eq_of_lt (show 3 < m by omega)]
      _ = j + 1 + 1 := by rw [hi']
      _ = i := hj'
    exact add_left_cancel (he.trans (add_zero i).symm)
  · apply hsmall 2 (by omega) (by omega)
    have he : i + (2 : Fin m) = i := calc
      i + 2 = (i + 1) + 1 := by
        simp only [add_assoc]
        congr 1
        apply Fin.ext
        simp [Fin.add_def, Nat.mod_eq_of_lt (show 1 < m by omega),
          Nat.mod_eq_of_lt (show 2 < m by omega)]
      _ = j + 1 := by rw [hi']
      _ = i := hj'
    exact add_left_cancel (he.trans (add_zero i).symm)

private def uHeight (x : Fin m → F) : Fin m → F :=
  if h : ∃ i, plane x i then
    x (finRotate m (Classical.choose h)) • axis (Classical.choose h)
  else 0

private lemma tileU_eq_graph (hm : 5 ≤ m) :
    tileU F m = Set.range (fun x : Fin m → F => (x, uHeight x)) := by
  ext p
  change ((p.2 = 0 ∧ ∀ i, ¬plane p.1 i) ∨
    ∃ i, plane p.1 i ∧ p.2 = p.1 (finRotate m i) • axis i) ↔ _
  constructor
  · rintro (⟨hy, hx⟩ | ⟨i, hi, hy⟩)
    · refine ⟨p.1, Prod.ext rfl ?_⟩
      simp [uHeight, show ¬∃ i, plane p.1 i from not_exists.mpr hx, hy]
    · refine ⟨p.1, Prod.ext rfl ?_⟩
      have hex : ∃ i, plane p.1 i := ⟨i, hi⟩
      have he := plane_unique hm (Classical.choose_spec hex) hi
      simp only [uHeight, dite_eq_left hex, he, hy]
  · rintro ⟨x, rfl⟩
    by_cases hx : ∃ i, plane x i
    · exact Or.inr ⟨Classical.choose hx, Classical.choose_spec hx, by simp [uHeight, hx]⟩
    · exact Or.inl ⟨by simp [uHeight, hx], not_exists.mp hx⟩

theorem card_tileU [Finite F] (hm : 5 ≤ m) : (tileU F m).ncard = Nat.card F ^ m := by
  rw [tileU_eq_graph hm, Set.ncard_range_of_injective
    (show Function.Injective (fun x : Fin m → F => (x, uHeight x)) from
      fun _ _ h => congrArg Prod.fst h)]
  simp [Nat.card_fun]

theorem card_tileV [Finite F] : (tileV F m).ncard = Nat.card F ^ m := by
  unfold tileV
  rw [Set.ncard_range_of_injective (by
    intro a b h
    exact congrArg Prod.snd h)]
  simp [Nat.card_fun]

end KrotovTwo
