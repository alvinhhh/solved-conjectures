import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-! The first two interior layers force a whole extra copy of the layer
outside the image. The layer relation can be any connected simple graph. -/

namespace CayleyLayers

variable {A V : Type*} [AddCommGroup A]

def adjacent (E : V → V → Prop) (i : ℕ) (x : V) (j : ℕ) (y : V) : Prop :=
  ((i + 1 = j ∨ j + 1 = i) ∧ x = y) ∨ (i = j ∧ E x y)

def saturated (a : ℕ) (S : Set A) (f : ℕ → V → A) (i : ℕ) : Prop :=
  ∀ x t, t - f i x ∈ S → ∃ j < a, ∃ y, t = f j y

variable {a : ℕ} {f : ℕ → V → A} {S : Set A} {E : V → V → Prop}

structure Layers (a : ℕ) (E : V → V → Prop) (f : ℕ → V → A) (S : Set A) : Prop where
  length : 4 ≤ a
  inj : ∀ {i x j y}, i < a → j < a → f i x = f j y → i = j ∧ x = y
  induced : ∀ {i j}, i < a → j < a → ∀ x y, f j y - f i x ∈ S ↔ adjacent E i x j y
  first : saturated a S f 1
  second : saturated a S f 2

theorem axial (L : Layers a E f S) (x : V) : f 0 x + f 2 x - f 1 x = f 1 x := by
  have ha := L.length
  have h₀ : f 0 x + f 2 x - f 1 x - f 2 x ∈ S := by
    rw [show f 0 x + f 2 x - f 1 x - f 2 x = f 0 x - f 1 x by abel]
    exact (L.induced (by omega) (by omega) x x).mpr (.inl ⟨.inr rfl, rfl⟩)
  have h₂ : f 0 x + f 2 x - f 1 x - f 0 x ∈ S := by
    rw [show f 0 x + f 2 x - f 1 x - f 0 x = f 2 x - f 1 x by abel]
    exact (L.induced (by omega) (by omega) x x).mpr (.inl ⟨.inl rfl, rfl⟩)
  obtain ⟨i, hi, y, he⟩ := L.second x _ h₀
  rw [he] at h₀ h₂ ⊢
  have u := (L.induced (by omega) hi x y).mp h₀
  have v := (L.induced (by omega) hi x y).mp h₂
  unfold adjacent at u v
  rcases u with ⟨hu, rfl⟩ | ⟨hu, _⟩ <;> rcases v with ⟨hv, _⟩ | ⟨hv, _⟩
  · rw [show i = 1 by omega]
  all_goals omega

theorem transport (L : Layers a E f S) {x y : V} (he : E x y) :
    f 0 x - f 1 x = f 0 y - f 1 y := by
  have ha := L.length
  let t := f 0 x + f 1 y - f 1 x
  have h₀ : t - f 1 y ∈ S := by
    rw [show t - f 1 y = f 0 x - f 1 x by unfold t; abel]
    exact (L.induced (by omega) (by omega) x x).mpr (.inl ⟨.inr rfl, rfl⟩)
  have h₁ : t - f 0 x ∈ S := by
    rw [show t - f 0 x = f 1 y - f 1 x by unfold t; abel]
    exact (L.induced (by omega) (by omega) x y).mpr (.inr ⟨rfl, he⟩)
  have hn : t ≠ f 1 x := by
    intro h
    have heq : f 1 y = f 2 x := by
      apply add_left_cancel (a := f 0 x)
      apply add_right_cancel (b := -f 1 x)
      simp only [← sub_eq_add_neg]
      exact h.trans (axial L x).symm
    have := (L.inj (by omega) (by omega) heq).1
    omega
  obtain ⟨i, hi, z, hz⟩ := L.first y _ h₀
  rw [hz] at h₀ h₁
  have u := (L.induced (by omega) hi y z).mp h₀
  have v := (L.induced (by omega) hi x z).mp h₁
  have eq : t = f 0 y := by
    unfold adjacent at u v
    rcases u with ⟨hu, rfl⟩ | ⟨hu, _⟩ <;> rcases v with ⟨hv, hx⟩ | ⟨hv, _⟩
    · omega
    · exact hz.trans (by rw [← hv])
    · subst i
      exact (hn (hz.trans (by rw [hx]))).elim
    · omega
  calc
    _ = t - f 1 y := by unfold t; abel
    _ = _ := by rw [eq]

/-- A translate of the boundary misses the entire product. -/
theorem holes (L : Layers a E f S)
    (conn : ∀ g : V → A, (∀ x y, E x y → g x = g y) → ∀ x y, g x = g y) :
    ∃ h : V → A, Function.Injective h ∧ ∀ x i, i < a → ∀ y, h x ≠ f i y := by
  have ha := L.length
  let d := fun x => f 0 x - f 1 x
  have hd : ∀ x y, d x = d y := conn d fun _ _ e => transport L e
  refine ⟨fun x => f 0 x + d x, ?_, ?_⟩
  · intro x y h
    change f 0 x + d x = f 0 y + d y at h
    rw [hd x y] at h
    exact (L.inj (by omega) (by omega) (add_right_cancel h)).2
  · intro x i hi y h
    change f 0 x + d x = f i y at h
    have hh : f i y - f 0 x ∈ S := by
      rw [← h, add_sub_cancel_left]
      exact (L.induced (by omega) (by omega) x x).mpr (.inl ⟨.inr rfl, rfl⟩)
    rcases (L.induced (by omega) hi x y).mp hh with ⟨h₁, rfl⟩ | ⟨h₁, he⟩
    · rw [show i = 1 by omega] at h
      have heq : f 0 x = f 2 x := by
        apply add_left_cancel (a := f 0 x)
        apply add_right_cancel (b := -f 1 x)
        simp only [← sub_eq_add_neg]
        rw [axial L x]
        exact (show f 0 x + f 0 x - f 1 x = f 0 x + d x by unfold d; abel).trans h
      have := (L.inj (by omega) (by omega) heq).1
      omega
    · subst i
      rw [hd x y] at h
      have eq : f 0 x = f 1 y := by
        apply add_right_cancel (b := d y)
        rw [h]
        unfold d
        abel
      have := (L.inj (by omega) (by omega) eq).1
      omega

theorem host_bound [Fintype V] [Fintype A] (L : Layers a E f S)
    (conn : ∀ g : V → A, (∀ x y, E x y → g x = g y) → ∀ x y, g x = g y) :
    (a + 1) * Fintype.card V ≤ Fintype.card A := by
  obtain ⟨h, hi, hmiss⟩ := holes L conn
  let b : (Fin a × V) ⊕ V → A := Sum.elim (fun x => f x.1.val x.2) h
  have hb : Function.Injective b := by
    rintro (⟨i, x⟩ | x) (⟨j, y⟩ | y) he
    · obtain ⟨e, rfl⟩ := L.inj i.isLt j.isLt (show f _ x = f _ y from he)
      rw [Fin.ext e]
    · exact (hmiss y i i.isLt x he.symm).elim
    · exact (hmiss x j j.isLt y he).elim
    · exact congrArg Sum.inr (hi he)
  simpa [Fintype.card_sum, Fintype.card_prod, add_mul] using Fintype.card_le_of_injective b hb

end CayleyLayers

#print axioms CayleyLayers.adjacent
#print axioms CayleyLayers.saturated
#print axioms CayleyLayers.Layers
#print axioms CayleyLayers.axial
#print axioms CayleyLayers.transport
#print axioms CayleyLayers.holes
#print axioms CayleyLayers.host_bound
