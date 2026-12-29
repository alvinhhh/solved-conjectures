import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic

/-!
Words are indexed from zero. Their values also start at zero, so the
set of values is an initial segment. This avoids choosing the maximum
separately and includes the empty word exactly once.
-/
set_option autoImplicit false
noncomputable section
namespace CayleyAvoid
open scoped Classical
open Finset

def Packed {ι : Type} (f : ι → ℕ) : Prop :=
  ∀ i : ι, ∀ j : ℕ, j < f i → ∃ k, f k = j

abbrev Word (ι : Type) := { f : ι → ℕ // Packed f }

variable {ι κ : Type}

theorem val_lt [Fintype ι] (f : Word ι) (i : ι) : f.val i < Fintype.card ι := by
  have hi : range (f.val i + 1) ⊆ univ.image f.val := by
    intro x hx
    rw [mem_range] at hx
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with h|h
    · obtain ⟨j,he⟩ := f.property i x h
      exact mem_image.mpr ⟨j,mem_univ _,he⟩
    · exact mem_image.mpr ⟨i,mem_univ _,h.symm⟩
  exact Nat.lt_of_succ_le (by simpa using (card_le_card hi).trans card_image_le)

instance wordFintype [Fintype ι] : Fintype (Word ι) :=
  Fintype.ofInjective (fun f : Word ι => fun i : ι =>
    (⟨f.val i, val_lt f i⟩ : Fin (Fintype.card ι))) (by
      intro f g h
      apply Subtype.ext
      funext i
      exact congrArg Fin.val (congrFun h i))

def reindex (e : ι ≃ κ) (f : Word κ) : Word ι :=
  ⟨f.val ∘ e, fun i j hj => by
    obtain ⟨x,hx⟩ := f.property (e i) j hj
    exact ⟨e.symm x, by simpa using hx⟩⟩

def relabel (e : ι ≃ κ) : Word κ ≃ Word ι where
  toFun := reindex e
  invFun := reindex e.symm
  left_inv f := by ext i; simp [reindex]
  right_inv f := by ext i; simp [reindex]

def Repeated (f : ι → ℕ) (a : ℕ) : Prop :=
  ∃ i j : ι, i ≠ j ∧ f i = a ∧ f j = a

def heavy [Fintype ι] (f : ι → ℕ) : Finset ℕ :=
  (univ.image f).filter (Repeated f)

theorem mem_heavy [Fintype ι] {f : ι → ℕ} {a : ℕ} :
    a ∈ heavy f ↔ Repeated f a := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨i,j,_,hi,_⟩ := h
  exact mem_image.mpr ⟨i,mem_univ _,hi⟩

theorem heavy_reindex [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : ι → ℕ) :
    heavy (f ∘ e.symm) = heavy f := by
  ext a
  rw [mem_heavy,mem_heavy]
  constructor
  · rintro ⟨i,j,h,hi,hj⟩
    exact ⟨e.symm i,e.symm j,e.symm.injective.ne h,hi,hj⟩
  · rintro ⟨i,j,h,hi,hj⟩
    exact ⟨e i,e j,e.injective.ne h,by simpa using hi,by simpa using hj⟩

def Twice (f : ι → ℕ) : Prop :=
  ∀ i j k, f i = f j → f j = f k → i = j ∨ j = k ∨ i = k

variable {n : ℕ}

/-- Occurrences of 123123. -/
def First (f : Fin n → ℕ) : Prop :=
  ∃ a b c d e g : Fin n, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < g ∧
    f a < f b ∧ f b < f c ∧ f a = f d ∧ f b = f e ∧ f c = f g

/-- Occurrences of 111234. -/
def Second (f : Fin n → ℕ) : Prop :=
  ∃ a b c d e g : Fin n, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < g ∧
    f a = f b ∧ f b = f c ∧ f c < f d ∧ f d < f e ∧ f e < f g

def avoidFirst (n : ℕ) := univ.filter (fun f : Word (Fin n) => ¬ First f.val)
def avoidSecond (n : ℕ) := univ.filter (fun f : Word (Fin n) => ¬ Second f.val)

theorem twice_avoids {f : Fin n → ℕ} (h : Twice f) : ¬ Second f := by
  rintro ⟨a,b,c,_,_,_,ha,hb,_,_,_,e,g,_⟩
  rcases h a b c e g with H|H|H
  · exact ha.ne H
  · exact hb.ne H
  · exact (lt_trans ha hb).ne H

end CayleyAvoid
