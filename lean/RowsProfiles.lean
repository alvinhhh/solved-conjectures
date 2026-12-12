import RowsPatterns
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Option

/-! Count fixed-length least representatives by their complete pattern profiles. -/

namespace BinomialRows

variable {α : Type*} [LinearOrder α]

abbrev Slice (α : Type*) [LinearOrder α] (k n : ℕ) :=
  {w : List α // w.length = n ∧ Least k w}

abbrev Profile (α : Type*) (k n : ℕ) :=
  (j : Fin k) → (Fin (j.val + 1) → α) → Fin (n.choose (j.val + 1) + 1)

def profile {k n : ℕ} (w : Slice α k n) : Profile α k n :=
  fun j v => ⟨occ (List.ofFn v) w.val, Nat.lt_succ_of_le (by
    simpa only [w.property.1, List.length_ofFn] using occ_bound (List.ofFn v) w.val)⟩

theorem profile_injective {k n : ℕ} : Function.Injective (profile (α := α) (k := k) (n := n)) := by
  intro v w he
  have equiv : Equivalent k v.val w.val := by
    intro p hp
    cases p with
    | nil => simp only [occ]
    | cons a p =>
      let j : Fin k := ⟨p.length, hp⟩
      have eq := congrArg Fin.val (congrFun (congrFun he j) (a::p).get)
      change occ (List.ofFn (a::p).get) v.val = occ (List.ofFn (a::p).get) w.val at eq
      simpa only [List.ofFn_get] using eq
  have rev : Equivalent k w.val v.val := fun p hp => (equiv p hp).symm
  apply Subtype.ext
  exact Std.Trichotomous.trichotomous (r := List.Lex (· < ·)) _ _
    (w.property.2 _ equiv) (v.property.2 _ rev)

variable [Fintype α]

noncomputable instance sliceFintype (k n : ℕ) : Fintype (Slice α k n) :=
  Fintype.ofInjective profile profile_injective

def capacity (q k n : ℕ) : ℕ :=
  ∏ j : Fin k, (n.choose (j.val + 1) + 1) ^ (q ^ (j.val + 1))

theorem class_upper (α : Type*) [LinearOrder α] [Fintype α] (k n : ℕ) :
    Fintype.card (Slice α k n) ≤ capacity (Fintype.card α) k n := by
  have h := Fintype.card_le_of_injective profile (profile_injective (α := α) (k := k) (n := n))
  unfold Profile at h
  rw [Fintype.card_pi] at h
  simpa only [Fintype.card_fun, Fintype.card_fin, capacity] using h

end BinomialRows
