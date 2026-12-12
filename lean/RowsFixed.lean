import RowsAnswer
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Count

/-! At a fixed length there is at most one least representative per
ternary profile. Two letter counts and three pair counts suffice. -/

namespace TernaryRows

theorem length_counts (w : Word) : w.length = w.count A + w.count B + w.count C := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases (by decide : ∀ x : Letter, x = A ∨ x = B ∨ x = C) a with rfl | rfl | rfl <;>
      simp +decide [ih] <;> omega

abbrev FixedWord (n : ℕ) := {w : Word // w.length = n ∧ Least w}

private theorem pair_le (x y : Letter) (w : Word) :
    pairs x y w ≤ w.count x * w.count y := by
  induction w with
  | nil => simp [pairs]
  | cons a w ih =>
    have hy : w.count y ≤ (a :: w).count y := by rw [List.count_cons]; omega
    by_cases ha : a = x
    · subst a
      rw [pairs, ite_eq_left rfl, List.count_cons_self]
      refine le_trans ?_ (Nat.mul_le_mul_left _ hy)
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right ih _
    · rw [pairs, ite_eq_right ha, Nat.add_zero, List.count_cons_of_ne ha]
      exact ih.trans (Nat.mul_le_mul_left _ hy)

private def lettersAt {n : ℕ} (w : FixedWord n) (x : Letter) : Fin (n+1) :=
  ⟨w.val.count x, Nat.lt_succ_of_le (List.count_le_length.trans_eq w.property.1)⟩

private def pairsAt {n : ℕ} (w : FixedWord n) (x y : Letter) : Fin (n^2+1) :=
  ⟨pairs x y w.val, Nat.lt_succ_of_le (by
    rw [pow_two]
    exact (pair_le x y w.val).trans (Nat.mul_le_mul
      (List.count_le_length.trans_eq w.property.1) (List.count_le_length.trans_eq w.property.1)))⟩

private def signature {n : ℕ} (w : FixedWord n) :
    (Fin (n+1) × Fin (n+1)) × Fin (n^2+1) × Fin (n^2+1) × Fin (n^2+1) :=
  ((lettersAt w A, lettersAt w B), pairsAt w C A, pairsAt w C B, pairsAt w B A)

private theorem signature_injective {n : ℕ} : Function.Injective (signature (n := n)) := by
  intro u v h
  simp only [signature, Prod.mk.injEq, Fin.ext_iff, lettersAt, pairsAt] at h
  obtain ⟨⟨ha,hb⟩, hca,hcb,hba⟩ := h
  have hc : u.val.count C = v.val.count C := by
    have hlen := u.property.1.trans v.property.1.symm
    rw [length_counts u.val, length_counts v.val, ha, hb] at hlen
    exact Nat.add_left_cancel hlen
  have he := (same_iff u.val v.val).mp ⟨ha,hb,hc,hca,hcb,hba⟩
  have rev : Equivalent v.val u.val :=
    ⟨fun x => (he.1 x).symm, fun x y => (he.2 x y).symm⟩
  apply Subtype.ext
  exact Std.Trichotomous.trichotomous (r := List.Lex (· < ·)) _ _
    (v.property.2 _ he) (u.property.2 _ rev)

noncomputable instance fixedFintype (n : ℕ) : Fintype (FixedWord n) :=
  Fintype.ofInjective signature signature_injective

theorem class_upper (n : ℕ) :
    Fintype.card (FixedWord n) ≤ (n+1)^2 * (n^2+1)^3 := by
  have h := Fintype.card_le_of_injective signature (signature_injective (n := n))
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero,
    one_mul, Nat.mul_assoc] using h

end TernaryRows
