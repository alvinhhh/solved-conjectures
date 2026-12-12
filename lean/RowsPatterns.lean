import Mathlib.Data.List.Count
import Mathlib.Data.List.Lex
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Scattered subword counts and cancellation for arbitrary positive order. -/
namespace BinomialRows

variable {α : Type*} [LinearOrder α]

/-- Each embedding either avoids the first position or uses it for the
first letter of the pattern. The empty pattern has one embedding. -/
def occ : List α → List α → ℕ
  | [], _ => 1
  | _ :: _, [] => 0
  | a :: p, b :: w => occ (a :: p) w + if a = b then occ p w else 0

theorem occ_bound (p w : List α) : occ p w ≤ w.length.choose p.length := by
  induction w generalizing p with
  | nil =>
    cases p with
    | nil => exact le_rfl
    | cons => exact Nat.zero_le _
  | cons b w ih =>
    cases p with
    | nil => simp [occ]
    | cons a p =>
      rw [occ, List.length_cons, List.length_cons, Nat.choose_succ_succ, Nat.add_comm]
      refine Nat.add_le_add ?_ (ih (a::p))
      split
      · exact ih p
      · exact Nat.zero_le _

theorem occ_one (a : α) (w : List α) : occ [a] w = w.count a := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    by_cases h : a = b
    · subst b
      simp [occ, ih]
    · rw [occ, ite_eq_right h, Nat.add_zero, List.count_cons_of_ne (Ne.symm h), ih]

theorem occ_snoc (p w : List α) (a b : α) :
    occ (p ++ [a]) (w ++ [b]) = occ (p ++ [a]) w + if a = b then occ p w else 0 := by
  induction w generalizing p with
  | nil =>
    cases p with
    | nil => simp [occ]
    | cons x p =>
      cases p <;> simp [occ]
  | cons y w ih =>
    cases p with
    | nil =>
      rw [List.nil_append, occ_one, occ_one, List.count_append, occ]
      by_cases h : a = b
      · subst b
        simp
      · simp [Ne.symm h, h]
    | cons x p =>
      have ih' := ih (x::p)
      rw [List.cons_append] at ih'
      simp only [List.cons_append, occ]
      rw [ih', ih p]
      split <;> split <;> omega

def Equivalent (k : ℕ) (v w : List α) : Prop :=
  ∀ p : List α, p.length ≤ k → occ p v = occ p w

def Least (k : ℕ) (w : List α) : Prop :=
  ∀ v, Equivalent k v w → ¬ List.Lex (· < ·) v w

variable {k : ℕ} {v w : List α}

theorem equiv_suffix (h : Equivalent k v w) (z : List α) :
    Equivalent k (v ++ z) (w ++ z) := by
  induction z using List.reverseRecOn with
  | nil => simpa
  | append_singleton z b ih =>
    rw [← List.append_assoc, ← List.append_assoc]
    intro p hp
    induction p using List.reverseRecOn with
    | nil => simp only [occ]
    | append_singleton p a _ =>
      have hl : p.length ≤ k := by simp at hp; omega
      rw [occ_snoc, occ_snoc, ih _ hp, ih p hl]

theorem equiv_cons (a : α) :
    Equivalent k (a :: v) (a :: w) ↔ Equivalent k v w := by
  constructor
  · intro h p hp
    induction p with
    | nil => simp only [occ]
    | cons x p ih =>
      have e := h (x::p) hp
      have hl : p.length ≤ k := by simp at hp; omega
      rw [occ, occ, ih hl] at e
      exact Nat.add_right_cancel e
  · intro h p hp
    cases p with
    | nil => rfl
    | cons x p =>
      have hl : p.length ≤ k := by simp at hp; omega
      rw [occ, occ, h _ hp, h p hl]

private theorem length_sum [Fintype α] (w : List α) :
    ∑ a : α, w.count a = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih, List.length_cons]
    simp

theorem equiv_length [Fintype α] (hk : 1 ≤ k) (h : Equivalent k v w) :
    v.length = w.length := by
  rw [← length_sum v, ← length_sum w]
  apply Finset.sum_congr rfl
  intro a _
  rw [← occ_one, ← occ_one]
  exact h [a] hk

private theorem lex_suffix (he : List.Lex (· < ·) v w) (hl : v.length = w.length)
    (z : List α) : List.Lex (· < ·) (v ++ z) (w ++ z) := by
  induction v generalizing w with
  | nil =>
    cases w with
    | nil => exact (List.not_lex_nil he).elim
    | cons => simp at hl
  | cons a v ih =>
    cases w with
    | nil => exact (List.not_lex_nil he).elim
    | cons b w =>
      rw [List.cons_append, List.cons_append]
      rcases List.cons_lex_cons_iff.mp he with h | ⟨rfl,h⟩
      · exact .rel h
      · exact .cons (ih h (by simpa using hl))

theorem least_prefix [Fintype α] (hk : 1 ≤ k) (w z : List α)
    (h : Least k (w ++ z)) : Least k w := by
  intro v hv he
  exact h _ (equiv_suffix hv z) (lex_suffix he (equiv_length hk hv) z)

theorem least_cons [Fintype α] (hk : 1 ≤ k) {a : α} (ha : ∀ x, a ≤ x) (w : List α) :
    Least k (a :: w) ↔ Least k w := by
  constructor
  · intro h v hv he
    exact h _ ((equiv_cons a).mpr hv) (.cons he)
  · intro h v hv he
    cases v with
    | nil =>
      have hl := equiv_length hk hv
      simp at hl
    | cons b v =>
      rcases List.cons_lex_cons_iff.mp he with hb | ⟨rfl, hvw⟩
      · exact (not_lt_of_ge (ha b)) hb
      · exact h v ((equiv_cons _).mp hv) hvw

theorem least_pad [Fintype α] (hk : 1 ≤ k) {a : α} (ha : ∀ x, a ≤ x)
    (n : ℕ) (w : List α) : Least k (List.replicate n a ++ w) ↔ Least k w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, least_cons hk ha, ih]

end BinomialRows
