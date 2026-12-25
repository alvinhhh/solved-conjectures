import WindowBlocks
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace FiveWindow
open Finset

/-- Counts at offsets -2 through 2, including the obstruction at sizes 2 mod 4. -/
def Admissible (m a b c d e : ℕ) : Prop :=
  a+b+c+d+e = m ∧ 2*a+b = d+2*e ∧ (m%4 ≠ 2 ∨ 0 < b+c+d)

private def color (i : ℕ) : ℤ := if i%4 < 2 then 1 else -1

private lemma opposite {i j : ℕ} (h : (j:ℤ) - i = 2 ∨ (j:ℤ) - i = -2) :
    color j = -color i := by
  unfold color
  split_ifs <;> omega

private lemma color_blocks (k : ℕ) : ∑ i ∈ range (4*k), color i = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    norm_num [sum_range_succ, color, Nat.add_mod]

private lemma pure_long {m : ℕ} (p : Equiv.Perm (Fin m))
    (h : ∀ i, ((p i).val:ℤ) - i.val = 2 ∨ ((p i).val:ℤ) - i.val = -2) :
    m%4 ≠ 2 := by
  intro hm
  have hcol : (∑ i : Fin m, color i.val) = 2 := by
    rw [Fin.sum_univ_eq_sum_range color, show m = 4*(m/4)+2 by omega,
      sum_range_add, color_blocks]
    norm_num [sum_range_succ, color, Nat.add_mod]
  have neg : (∑ i : Fin m, color (p i).val) = - ∑ i : Fin m, color i.val := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => opposite (h i)
  rw [Equiv.sum_comp p (fun i => color i.val), hcol] at neg
  omega

variable {m a b c d e : ℕ}

theorem necessary (h : Hits m a b c d e) : Admissible m a b c d e := by
  obtain ⟨p,hp⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have hx := hp (fun _ => 1)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hx
    exact_mod_cast hx.symm
  · have hx := hp (fun z => z)
    simp only [Int.cast_sub, Int.cast_natCast, sum_sub_distrib, Int.cast_neg,
      Int.cast_ofNat, Int.cast_one, Int.cast_zero] at hx
    rw [Equiv.sum_comp p (fun i => (i.val:ℝ)), sub_self] at hx
    have hy : 2*(a:ℝ) + b = d+2*(e:ℝ) := by linarith
    exact_mod_cast hy
  · by_cases hm : 0 < b+c+d
    · exact .inr hm
    left
    apply pure_long p
    let f : ℤ → ℝ := fun z => if z=2 ∨ z= -2 then 0 else 1
    have hx := hp f
    have hh : ∀ i : Fin m, 0 ≤ f (((p i).val:ℤ) - i.val) := by
      intro i
      unfold f
      split <;> norm_num
    have hz : ∑ i : Fin m, f (((p i).val:ℤ) - i.val) = 0 := by
      rw [hx]
      norm_num [f, show b=0 by omega, show c=0 by omega, show d=0 by omega]
    intro i
    have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => hh i)).mp hz i (mem_univ _)
    by_contra hn
    simp [f,hn] at hi

private lemma restore {n u v w x y : ℕ} (h : Hits n u v w x y)
    (hm : n = m) (ha : u = a) (hb : v = b) (hc : w = c) (hd : x = d) (he : y = e) :
    Hits m a b c d e := by
  subst_vars
  exact h

private lemma ends (ht : a+b+c+d+e = m) (hs : 2*a+b = d+2*e)
    (he : a = 0 ∨ e = 0) : Admissible m a b c d e := by
  refine ⟨ht, hs, ?_⟩
  by_cases h : 0 < b+c+d
  · exact .inr h
  have hm : m = 0 := by omega
  exact .inl (by rw [hm]; decide)

set_option maxHeartbeats 750000 in
/-- Strong induction removes two long pairs, or absorbs the last pair in one small block. -/
theorem realize (h : Admissible m a b c d e) : Hits m a b c d e := by
  induction m using Nat.strong_induction_on generalizing a b c d e with
  | h m ih =>
    obtain ⟨ht, hs, hp⟩ := h
    by_cases hm : m = 0
    · apply restore empty <;> omega
    by_cases h0 : 2 ≤ a ∧ 2 ≤ e
    · have r := @ih (m-4) (by omega) (a-2) b c d (e-2)
        (by unfold Admissible; omega)
      apply restore (glue double r) <;> omega
    by_cases h1 : 1 ≤ a ∧ 1 ≤ e
    · by_cases hc : 1 ≤ c
      · have r := @ih (m-3) (by omega) (a-1) b (c-1) d (e-1)
          (by apply ends <;> omega)
        apply restore (glue withFixed r) <;> omega
      by_cases ha : e < a
      · have r := @ih (m-5) (by omega) (a-2) b c (d-2) (e-1)
          (by apply ends <;> omega)
        apply restore (glue withTriL r) <;> omega
      by_cases he : a < e
      · have r := @ih (m-5) (by omega) (a-1) (b-2) c d (e-2)
          (by apply ends <;> omega)
        apply restore (glue withTriR r) <;> omega
      have had : 1 ≤ b ∧ 1 ≤ d := by omega
      have r := @ih (m-4) (by omega) (a-1) (b-1) c (d-1) (e-1)
        (by apply ends <;> omega)
      apply restore (glue withAdjacent r) <;> omega
    by_cases hc : 1 ≤ c
    · have r := @ih (m-1) (by omega) a b (c-1) d e
        (by apply ends <;> omega)
      apply restore (glue fixed r) <;> omega
    by_cases ha : e < a
    · have r := @ih (m-3) (by omega) (a-1) b c (d-2) e
        (by apply ends <;> omega)
      apply restore (glue triL r) <;> omega
    by_cases he : a < e
    · have r := @ih (m-3) (by omega) a (b-2) c d (e-1)
        (by apply ends <;> omega)
      apply restore (glue triR r) <;> omega
    have r := @ih (m-2) (by omega) a (b-1) c (d-1) e
      (by apply ends <;> omega)
    apply restore (glue adjacent r) <;> omega

theorem hits_iff : Hits m a b c d e ↔ Admissible m a b c d e :=
  ⟨necessary, realize⟩


end FiveWindow

#print axioms FiveWindow.Admissible
#print axioms FiveWindow.necessary
#print axioms FiveWindow.realize
#print axioms FiveWindow.hits_iff
