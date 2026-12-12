import StreamCuts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A common block determines the same changes of ranks at every marker. -/
noncomputable section
namespace BinomialRows.Stream
open Finset
variable {α : Type*} [LinearOrder α] {z : α}
  {n d a C r b B : ℕ} {R S : Other z → ℕ → ℕ} {w v u l : List α}

def shift (u v : List α) (x : α) : ℤ := (v.count x : ℤ) - u.count x

theorem shift_sum [Fintype α] (z : α) (e : u.length = v.length) :
    shift u v z + ∑ j : Other z, shift u v j.val = 0 := by
  have he : ((v.count z : ℤ) + ∑ j : Other z, (v.count j.val : ℤ)) =
      (u.count z : ℤ) + ∑ j : Other z, (u.count j.val : ℤ) := by
    rw [← Nat.cast_sum,← Nat.cast_sum]
    exact_mod_cast ((count_length z v).trans (e.symm.trans (count_length z u).symm))
  unfold shift
  rw [sum_sub_distrib]
  omega

theorem Contains.matching {u' t t' : List α} (hc : Contains z a C u l)
    (h : StreamWord z n d R (u ++ l ++ t)) (h' : StreamWord z n d S (u' ++ l ++ t'))
    (i : ℕ) (ha : a ≤ i) (hb : i < a+C) :
    ∃ i' : ℕ, i' ≤ n ∧ (i' : ℤ) = i + shift u u' z ∧
      ∀ j : Other z, (S j i' : ℤ) = R j i + shift u u' j.val := by
  obtain ⟨hlo,hhi⟩ := hc
  rw [List.count_append] at hhi
  obtain ⟨p,q,rfl,hp⟩ := split_at (show i-u.count z < l.count z by omega)
  have e : (u ++ p).count z = i := by rw [List.count_append]; omega
  refine ⟨(u' ++ p).count z,?_,?_,?_⟩
  · have g := h'.refs
    simp only [List.count_append,List.count_cons_self] at g
    rw [List.count_append]
    omega
  · unfold shift
    rw [List.count_append]
    omega
  · intro j
    have f := h.track j (u ++ p) (q ++ t) (by simp)
    have g := h'.track j (u' ++ p) (q ++ t') (by simp)
    rw [e] at f
    rw [← f,← g,List.count_append,List.count_append]
    unfold shift
    omega

theorem Contains.inside (hc : Contains z a C u l) (h : (u ++ l).length ≤ n) :
    a+C ≤ n := hc.2.trans (List.count_le_length.trans h)

theorem slot_strict (h : r*B ≤ n)
    (cov : ∀ b < r, Contains z (slot z C (takeTo n r B b w) * C) C
      (takeTo n r B b w) (piece n r B b w)) (hc : 0 < C) {i j : ℕ}
    (hij : i < j) (hj : j < r) :
    slot z C (takeTo n r B i w) < slot z C (takeTo n r B j w) := by
  have g := (cov i (hij.trans hj)).2
  rw [← cut_append h (hij.trans hj)] at g
  have e := g.trans ((count_mono z w (cut_mono h (show i+1 ≤ j from hij))).trans (cov j hj).1)
  exact lt_of_mul_lt_mul_right (lt_of_lt_of_le (Nat.lt_add_of_pos_right hc) e) (Nat.zero_le _)

end BinomialRows.Stream

#print axioms BinomialRows.Stream.shift
#print axioms BinomialRows.Stream.shift_sum
#print axioms BinomialRows.Stream.Contains.matching
#print axioms BinomialRows.Stream.Contains.inside
#print axioms BinomialRows.Stream.slot_strict
