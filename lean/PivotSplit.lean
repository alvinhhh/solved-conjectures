import PivotSymmetry
import PivotExpansion
import Telescope

/-!
At quota m+1, remove one distinguished marked voter and sort the orders
according to which side of the pivot receives that voter on reinsertion.
Each of the two contributions is bounded by one quarter.
-/
namespace GLT

private def inserted (b : List ℕ) (m : ℕ) (H : ℤ) : ℚ :=
  subs b (fun i j w => term m (i+1) j (H-w))

private theorem insert_split (a : ℕ) (b : List ℕ) (m : ℕ) :
    score (a::b) m ((m:ℤ)+1) =
      inserted b m b.sum + inserted b m ((m:ℤ)+1-a) := by
  rw [score, subs, subs_add]
  congr 1
  · rw [inserted, subs_reverse]
    apply subs_congr
    intro i j w _ hw _
    rw [show (m:ℤ)+1-↑(b.sum-w)=(m:ℤ)+1-((b.sum:ℤ)-w) by omega, term_reverse]
  · unfold inserted
    apply subs_congr
    intro i j w _ _ _
    rw [show (m:ℤ)+1-↑(w+a)=(m:ℤ)+1-a-w by omega]

private theorem term_pre (m i j : ℕ) (u : ℤ) :
    term m (i+1) j u =
      term m i j u * ((u:ℚ)+i) / ((m:ℚ)+i+j+1) := by
  by_cases h : 0 < u ∧ u ≤ m
  · simp only [term,ite_eq_left h, show i+1+j=i+j+1 by omega,
      Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hu : (u.toNat:ℚ) = (u:ℚ) := by
      exact_mod_cast (show (u.toNat:ℤ) = u by omega)
    rw [hu, show (m:ℚ)+1+(i+j) = (m:ℚ)+i+j+1 by ring]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp [term,h]

private theorem quadratic (N R a : ℚ) (hn : 0 < N) (hr : R < N) (ha : 0 ≤ a) :
    4 * (a * R / (N+1)) ≤ N/(N+1) * (a * N / (N-R)) := by
  have h : 4 * R * (N-R) ≤ N * N := by nlinarith [sq_nonneg (N-2*R)]
  have h₁ := mul_le_mul_of_nonneg_left h ha
  have hd := sub_pos.mpr hr
  field_simp
  linarith

def fraction (n : ℕ) : ℚ := (n:ℚ)/(n+1)

theorem fraction_mono {n N : ℕ} (h : n ≤ N) : fraction n ≤ fraction N := by
  unfold fraction
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (n:ℚ) ≤ N by exact_mod_cast h]

private theorem insert_term (m i j : ℕ) (u : ℤ) (hm : 0 < m) (h : u < (m:ℤ))
    (he : j = 0 → u < 0) :
    4 * term m (i+1) j (u+1) ≤
      fraction (m+(i+j)) * (term m i j (u+1) * ((m:ℚ)+i+j) / ((m:ℚ) - 1 - (u:ℚ) + j)) := by
  by_cases hu : 0 ≤ u
  · have hj : 0 < j := by omega
    have h' : (u:ℚ)+1+i < (m:ℚ)+i+j := by
      exact_mod_cast (show u+1+i < (m:ℤ)+i+j by omega)
    rw [term_pre, Int.cast_add, Int.cast_one,
      show (m:ℚ)-1-u+j=(m:ℚ)+i+j-(u+1+i) by ring]
    rw [fraction, Nat.cast_add, Nat.cast_add, ← add_assoc (m:ℚ) i j]
    exact quadratic _ _ _ (by positivity) h' (term_nonneg ..)
  · have hn : ¬ (0 < u+1 ∧ u+1 ≤ (m:ℤ)) := by omega
    simp [term,hn]

private theorem insert_upper (b : List ℕ) (m : ℕ) (H : ℤ)
    (hm : 0<m) (ha : b.sum ≤ m) (hh : H ≤ (b.sum:ℤ)) :
    inserted b m H ≤ fraction (m+b.length)/4 := by
  by_cases hp : 0 < H
  · let t := H-1
    have ht : t < (b.sum:ℤ) := by unfold t; omega
    have htm : t < (m:ℤ) := by omega
    have h₁ := cycle_bound b m t hm ha (by unfold t; omega) ht
    rw [cycle_expansion b m t hm ht htm] at h₁
    have h₂ : 4 * inserted b m H ≤ fraction (m+b.length) := by
      have he := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ fraction (m+b.length) by unfold fraction; positivity)
      rw [mul_one] at he
      refine le_trans ?_ he
      rw [inserted, ← subs_mul, ← subs_mul]
      apply subs_mono
      intro i j w hl _ hlast
      rw [← hl, show H - w = t - w + 1 by unfold t; omega]
      exact insert_term m i j (t-w) hm (by omega) (by omega)
    linarith
  · have hn : inserted b m H = score b 0 H := by
      unfold inserted score
      apply subs_congr
      intro i j w _ _ _
      rw [term, term, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hn, score_zero]
    unfold fraction
    positivity

theorem big_ballot (a : ℕ) (b : List ℕ) (m : ℕ) (hm : 0 < m)
    (ha : b.sum ≤ m) (ht : m+1 ≤ a + b.sum) :
    score (a::b) m ((m:ℤ)+1) ≤ fraction (m+b.length)/2 := by
  rw [insert_split]
  linarith [insert_upper b m b.sum hm ha le_rfl,
    insert_upper b m ((m:ℤ)+1-a) hm ha (by omega)]

#print axioms big_ballot
end GLT
