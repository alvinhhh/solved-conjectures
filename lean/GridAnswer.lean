import GridExtend
import GridShift

/-! The exact refinement factor on the translated six-cell family. -/
namespace GridScale
open Finset

/-- Translate to the right, extending by the initial value on the left. -/
def translate (p : ℕ) (u : ℕ → ℕ) (i : ℕ) : ℕ := u (i-p)

theorem tail_translate (p : ℕ) (u : ℕ → ℕ) : tail p (translate p u) = u := by
  funext i
  simp [tail, translate]

theorem total_translate {u : ℕ → ℕ} (hu : u 0 = 0) (p q : ℕ) :
    total (p+q) (translate p u) = total q u := by
  have hz : total p (translate p u) = 0 := by
    apply sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    rw [translate, show i-p = 0 by omega, hu]
  rw [total_add, hz, zero_add]
  exact congrArg (total q) (tail_translate p u)

theorem score_translate (n a b : ℕ) :
    score n a b (translate (2*n) witness) = amount a b 26 53 := by
  have hz : diagonal n (translate (2*n) witness) = 0 := by
    apply sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    rw [translate, show 2*i-2*n = 0 by omega]
    rfl
  rw [score, hz, Nat.mul_zero, zero_add, tail_translate]
  rfl

theorem steps_mono {u : ℕ → ℕ} (hu : Steps u) {i j : ℕ} (h : i ≤ j) : u i ≤ u j := by
  induction j, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j _ ih => exact Nat.le_trans ih (hu j).1

theorem translate_steps {u : ℕ → ℕ} (hu : Steps u) (p : ℕ) : Steps (translate p u) := by
  intro i
  unfold translate
  by_cases h : i < p
  · rw [show i-p=0 by omega, show i+1-p=0 by omega]
    omega
  · rw [show i+1-p=i-p+1 by omega]
    exact hu _

theorem shift_zero {m : ℕ} (hm : 2 ≤ m) : shifted m 0 = 0 := by
  unfold shifted
  have h1 := reached_cases m 0
  have h2 := reached_cases (2*m) 0
  have h3 := reached_cases (4*m-1) 0
  have h4 := reached_cases (4*m) 0
  omega

/-- When a pair crosses the join, clipping the indices increases their sum.
Reduce them back to the required antidiagonal and use monotonicity. -/
theorem shift_larger {m i j t : ℕ} (hm : 2 ≤ m) (hi : i < 6*m) (hj : j < 6*m)
    (ht : t < 11) (he : (t+1)*m ≤ i+j+1) : witness t ≤ shifted m i + shifted m j := by
  have hp : 0 < (t+1)*m := Nat.mul_pos (by omega) (by omega)
  let s := (t+1)*m-1
  let l := min s i
  have hl : l ≤ i := min_le_right _ _
  have hr : s-l ≤ j := by unfold l s; omega
  have hc : l+(s-l)+1 = (t+1)*m := by unfold l s; omega
  exact Nat.le_trans (shift_test m hm l (s-l) t (by omega) (by omega) ht hc)
    (Nat.add_le_add (steps_mono (shift_steps m hm) hl) (steps_mono (shift_steps m hm) hr))

theorem translated_test (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    Test (n+6) m (translate (n*m) (shifted m)) (translate (2*n) witness) := by
  refine ⟨?_, translate_steps (shift_steps m hm) _, ?_⟩
  · rw [translate, Nat.zero_sub, shift_zero hm]
  intro i j t hi hj ht he
  rw [Nat.add_mul] at hi hj
  unfold translate
  by_cases h : t < 2*n
  · rw [show t-2*n=0 by omega]
    exact Nat.zero_le _
  · have ht' : t+1 = 2*n+(t-2*n+1) := by omega
    rw [ht', Nat.add_mul, Nat.mul_assoc] at he
    exact shift_larger hm (by omega) (by omega) (by omega) (by omega)

theorem sufficient {n m a b : ℕ} (ha : a ≤ b) (hcut : 4*b < m*a) : Excludes n m a b := by
  have hm : 2 ≤ m := by
    by_contra! h
    have h' := Nat.mul_le_mul_right a (show m ≤ 1 by omega)
    omega
  refine ⟨_, _, translated_test n hm, ?_⟩
  rw [Nat.add_mul, total_translate (shift_zero hm), score_translate]
  rw [show total (6*m) (shifted m) = 13*m+1 from shift_sum m hm]
  exact weight_strict ha hcut

/-- For k=n+6 cells and 0<a/b≤1, a distinct-threshold test on the km-grid
rejects the specified mixture exactly when m(a/b)>4. -/
theorem exact_refinement (n m a b : ℕ) (_hm : 0 < m) (_ha : 0 < a) (hab : a ≤ b) :
    Excludes n m a b ↔ 4*b < m*a :=
  ⟨necessary hab, sufficient hab⟩

end GridScale

#print axioms GridScale.translate
#print axioms GridScale.tail_translate
#print axioms GridScale.total_translate
#print axioms GridScale.score_translate
#print axioms GridScale.steps_mono
#print axioms GridScale.translate_steps
#print axioms GridScale.shift_zero
#print axioms GridScale.shift_larger
#print axioms GridScale.translated_test
#print axioms GridScale.sufficient
#print axioms GridScale.exact_refinement
