import MaskLaw

noncomputable section
namespace IntegerMask

def inside (n : ℕ) (q : ℤ → ℝ) := ∀ i : ℤ, (n : ℤ) < |i| → q i = 0

def cut (n : ℕ) (q : ℤ → ℝ) (i : ℤ) := if |i| ≤ (n : ℤ) then q i else 0

def tail (n : ℕ) (q : ℤ → ℝ) (i : ℤ) := if (n : ℤ) < |i| then q i else 0

def lost (n : ℕ) (q : ℤ → ℝ) := ∑' i, tail n q i

variable {q : ℤ → ℝ} {c : ℝ}

theorem cut_bounds (h : Feasible q c) (n : ℕ) (i : ℤ) :
    0 ≤ cut n q i ∧ cut n q i ≤ q i := by
  unfold cut
  split <;> simp [h.pos]

theorem tail_bounds (h : Feasible q c) (n : ℕ) (i : ℤ) :
    0 ≤ tail n q i ∧ tail n q i ≤ q i := by
  unfold tail
  split <;> simp [h.pos]

theorem cut_sum (h : Feasible q c) (n : ℕ) :
    Summable (cut n q) ∧ Summable (charge (cut n q)) ∧
    (∑' i, cut n q i) + lost n q = 1 ∧
    cost (cut n q) + ((n:ℝ)+1)*lost n q ≤ cost q := by
  have s1 := Summable.of_nonneg_of_le (fun i => (cut_bounds h n i).1)
    (fun i => (cut_bounds h n i).2) h.sm
  have s2 := Summable.of_nonneg_of_le (fun i => (tail_bounds h n i).1)
    (fun i => (tail_bounds h n i).2) h.sm
  have sc : Summable (charge (cut n q)) := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) (cut_bounds h n i).1)
    (fun i => mul_le_mul_of_nonneg_left (cut_bounds h n i).2 (abs_nonneg _)) h.finite
  refine ⟨s1,sc,?_,?_⟩
  · rw [lost, ← s1.tsum_add s2, ← h.norm]
    refine tsum_congr fun i => ?_
    by_cases he : |i| ≤ (n : ℤ)
    · simp [cut,tail,he,he.not_gt]
    simp [cut,tail,he,lt_of_not_ge he]
  · refine hasSum_le ?_ (sc.hasSum.add (s2.hasSum.mul_left ((n:ℝ)+1))) h.finite.hasSum
    intro i
    by_cases he : |i| ≤ (n:ℤ)
    · simp [charge,cut,tail,he,he.not_gt]
    have ht : (n:ℝ)+1 ≤ |(i:ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (n:ℤ)+1 ≤ |i| by omega)
    simp only [charge,cut,tail,ite_eq_right he,ite_eq_left (lt_of_not_ge he),mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right ht (h.pos _)

theorem lost_nonneg (h : Feasible q c) (n : ℕ) : 0 ≤ lost n q :=
  tsum_nonneg fun i => (tail_bounds h n i).1

theorem lost_pos (h : Feasible q c) {n : ℕ} (hn : ¬ inside n q) : 0 < lost n q := by
  unfold inside at hn
  push Not at hn
  obtain ⟨i,hi,hn⟩ := hn
  have sm := Summable.of_nonneg_of_le (fun j => (tail_bounds h n j).1)
    (fun j => (tail_bounds h n j).2) h.sm
  exact sm.tsum_pos (fun j => (tail_bounds h n j).1) i
    (by simpa [tail,hi] using lt_of_le_of_ne (h.pos i) (Ne.symm hn))

/-- A lower bound can be certified using only vectors on the indicated
window. The last scalar constraint is the tail bound in cleared form. -/
def lower (P : Prior) (m : ℕ) (B L : ℝ) :=
  ∀ u : ℤ → ℝ, inside m u → (∀ i, 0 ≤ u i) → cost u ≤ B →
    (∑' i, u i) ≤ 1 → ((m:ℝ)+1)*(1 - ∑' i, u i) ≤ B → L ≤ value P u

theorem lower_global {P : Prior} {m : ℕ} {B L : ℝ} (h : Feasible q c)
    (hb : c ≤ B) (hl : lower P m B L) : L ≤ value P q := by
  obtain ⟨sm,_,hm,hc⟩ := cut_sum h m
  have hcost : 0 ≤ cost (cut m q) :=
    tsum_nonneg fun i => mul_nonneg (abs_nonneg _) (cut_bounds h m i).1
  have htail := lost_nonneg h m
  have bound := h.bound
  refine le_trans ?_ (value_mono P (fun i => (cut_bounds h m i).1) sm h.sm
    (fun i => (cut_bounds h m i).2))
  apply hl (cut m q) (fun i hi => ite_eq_right hi.not_ge) (fun i => (cut_bounds h m i).1)
  · have := mul_nonneg (show 0 ≤ (m:ℝ)+1 by positivity) htail
    linarith
  · linarith
  rw [show 1 - (∑' i, cut m q i) = lost m q by linarith]
  linarith

end IntegerMask

#print axioms IntegerMask.inside
#print axioms IntegerMask.cut
#print axioms IntegerMask.tail
#print axioms IntegerMask.lost
#print axioms IntegerMask.cut_bounds
#print axioms IntegerMask.tail_bounds
#print axioms IntegerMask.cut_sum
#print axioms IntegerMask.lost_nonneg
#print axioms IntegerMask.lost_pos
#print axioms IntegerMask.lower
#print axioms IntegerMask.lower_global
