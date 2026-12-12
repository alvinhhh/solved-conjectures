import SSIScore
import SSIDiff

noncomputable section
namespace SSI
open Finset

variable {α : Type} [DecidableEq α] [Fintype α]

private theorem centered_pair (w : α → ℝ) (p : ℝ) (i : α) :
    avg (fun _ => p) (fun S =>
      ((if i ∈ S then w i else 0) - w i * p) * (W w S - p)) =
      p * (1 - p) * (w i)^2 := by
  rw [avg_pair _ _ i]
  calc
    _ = ∑ S ∈ (univ.erase i).powerset, mass (univ.erase i) (fun _ => p) S *
        (p * (1 - p) * (w i)^2) := by
      refine sum_congr rfl fun S hS => ?_
      have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
      rw [ite_eq_right hi, ite_eq_left (mem_insert_self i S), weight_step, erase_eq_of_notMem hi]
      ring
    _ = _ := by rw [← sum_mul, mass_sum, one_mul]

private theorem variance_le (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (p δ : ℝ) (hp : 0 ≤ p) (hδ : ∀ i, w i ≤ δ) :
    avg (fun _ => p) (fun S => (W w S - p)^2) ≤ p * δ := by
  have expand (S : Finset α) :
      (W w S - p)^2 = ∑ i, ((if i ∈ S then w i else 0) - w i * p) * (W w S - p) := by
    have hf : univ.filter (fun i => i ∈ S) = S := by ext i; simp
    rw [← sum_mul, sum_sub_distrib, ← sum_filter, hf, ← sum_mul]
    change (W w S - p)^2 = (W w S - W w univ * p) * (W w S - p)
    rw [h1, one_mul, sq]
  calc
    _ = ∑ i, avg (fun _ => p) (fun S =>
        ((if i ∈ S then w i else 0) - w i * p) * (W w S - p)) := by
      simp only [avg, expand, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ i, p * δ * w i := by
      refine sum_le_sum fun i _ => ?_
      rw [centered_pair, mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp
      calc
        _ ≤ 1 * (w i)^2 := mul_le_mul_of_nonneg_right (sub_le_self _ hp) (sq_nonneg _)
        _ ≤ δ * w i := by
          rw [one_mul, sq]
          exact mul_le_mul_of_nonneg_right (hδ i) (hw i)
    _ = _ := by
      rw [← mul_sum]
      change p * δ * W w univ = p * δ
      rw [h1, mul_one]

private theorem tail_le (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (p δ : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (hδ : ∀ i, w i ≤ δ)
    (c : ℝ) (v : Game α) (h : ∀ S, c * v S ≤ (W w S - p)^2) :
    c * avg (fun _ => p) v ≤ p * δ := by
  refine le_trans ?_ (variance_le w hw h1 p δ hp.1 hδ)
  rw [avg, mul_sum, avg]
  refine sum_le_sum fun S _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h S) (mass_nonneg _ (fun _ => hp) _ _)

theorem omitted (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (s : Bool) (q θ : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2) (hδ : ∀ i, w i ≤ q * θ^2) :
    avg (fun _ => 3*q/4) (V s w q) + (1 - avg (fun _ => 5*q/4) (V s w q)) ≤ 32 * θ^2 := by
  have lo := tail_le w hw h1 (3*q/4) _ (by constructor <;> linarith) hδ
    ((q/4)^2) (V s w q) (by
      intro S
      unfold V
      split
      · rename_i h
        have he : q ≤ W w S := by cases s <;> simp [test] at h <;> linarith
        rw [mul_one]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      · rw [mul_zero]
        exact sq_nonneg _)
  have hi := tail_le w hw h1 (5*q/4) _ (by constructor <;> linarith) hδ
    ((q/4)^2) (fun S => 1 - V s w q S) (by
      intro S
      unfold V
      split
      · rw [sub_self, mul_zero]
        exact sq_nonneg _
      · rename_i h
        have he : W w S ≤ q := by cases s <;> simp [test] at h <;> linarith
        rw [sub_zero, mul_one, ← neg_sq (W w S - 5*q/4)]
        exact pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have comp (x : α → ℝ) :
      avg x (fun S => 1 - V s w q S) = 1 - avg x (V s w q) := by
    simp only [avg, mul_sub, mul_one, sum_sub_distrib, mass_sum]
  rw [comp] at hi
  apply le_of_mul_le_mul_left _ (show 0 < (q/4)^2 from pow_pos (by linarith) 2)
  linarith only [lo, hi]

end SSI

#print axioms SSI.omitted
