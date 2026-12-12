import AEIndividual
import AEGlobal

/-! Majority rounding of a simple game and control of the power on a retained set. -/
namespace AERound
open Finset SSI Inverse

variable {α : Type} [DecidableEq α] [Fintype α]

/-- The full estimate applies even to the two constant games. -/
theorem majority_bound (K : Finset α) (v : Game α) (hm : Monotone v) (hb : Binary v) :
    Monotone (rounded K v) ∧ Binary (rounded K v) ∧
    (∀ S, rounded K v S = rounded K v (S ∩ K)) ∧
    (∀ i ∈ Kᶜ, phi (rounded K v) i = 0) ∧
    (∀ i ∈ K, |phi (rounded K v) i - phi v i| ≤ factor K.card * tail K v) ∧
    (∑ i, |phi (rounded K v) i - phi v i|) ≤ (1 + (K.card:ℝ)*factor K.card) * tail K v := by
  have hi := individual K v hm hb
  obtain ⟨hm', hb', hout, h⟩ := global_bound K v hm hb hi
  exact ⟨hm',hb',by intro S; simp [rounded, inter_assoc],hout,hi,h⟩

private theorem nonnegative {v : Game α} (hv : Simple v) (i : α) : 0 ≤ phi v i := by
  unfold phi
  refine sum_nonneg fun S _ => mul_nonneg ?_ (sub_nonneg.mpr (hv.1 (subset_insert i S)))
  unfold coeff
  positivity

private theorem diameter {v w : Game α} (hv : Simple v) (hw : Simple w) :
    (∑ i, |phi w i - phi v i|) ≤ 2 := by
  calc
    _ ≤ ∑ i, (phi w i + phi v i) := by
      refine sum_le_sum fun i _ => ?_
      simpa only [abs_of_nonneg (nonnegative hw i),abs_of_nonneg (nonnegative hv i)]
        using abs_sub (phi w i) (phi v i)
    _ = 2 := by rw [sum_add_distrib, phi_sum hv, phi_sum hw]; norm_num

/-- For small discarded power the literal majority game is simple. -/
theorem small_tail (K : Finset α) {v : Game α} (hv : Simple v)
    (hs : (1 + (K.card:ℝ)*factor K.card) * tail K v < 1) :
    Simple (rounded K v) ∧
    (∑ i, |shapley (rounded K v) i - shapley v i|) ≤
      (1 + (K.card:ℝ)*factor K.card) * ∑ i ∈ Kᶜ, shapley v i := by
  obtain ⟨hm,hb,_,_,_,he⟩ := majority_bound K v hv.1 hv.2.1
  have hg := simple_of_error K v hv hm hb (he.trans_lt hs)
  rw [shapley_eq hv, shapley_eq hg]
  exact ⟨hg,he⟩

/-- A simple game depending only on the retained voters exists for every tail size. -/
theorem alon_edelman (K : Finset α) (hK : K.Nonempty) {v : Game α} (hv : Simple v) :
    ∃ w : Game α, Simple w ∧ (∀ S, w S = w (S ∩ K)) ∧
      (∑ i, |shapley w i - shapley v i|) ≤
       2 * (1 + (K.card:ℝ)*factor K.card) * ∑ i ∈ Kᶜ, shapley v i := by
  by_cases hs : (1 + (K.card:ℝ)*factor K.card) * tail K v < 1
  · obtain ⟨hg,he⟩ := small_tail K hv hs
    refine ⟨rounded K v,hg,by intro S; simp [rounded,inter_assoc],?_⟩
    rw [mul_assoc]
    have hn := (sum_nonneg fun i (_ : i ∈ univ) =>
      abs_nonneg (shapley (rounded K v) i - shapley v i)).trans he
    exact he.trans (le_mul_of_one_le_left hn (by norm_num))
  obtain ⟨a,ha⟩ := hK
  let w : Game α := fun S => if a ∈ S then 1 else 0
  have hw : Simple w := by
    refine ⟨?_,?_,by simp [w],by simp [w]⟩
    · intro S T h
      by_cases haS : a ∈ S
      · simp [w,haS,h haS]
      · simp [w,haS]; split <;> norm_num
    · intro S
      by_cases h : a ∈ S <;> simp [w,h]
  refine ⟨w,hw,by intro S; simp [w,ha],?_⟩
  rw [shapley_eq hv, shapley_eq hw, mul_assoc]
  exact (diameter hv hw).trans (le_mul_of_one_le_right (by norm_num) (not_lt.mp hs))

end AERound

#print axioms AERound.majority_bound
#print axioms AERound.small_tail
#print axioms AERound.alon_edelman
