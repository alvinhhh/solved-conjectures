import ElephantInterpolationDefs

open MeasureTheory Real Set Elephant.Inversion Finset
noncomputable section
namespace Elephant.Interpolation

theorem mix_comm (F G : SeqR) : mix F G = mix G F := by
  funext n
  unfold mix
  congr 1
  rw [← Finset.sum_range_reflect (fun i => F i * G (n-i)) (n+1)]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [show n+1-1-i = n-i by omega, Nat.sub_sub_self (by omega : i ≤ n), mul_comm]

theorem mix_add_left (F G H : SeqR) : mix (F+G) H = mix F H + mix G H := by
  funext n
  simp only [mix, Pi.add_apply, add_mul, sum_add_distrib, add_div]

theorem mix_add_right (F G H : SeqR) : mix F (G+H) = mix F G + mix F H := by
  rw [mix_comm, mix_add_left, mix_comm G, mix_comm H]

theorem mix_scale_left (u : ℝ) (F G : SeqR) : mix (u • F) G = u • mix F G := by
  funext n
  simp only [mix, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem mix_scale_right (u : ℝ) (F G : SeqR) : mix F (u • G) = u • mix F G := by
  rw [mix_comm, mix_scale_left, mix_comm G]

theorem mix_zero_atom (F : SeqR) (n : ℕ) :
    mix (atom 0) F n = F n / (n+1 : ℝ) := by
  unfold mix atom
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos n))]
  · simp
  · intro i _ hi
    simp [zero_pow hi]

theorem mix_one_atom : mix (atom 1) (atom 1) = atom 1 := by
  funext n
  simp [mix, atom, div_self, show (n:ℝ)+1 ≠ 0 by positivity]

theorem total_decomp (b : ℝ) (F : SeqR) : total b F = base b • atom 1 + F := by
  ext n
  simp [total, atom]

theorem flip_total (b : ℝ) (F : SeqR) :
    flipSeq (total b F) = base b • atom (-1) + flipSeq F := by
  ext n
  simp [flipSeq, atom, total, mul_add, mul_comm]

def nonlinear (b : ℝ) (M : SeqR) :=
  (1+b) • mix M M + b • mix (flipSeq M) M

theorem base_mul {b : ℝ} (hb : 0 ≤ b) : (1+b)*base b = 1 := by
  rw [base, mul_one_div, div_self (by positivity)]

theorem expansion {b : ℝ} (hb : 0 ≤ b) (F : SeqR) (n : ℕ) :
    nonlinear b (total b F) n = base b + 2 * mix (atom 1) F n +
      rhs b F n + 2*b * mix (atom 0) (total b F) n := by
  unfold nonlinear
  rw [flip_total, total_decomp]
  simp only [mix_add_left, mix_add_right, mix_scale_left, mix_scale_right, mix_one_atom,
    mix_comm F (atom 1), mix_comm (flipSeq F) (atom 1)]
  unfold rhs
  rw [total_decomp]
  simp only [mix_add_right, mix_scale_right, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [show atom 1 n = 1 by simp [atom]]
  have hc := base_mul hb
  linear_combination (base b + 2 * mix (atom 1) F n) * hc

theorem Solves.equation {b : ℝ} {F : SeqR} (hs : Solves (rhs b F) F) (hb : 0 ≤ b) :
    ∃ k : ℝ, ∀ n, total b F n + 2*b * mix (atom 0) (total b F) n =
      nonlinear b (total b F) n + k * mix (atom (-1)) (atom 1) n := by
  obtain ⟨k,hk⟩ := hs
  refine ⟨k, fun n => ?_⟩
  rw [expansion hb]
  change base b + F n + _ = _
  linarith only [hk n]

def Balanced (b : ℝ) (M : SeqR) : Prop :=
  ∀ n : ℕ, M n + 2*b * (M n / (n+1 : ℝ)) = nonlinear b M n

theorem normalize {b k : ℝ} {M : SeqR} (hb : 0 ≤ b) (hpos : 0 < M 1)
    (h : ∀ n, M n + 2*b * mix (atom 0) M n =
      nonlinear b M n + k * mix (atom (-1)) (atom 1) n) :
    M 0 = 1 ∧ Balanced b M := by
  have h1 := h 1
  norm_num [nonlinear, mix, atom, flipSeq, Finset.sum_range_succ] at h1
  have hm : M 0 = 1 := by
    apply mul_left_cancel₀ (show (1+b)*M 1 ≠ 0 by positivity)
    linarith only [h1]
  have h0 := h 0
  norm_num [nonlinear, mix, atom, flipSeq, hm] at h0
  have hk : k = 0 := by linarith
  refine ⟨hm, fun n => ?_⟩
  simpa only [mix_zero_atom, hk, zero_mul, add_zero] using h n

theorem Solves.normalize {b : ℝ} {F : SeqR} (hs : Solves (rhs b F) F)
    (hb : 0 ≤ b) (hp : 0 < total b F 1) :
    total b F 0 = 1 ∧ Balanced b (total b F) := by
  obtain ⟨k,hk⟩ := hs.equation hb
  exact Elephant.Interpolation.normalize hb hp hk

end Elephant.Interpolation
