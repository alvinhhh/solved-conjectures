import RecordNeighbors
import RecordScalar

/-! Express the exact second difference using the two lower-order
differences of the Euler recurrence and a nonpositive tail term. -/
noncomputable section
namespace ForestPeak
namespace Kernel

variable {p t : ℝ} {k : ℕ} {g b u : Seq}

theorem second_exact (H : Kernel p t k g b) (hk : 2 ≤ k) (u : Seq) :
    nextVal t k b u - 2*midVal k b + prevVal p k b =
      b k + (((k : ℝ)*b k - conv d b k) -
        (((k : ℝ)-1)*b (k-1) - conv d b (k-1))) +
      (p*(((k : ℝ)-1)*(v b k - v b (k-2))+2*v b k+w b (k-2)) -
        t*(u k-v b k)) := by
  have h₁ := acc_prev b (k-1) (by omega)
  have h₂ := v_prev b (k-1) (by omega)
  rw [Nat.sub_sub] at h₁ h₂
  have ht : t = 1-((k : ℝ)+1)*p := by linarith [H.mass]
  unfold nextVal midVal prevVal
  rw [acc_prev b k (by omega), h₁, ← v_prev b k (by omega), ← h₂, ht]
  ring

theorem second_main (H : Kernel p t k g b) (hk : 2 ≤ k) :
    b k + (((k : ℝ)*b k - conv d b k) -
        (((k : ℝ)-1)*b (k-1) - conv d b (k-1))) ≤
      (harm k / (k : ℝ)^2 + p*(2+2/(k : ℝ)))*accum b (k-1) := by
  have h₁ := H.b_upper (by omega)
  have h₂ := H.remainder (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h₂
  have hp : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  have e : (k : ℝ)^2 * ((harm k / (k : ℝ)^2 + p*(2+2/(k : ℝ)))*accum b (k-1)) =
      (harm k + 2*(k : ℝ)*((k : ℝ)+1)*p)*accum b (k-1) := by
    field_simp
  rw [e]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ hp.le]

theorem second_tail (H : Kernel p t k g b) (hk : 2 ≤ k)
    (hu : ∀ i, u i = v b i + p * conv d u i) :
    p*(((k : ℝ)-1)*(v b k - v b (k-2))+2*v b k+w b (k-2)) -
        t*(u k-v b k) ≤
      p*(4*harm k + ((k : ℝ)+1)*p*(harm k)^2)*accum b (k-1) := by
  have h₁ := H.w_step (k-2) (by omega)
  have h₂ := H.w_step (k-1) (by omega)
  rw [show k-2+1 = k-1 by omega] at h₁
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h₂
  have h₃ := H.former_diff hk
  have h₄ := H.v_max k le_rfl
  have h₅ := mul_le_mul_of_nonneg_left (H.next_bound hu) H.ht
  have h₆ := mul_le_mul_of_nonneg_left H.w_top
    (show 0 ≤ ((k : ℝ)+1)*p^2 by positivity)
  have h₇ : (t + ((k : ℝ)+1)*p)*(p*w b k) = p*w b k := by rw [H.mass, one_mul]
  linarith only [h₅, h₆, h₇, mul_le_mul_of_nonneg_left (h₁.trans h₂) H.hp,
    mul_le_mul_of_nonneg_left h₃ H.hp, mul_le_mul_of_nonneg_left h₄ H.hp]

theorem second_upper (H : Kernel p t k g b) (hk : 2 ≤ k)
    (hu : ∀ i, u i = v b i + p * conv d u i) :
    nextVal t k b u - 2*midVal k b + prevVal p k b ≤
      curv k (harm k) p * accum b (k-1) := by
  rw [H.second_exact hk u]
  unfold curv
  linarith only [H.second_main hk, H.second_tail hk hu]

end Kernel
end ForestPeak
