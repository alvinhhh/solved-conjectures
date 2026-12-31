import RecordError
import RecordDiagonal

/-! Explicit lower and upper tests for the sign of a neighboring difference. -/
noncomputable section
namespace ForestPeak

def center (p : ℝ) (k : ℕ) : ℝ :=
  1 - (k : ℝ)^2*p + 2*(k : ℝ)*harm k*p

def loss (p : ℝ) (k : ℕ) : ℝ :=
  (2+3*harm k)*(1+harm k+(k : ℝ)*((k : ℝ)+1)*p)

def slope (p : ℝ) (k : ℕ) : ℝ :=
  (1-(k : ℝ)*p)*normal p (k+1) - normal p k

namespace Kernel

variable {p t : ℝ} {k : ℕ} {g b u : Seq}

theorem first_exact (H : Kernel p t k g b) (hk : 1 ≤ k) (u : Seq) :
    (1-(k : ℝ)*p)*nextVal t k b u - midVal k b =
      (1-(k : ℝ)*((k : ℝ)+1)*p)*accum b k + ((k : ℝ)*b k - conv d b k) +
      (2*(k : ℝ)+1-(k : ℝ)*((k : ℝ)+1)*p)*p*v b k -
      (1-(k : ℝ)*p)*t*(u k-v b k) := by
  have ht : t = 1-((k : ℝ)+1)*p := by linarith only [H.mass]
  unfold nextVal midVal
  rw [ht, acc_prev b k hk, ← v_prev b k hk]
  ring

theorem first_bounds (H : Kernel p t k g b) (hk : 1 ≤ k)
    (hu : ∀ i, u i = v b i + p*conv d u i) :
    (center p k - p*loss p k)*accum b k ≤
      (1-(k : ℝ)*p)*nextVal t k b u - midVal k b ∧
    (1-(k : ℝ)*p)*nextVal t k b u - midVal k b ≤
      (center p k + p*harm k)*accum b k := by
  rw [H.first_exact hk u]
  unfold center loss
  have hp := H.hp
  have hv := (H.v_bound k le_rfl).trans (mul_le_mul_of_nonneg_left
    (H.acc_mono (by omega : k-1 ≤ k) le_rfl) (harm_nonneg k))
  have hn := H.v_nn k le_rfl
  have hq : 0 ≤ (k : ℝ)*((k : ℝ)+1)*p^2 := by positivity
  have hu' := H.transfer_error hu
  have he := H.euler_error hk
  constructor
  · linarith only [hu'.2, he.2, mul_le_mul_of_nonneg_left H.harmonic_error hp,
      mul_nonneg hp hn, mul_le_mul_of_nonneg_left hv hq]
  linarith only [hu'.1, he.1, mul_nonneg hq hn,
    mul_le_mul_of_nonneg_left hv (show 0 ≤ (2*(k : ℝ)+1)*p by positivity)]

end Kernel

theorem slope_bounds {p : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hp : 0 ≤ p) (h : ((k : ℝ)+1)*p ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ (center p k - p*loss p k)*c ≤ slope p k ∧
      slope p k ≤ (center p k + p*harm k)*c := by
  have H := coeff_kernel (k := k) hp (sub_nonneg.mpr h) (by ring)
  let b := coeff p (1-(((k : ℝ)+1)+1)*p)
  have hu : ∀ i, v b i = v (coeff p (1-((k : ℝ)+1)*p)) i + p*conv d (v b) i := by
    intro i
    rw [state_right p k, v_shift]
    exact (sub_add_cancel (v b i) (p * w b i)).symm
  rw [slope, normal_right]
  exact ⟨_, H.acc_pos k le_rfl, H.first_bounds hk hu⟩

end ForestPeak
