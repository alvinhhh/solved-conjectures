import RecordWindow

/-! The neighboring scaled counts obtained after coefficient extraction.
The power (1-pD) of the left term is one above the central power,
and the right one is one below. -/
noncomputable section
namespace ForestPeak

def prevVal (p : ℝ) (k : ℕ) (b : Seq) : ℝ :=
  ((k : ℝ)-1)*accum b (k-2) - v b (k-2) -
    p*(((k : ℝ)-1)*v b (k-2) - w b (k-2))

def midVal (k : ℕ) (b : Seq) : ℝ := (k : ℝ)*accum b (k-1) - v b (k-1)

def nextVal (t : ℝ) (k : ℕ) (b u : Seq) : ℝ :=
  ((k : ℝ)+1)*accum b k - t*u k

theorem acc_prev (b : Seq) (k : ℕ) (hk : 1 ≤ k) :
    accum b k = accum b (k-1) + b k := by
  simpa only [Nat.sub_add_cancel hk] using accum_step b (k-1)

theorem v_prev (b : Seq) (k : ℕ) (hk : 1 ≤ k) :
    v b k - v b (k-1) = conv d b k := by
  simpa only [Nat.sub_add_cancel hk] using v_step b (k-1)

namespace Kernel

variable {p t : ℝ} {k : ℕ} {g b : Seq}

theorem value_range (H : Kernel p t k g b) :
    ((k : ℝ)-harm k)*accum b (k-1) ≤ midVal k b ∧
     midVal k b ≤ (k : ℝ)*accum b (k-1) := by
  unfold midVal
  constructor
  · linarith [H.v_max (k-1) (by omega)]
  exact sub_le_self _ (H.v_nn _ (by omega))

theorem prev_nn (H : Kernel p t k g b) (hk : 2 ≤ k) : 0 ≤ prevVal p k b := by
  have h₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : ((k : ℝ)-1)*p ≤ 1 := by linarith [H.hp, H.mass, H.ht]
  have hh : harm (k-2) ≤ ((k : ℝ)-2)/2 := by
    have := harm_half (k-2)
    rwa [Nat.cast_sub hk, Nat.cast_ofNat] at this
  have h₁ := (H.v_bound (k-2) (by omega)).trans
    (mul_le_mul hh (H.acc_mono (show k-2-1 ≤ k-2 by omega) (by omega))
      (H.acc_pos _ (by omega)).le (by linarith))
  have h₃ := mul_le_mul_of_nonneg_right hm (H.v_nn (k-2) (by omega))
  unfold prevVal
  linarith [H.acc_pos (k-2) (by omega), mul_nonneg H.hp (H.w_nn (k-2) (by omega))]

theorem gain (H : Kernel p t k g b) (hk : 2 ≤ k) :
    accum b (k-1) ≤ midVal k b - prevVal p k b := by
  have h₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : w b (k-2) ≤ ((k : ℝ)-1)*v b (k-2) := by
    refine (H.w_bound (k-2) (by omega)).trans ?_
    have hh := (harm_mono (show k-2 ≤ k by omega)).trans (harm_half k)
    exact mul_le_mul_of_nonneg_right (by linarith) (H.v_nn _ (by omega))
  have hs := H.db_lower (k-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hs
  have ha := acc_prev b (k-1) (by omega)
  have hv := v_prev b (k-1) (by omega)
  rw [Nat.sub_sub] at ha hv
  unfold midVal prevVal
  linarith [mul_nonneg H.hp (sub_nonneg.mpr hw),
    congrArg (fun r : ℝ => (k : ℝ)*r) ha]

theorem gain_top (H : Kernel p t k g b) (hk : 2 ≤ k) :
    prevVal p k b ≤ ((k : ℝ)-1)*accum b (k-1) := by
  linarith [H.gain hk, H.value_range.2]

theorem former_diff (H : Kernel p t k g b) (hk : 2 ≤ k) :
    (k : ℝ) * (v b k - v b (k-2)) - (v b k - v b (k-2))
      ≤ 2*harm k * accum b (k-1) := by
  have u := H.db k (by omega) le_rfl
  have l := H.db (k-1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at l
  have e := v_prev b k (by omega)
  have r := v_prev b (k-1) (by omega)
  rw [Nat.sub_sub] at r
  rw [← e] at u
  rw [← r] at l
  linarith [H.v_mono (show k-1 ≤ k by omega) le_rfl]

end Kernel
end ForestPeak
