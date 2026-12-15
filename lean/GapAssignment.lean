import GapModel

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IntervalGap
open Set intervalIntegral

/-- Assign the first s and t units of the inward-facing ends to z. -/
def charge (L R b c α β s t z u v : ℝ) :=
  α * (block 0 s (b-z) + block s L (b-u)) +
  β * (block 0 t (z-c) + block t R (v-c))

def Least (L R b c α β s t z u v : ℝ) : Prop :=
  ∀ z' u' v', charge L R b c α β s t z u v ≤ charge L R b c α β s t z' u' v'

variable {L R b c α β s t z u v : ℝ}

theorem charge_nonneg_left (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 R)
    (ha : 0 < α) (hb : 0 < β) (b c z u v : ℝ) :
    β * ((R-t)^3/12) ≤ charge L R b c α β s t z u v := by
  unfold charge
  exact le_add_of_nonneg_of_le (mul_nonneg ha.le
    (add_nonneg (block_pos hs.1 _) (block_pos hs.2 _))) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_of_le (block_pos ht.1 _) (block_min ht.2 _)) hb.le)

theorem outer_left (ho : Least L R b c α β s t z u v)
    (ha : 0 < α) (hs : s < L) : b-u = (s+L)/2 := by
  have h := ho z (b-(s+L)/2) v
  unfold charge at h
  rw [sub_sub_cancel] at h
  exact block_unique hs (le_of_add_le_add_left ((mul_le_mul_iff_right₀ ha).mp
    (le_of_add_le_add_right h)))

theorem outer_right (ho : Least L R b c α β s t z u v)
    (hb : 0 < β) (ht : t < R) : v-c = (t+R)/2 := by
  have h := ho z u ((t+R)/2+c)
  unfold charge at h
  rw [add_sub_cancel_right] at h
  exact block_unique ht (le_of_add_le_add_left ((mul_le_mul_iff_right₀ hb).mp
    (le_of_add_le_add_left h)))

theorem pair_charge_le (hl : 0 < L) (ht : t ∈ Icc 0 R)
    (ha : 0 < α) (hb : 0 < β) (b c z u v : ℝ) :
    lossTwo L R b c α β z v ≤ charge L R b c α β L t z u v := by
  have h₁ := pair_le hl.le (le_refl L) (b-z) (b-v)
  have h₂ := pair_le ht.1 ht.2 (z-c) (v-c)
  unfold lossTwo charge
  have hz (a z' : ℝ) : block a a z' = 0 := by simp [block]
  rw [hz] at h₁ ⊢
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ ha.le) (mul_le_mul_of_nonneg_left h₂ hb.le)

theorem triple_charge_le (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 R)
    (ha : 0 < α) (hb : 0 < β) (b c z u v : ℝ) :
    lossThree L R b c α β z u v ≤ charge L R b c α β s t z u v := by
  unfold lossThree charge
  rw [triple_swap R]
  exact add_le_add (mul_le_mul_of_nonneg_left (triple_le hs.1 hs.2 _ _ _) ha.le)
    (mul_le_mul_of_nonneg_left (triple_le ht.1 ht.2 _ _ _) hb.le)

theorem separated (hl : 0 < L) (hr : 0 < R)
    (ha : 0 < α) (hb : 0 < β) (b c : ℝ) :
    lossTwo L R b c α β (b-L/2) (c+R/2) ≤ α*(L^3/12) + β*(R^3/12) := by
  refine (pair_charge_le hl (show (0:ℝ) ∈ Icc 0 R from ⟨le_rfl, hr.le⟩)
    ha hb b c (b-L/2) 0 (c+R/2)).trans ?_
  unfold charge block
  apply le_of_eq
  ring

theorem divided (hl : 0 < L) (hr : 0 < R)
    (ha : 0 < α) (hb : 0 < β) (b c : ℝ) :
    lossThree L R b c α β (c+R/4) (b-L/2) (c+3*R/4) ≤ α*(L^3/12) + β*(R^3/48) := by
  refine (triple_charge_le (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl, hl.le⟩)
    (show R/2 ∈ Icc 0 R from ⟨by linarith, by linarith⟩)
    ha hb b c (c+R/4) (b-L/2) (c+3*R/4)).trans ?_
  unfold charge block
  apply le_of_eq
  ring

#print axioms charge
#print axioms Least
#print axioms charge_nonneg_left
#print axioms outer_left
#print axioms outer_right
#print axioms pair_charge_le
#print axioms triple_charge_le
#print axioms separated
#print axioms divided
end IntervalGap
