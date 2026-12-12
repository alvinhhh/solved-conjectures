import TernarySlice
import SliceBounds

namespace TernarySlice

/-- The scale and three-slice inequalities follow together, even at equality
in the Fourier obstruction. No bound on b from above is needed. -/
theorem obstruction_real {L N t s b x y z : ℝ}
    (hL : 0 < L) (hN : 9*L ≤ N) (ht : 2*L < t) (ht' : 2*t ≤ N)
    (hs : L ≤ s) (hs' : s ≤ 3*L) (hb : 0 ≤ b) (hsum : x+y+z=t)
    (hf : 3/2*b*t*(1-t/N) ≤ target L s t) :
    25*L ≤ 28*(s-b) ∧
    target L s t ≤ inner L (s-b) x + inner L (s-b) y + inner L (s-b) z +
      b*spread x y z := by
  have hM : 9 ≤ N/L := (le_div_iff₀ hL).mpr hN
  have hT : 2 < t/L := (lt_div_iff₀ hL).mpr ht
  have hT' : 2*(t/L) ≤ N/L := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ht' hL.le
  have hS : x/L+y/L+z/L=t/L := by rw [← add_div, ← add_div, hsum]
  have hp : 0 ≤ s/L-1 := sub_nonneg.mpr ((le_div_iff₀ hL).mpr (by linarith))
  have hp' : s/L-1 ≤ 2 := by linarith [(div_le_iff₀ hL).mpr hs']
  have hd := div_nonneg hb hL.le
  rw [fourier_scale hL, target_scale hL] at hf
  have hk := le_of_mul_le_mul_left hf (pow_pos hL 2)
  constructor
  · have h : 25/28 ≤ (s-b)/L := by
      rw [sub_div]
      linarith only [remaining hM hT hT' hp hd hk]
    linarith only [(le_div_iff₀ hL).mp h]
  · have hn := numerical hM hT hT' hS hp hp' hd hk
    rw [target_scale hL, inner_scale hL, inner_scale hL, inner_scale hL, outside_scale hL,
      show (s-b)/L-1 = s/L-1-b/L by rw [sub_div]; ring]
    unfold piece
    rw [neg_sub]
    linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg L)]

variable {L q N t s b x y z D : ℕ}

/-- Choose the canonical scale, including a = L on the lower scale. -/
def sliceTarget (L q a v : ℕ) :=
  if L < a then countTarget L a v else countTarget q a v

theorem numerical_counts (hq : 0 < q) (he : L = 3*q)
    (hN : 9*L ≤ N) (ht : 2*L < t) (ht' : 2*t ≤ N)
    (hs : L ≤ s) (hs' : s ≤ 3*L) (hsum : x+y+z=t)
    (hf : 3*b*t*(N-t) ≤ 2*N*countTarget L s t) :
    b ≤ s ∧ 25*L ≤ 28*(s-b) ∧ q < s-b ∧
    countTarget L s t ≤ sliceTarget L q (s-b) x + sliceTarget L q (s-b) y +
      sliceTarget L q (s-b) z + b*countSpread x y z := by
  have hL : 0 < L := by omega
  have hf' := fourier_count (by omega) (by omega) hf
  rw [← target_count hL hs] at hf'
  obtain ⟨h, hc⟩ := obstruction_real (x:=(x:ℝ)) (y:=(y:ℝ)) (z:=(z:ℝ))
    (by exact_mod_cast hL) (by exact_mod_cast hN) (by exact_mod_cast ht)
    (by exact_mod_cast ht') (by exact_mod_cast hs) (by exact_mod_cast hs')
    (Nat.cast_nonneg _) (by exact_mod_cast hsum) hf'
  have hb : b ≤ s := by
    have : (b:ℝ) ≤ s := by linarith [Nat.cast_nonneg (α:=ℝ) L]
    exact_mod_cast this
  rw [← Nat.cast_sub hb] at h hc
  have ha : 25*L ≤ 28*(s-b) := by exact_mod_cast h
  have ha' : q < s-b := by omega
  refine ⟨hb, ha, ha', ?_⟩
  rw [target_count hL hs, inner_strict hq he ha', inner_strict hq he ha',
    inner_strict hq he ha', spread_count] at hc
  unfold sliceTarget
  exact_mod_cast hc

/-- A recursive bound at the unique scale with strict lower endpoint. -/
theorem slice_of_induction {a v loss : ℕ} (he : L = 3*q) (ha : q < a) (ha' : a ≤ 3*L)
    (ih : ∀ k : ℕ, (k = q ∨ k = L) → k < a → a ≤ 3*k → countTarget k a v ≤ loss) :
    sliceTarget L q a v ≤ loss := by
  unfold sliceTarget
  split
  next h => exact ih L (Or.inr rfl) h ha'
  next h => exact ih q (Or.inl rfl) ha (by omega)

/-- Count-only hyperplane step. Supply the three recursive estimates at a
common valid scale and the contribution of shifts outside the hyperplane. -/
theorem three_slices {a dx dy dz dout : ℕ}
    (hq : 0 < q) (he : L = 3*q)
    (hN : 9*L ≤ N) (ht : 2*L < t) (ht' : 2*t ≤ N)
    (hs : L ≤ s) (hs' : s ≤ 3*L) (hab : a+b=s) (hsum : x+y+z=t)
    (fourier : 3*b*t*(N-t) ≤ 2*N*D)
    (inside : ∀ k : ℕ, (k = q ∨ k = L) → k < a → a ≤ 3*k →
      countTarget k a x ≤ dx ∧ countTarget k a y ≤ dy ∧ countTarget k a z ≤ dz)
    (outside : b*countSpread x y z ≤ dout)
    (total : dx+dy+dz+dout ≤ D) :
    countTarget L s t ≤ D := by
  rcases le_total (countTarget L s t) D with h | h
  · exact h
  have hf := fourier.trans (Nat.mul_le_mul_left (2*N) h)
  obtain ⟨_, _, ha, hc⟩ := numerical_counts hq he hN ht ht' hs hs' hsum hf
  rw [show s-b = a by omega] at ha hc
  have ha' : a ≤ 3*L := by omega
  have hx := slice_of_induction he ha ha' (v:=x) (loss:=dx)
    (fun k hk h₁ h₂ => (inside k hk h₁ h₂).1)
  have hy := slice_of_induction he ha ha' (v:=y) (loss:=dy)
    (fun k hk h₁ h₂ => (inside k hk h₁ h₂).2.1)
  have hz := slice_of_induction he ha ha' (v:=z) (loss:=dz)
    (fun k hk h₁ h₂ => (inside k hk h₁ h₂).2.2)
  exact hc.trans ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx hy) hz) outside).trans total)

end TernarySlice
