import SliceNormalized
import SliceScale

/-!
# Numerical hyperplane step

For normalized inputs use `numerical`. For counts use `induction_nat`.
Its two inputs about the loss are a Fourier lower bound and a conditional
sum of three inductive lower bounds plus the cost of the outside shifts.
-/
namespace TernarySlice

variable {x y z T M p d D L s b t N : ℝ}

/-- The Fourier obstruction guarantees the current or the next lower scale.
The stronger constant 25/28 also holds at the closed Fourier boundary. -/
theorem remaining (hM : 9 ≤ M) (ht : 2 < T) (ht' : 2*T ≤ M)
    (hp : 0 ≤ p) (hd : 0 ≤ d) (hb : K T M*d ≤ E T+p*u T) :
    25/28 ≤ 1+p-d := by
  linarith only [E_le T, mul_le_mul_of_nonneg_right (K_min hM ht ht') hd,
    mul_le_mul_of_nonneg_left (u_le T) hp, hp, hb]

theorem normalized_step (hM : 9 ≤ M) (ht : 2 < T) (ht' : 2*T ≤ M)
    (hs : x+y+z=T) (hp : 0 ≤ p) (hp' : p ≤ 2) (hd : 0 ≤ d)
    (fourier : K T M*d ≤ D)
    (slices : 1/3 < 1+p-d →
      piece (p-d) x + piece (p-d) y + piece (p-d) z + d*spread x y z ≤ D) :
    E T+p*u T ≤ D := by
  rcases le_total (E T+p*u T) D with h | h
  · exact h
  have hb := fourier.trans h
  have h1 := remaining hM ht ht' hp hd hb
  have h2 := slices (by linarith)
  unfold piece at h2
  rw [neg_sub] at h2
  linarith only [h2, numerical hM ht ht' hs hp hp' hd hb]

/-- In count units the projection cost of either orientation is b times the range. -/
theorem pairwise_min (x y z : ℝ) :
    x+y+z-(min x y+min y z+min z x) = spread x y z := by
  unfold spread
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
    rcases le_total y z with h' | h'
    · rw [min_eq_left h', min_eq_right (h.trans h'), max_eq_right h',
        min_eq_left (h.trans h')]; ring
    rw [min_eq_right h', max_eq_left h', min_comm z x]; ring
  · rw [min_eq_right h, max_eq_left h]
    rcases le_total x z with h' | h'
    · rw [min_eq_left (h.trans h'), min_eq_right h', max_eq_right h']; ring
    rw [min_eq_left h', max_eq_left h']; ring

/-- Unnormalized real-valued version with no threshold assumption on b. -/
theorem induction_real (hL : 0 < L) (hN : 9*L ≤ N) (ht : 2*L < t) (ht' : 2*t ≤ N)
    (hs : L ≤ s) (hs' : s ≤ 3*L) (hb : 0 ≤ b) (hsum : x+y+z=t)
    (fourier : 3/2*b*t*(1-t/N) ≤ D)
    (slices : L < 3*(s-b) →
      inner L (s-b) x + inner L (s-b) y + inner L (s-b) z + b*spread x y z ≤ D) :
    target L s t ≤ D := by
  have hL2 := pow_pos hL 2
  rw [target_scale hL]
  apply (le_div_iff₀' hL2).mp
  have hM : 9 ≤ N/L := (le_div_iff₀ hL).mpr hN
  have hT : 2 < t/L := (lt_div_iff₀ hL).mpr ht
  have hT' : 2*(t/L) ≤ N/L := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right ht' hL.le
  have hS : x/L+y/L+z/L=t/L := by rw [← add_div, ← add_div, hsum]
  have hp : 0 ≤ s/L-1 := sub_nonneg.mpr ((le_div_iff₀ hL).mpr (by linarith))
  have hp' : s/L-1 ≤ 2 := by linarith [(div_le_iff₀ hL).mpr hs']
  rw [fourier_scale hL] at fourier
  apply normalized_step hM hT hT' hS hp hp' (div_nonneg hb hL.le)
    ((le_div_iff₀' hL2).mpr fourier)
  intro h
  have hh : 1/3 < (s-b)/L := by rw [sub_div]; linarith
  have hv := slices (by linarith [(lt_div_iff₀ hL).mp hh])
  rw [inner_scale hL, inner_scale hL, inner_scale hL, outside_scale hL,
    show (s-b)/L-1 = s/L-1-b/L by rw [sub_div]; ring] at hv
  apply (le_div_iff₀' hL2).mpr
  linarith only [hv]

/-- Count interface. The loss, three slice sizes and shift counts are naturals.
Real coercions occur before division and subtraction in the Fourier estimate. -/
theorem induction_nat {L N t s b x y z D : ℕ} (hL : 0 < L) (hN : 9*L ≤ N)
    (ht : 2*L < t) (ht' : 2*t ≤ N) (hs : L ≤ s) (hs' : s ≤ 3*L) (hsum : x+y+z=t)
    (fourier : (3:ℝ)/2*b*t*(1-(t:ℝ)/N) ≤ D)
    (slices : L < 3*(s-b) →
      inner L ↑(s-b) x + inner L ↑(s-b) y + inner L ↑(s-b) z +
        (b:ℝ)*spread x y z ≤ D) :
    target L s t ≤ D := by
  apply induction_real (x:=(x:ℝ)) (y:=(y:ℝ)) (z:=(z:ℝ)) (b:=(b:ℝ))
    (by exact_mod_cast hL) (by exact_mod_cast hN) (by exact_mod_cast ht)
    (by exact_mod_cast ht') (by exact_mod_cast hs) (by exact_mod_cast hs')
    (Nat.cast_nonneg _) (by exact_mod_cast hsum) fourier
  intro h
  have h1 : (b:ℝ) ≤ s := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have h2 : b ≤ s := by exact_mod_cast h1
  rw [← Nat.cast_sub h2] at h ⊢
  exact slices (by exact_mod_cast h)

end TernarySlice

#print axioms TernarySlice.boundary
#print axioms TernarySlice.pairwise_min
#print axioms TernarySlice.numerical_vertices
#print axioms TernarySlice.numerical
#print axioms TernarySlice.remaining
#print axioms TernarySlice.normalized_step
#print axioms TernarySlice.induction_real
#print axioms TernarySlice.induction_nat
