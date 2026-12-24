import IrrModel
import DeficitRoot
import DeficitReduce

/-! The least degree sum with the right parity. The ceiling exception for the
list minimum disappears when the total degree is required to be even. -/
namespace Irr
open Deficit

def step (l t D : ℕ) : ℤ := finalSum l t D - base l t

theorem step_spec (l t D : ℕ) :
    ceilRoot t D - 3*t + 2 ≤ step l t D ∧
    step l t D ≤ ceilRoot t D - 3*t + 3 ∧
    (base l t + step l t D) % 2 = 0 := by
  unfold step finalSum
  omega

theorem root_bound {t D : ℕ} (ht : 1 ≤ t) (hd : 2*t < D)
    {q m : ℤ} (hq : 0 ≤ q) (hf : 0 ≤ score t D q m) :
    ceilRoot t D - 3*t + 2 ≤ q := by
  have he := root_lower (t := (t : ℤ)) (D := (D : ℤ)) (by omega) (by omega) hq hf
  unfold qStar corrected at he
  dsimp only at he
  split at he <;> omega

theorem step_lower {l t D : ℕ} (ht : 1 ≤ t) (hd : 2*t < D)
    (u : List ℕ) (hf : 0 ≤ F t D u) (v : ℤ) (hv : 0 ≤ v)
    (hp : (base l t + weight u + v) % 2 = 0) :
    finalSum l t D ≤ base l t + weight u + v := by
  obtain ⟨h1,h2⟩ := compression (t := (t : ℤ)) (by omega) D u
  have := root_bound ht hd h1 (le_trans hf h2)
  unfold finalSum
  omega

theorem root_size {t D : ℕ} (ht : 1 ≤ t) (hd : 2*t < D) :
    4*(t : ℤ) ≤ ceilRoot t D ∧ 4*radicand t D ≤ (ceilRoot t D)^2 := by
  have hl := radicand_large (t := (t : ℤ)) (D := (D : ℤ)) (by omega) (by omega)
  obtain ⟨hp, -, hs⟩ := ceilRoot_spec (lt_of_le_of_lt (sq_nonneg _) hl)
  have hlt : 4*(t : ℤ)-1 < ceilRoot t D :=
    lt_of_pow_lt_pow_left₀ 2 (by omega) (lt_of_lt_of_le hl hs)
  exact ⟨by omega,hs⟩

theorem step_range {l t D : ℕ} (ht : 1 ≤ t) (hd : 2*t < D)
    (hl : l+1 = t+D) :
    (t : ℤ)+2 ≤ step l t D ∧ step l t D ≤ (D : ℤ) := by
  obtain ⟨h1,h2,h3⟩ := step_spec l t D
  have h4 := (root_size ht hd).1
  refine ⟨by omega, ?_⟩
  by_cases he : t = 1
  · subst t
    have h5 := root_bound ht hd (q := (D : ℤ)) (m := 0) (by omega)
      (by unfold score; simp)
    unfold base at h3
    simp only [Nat.cast_one, mul_one] at h3
    omega
  · have h5 : 0 ≤ score t D ((D : ℤ)-1) 0 := by
      unfold score
      nlinarith [mul_nonneg (show (0:ℤ) ≤ (t : ℤ) - 2 by omega)
        (show (0:ℤ) ≤ (D : ℤ) - 2 by omega)]
    have := root_bound ht hd (by omega) h5
    omega

/-- Exact integer inequalities for the three unfinished degree classes. -/
theorem two_class_score {l t D : ℕ} (ht : 1 ≤ t) (hd : 2*t < D)
    (hl : l+1 = t+D) :
    ∃ a b : ℤ, 1 ≤ b ∧ b ≤ a ∧ a + 2*b = step l t D ∧
      0 ≤ score t D (step l t D) b ∧
      (score t D (step l t D) b) % 2 = 0 ∧
      score t D (step l t D) b ≤ 2*b*((l : ℤ)-1-b) := by
  let k := step l t D
  let b := (k - t + 2)/4
  let a := k-2*b
  obtain ⟨hk,hu⟩ := step_range ht hd hl
  obtain ⟨hlo,hhi,hp⟩ := step_spec l t D
  change (t : ℤ)+2 ≤ k at hk
  change k ≤ (D : ℤ) at hu
  change _ ≤ k at hlo
  change k ≤ _ at hhi
  have hb : 1 ≤ b := by unfold b; omega
  have ha : b ≤ a := by unfold a b; omega
  have hak : a + 2*b = k := by unfold a; omega
  have hv : score t D k b % 2 = 0 := by
    have hlt : (l : ℤ) = (t : ℤ) + D - 1 := by omega
    have e : score t D k b + (base l t + k) =
        2 * (((l + 1).choose 3 : ℤ) + (t : ℤ)*k + b*(k-t-2*b) +
          ((t : ℤ)*((t : ℤ)-1))/2) := by
      have hc : (t : ℤ)*((t : ℤ)-1) % 2 = 0 := by
        rw [Int.mul_emod]
        rcases (show (t : ℤ) % 2 = 0 ∨ (t : ℤ) % 2 = 1 by omega) with h | h
        · rw [h]; simp
        · rw [show ((t : ℤ)-1)%2 = 0 by omega]; simp
      have hx : (t : ℤ)*((t : ℤ)-1) = 2 * ((t : ℤ)*((t : ℤ)-1)/2) := by omega
      unfold score base
      rw [hlt]
      linarith
    change (base l t + k) % 2 = 0 at hp
    omega
  have hf : 0 ≤ score t D k b := by
    have hr := root_size ht hd
    have h1 : (ceilRoot t D)^2 ≤ (k+3*t-2)^2 :=
      pow_le_pow_left₀ (by omega) (by omega) 2
    have h2 : (k-t-4*b)^2 ≤ 4 := by
      have h3 : -2 ≤ k-t-4*b ∧ k-t-4*b ≤ 1 := by unfold b; omega
      nlinarith
    have := four_score t D k b
    omega
  refine ⟨a,b,hb,ha,hak,hf,hv,?_⟩
  have hneg : score t D (k-2) b < 0 := by
    by_contra! h0
    have := root_bound ht hd (by omega) h0
    omega
  have hup : score t D k b ≤ 4*((t : ℤ)+b-1) := by
    have eq : score t D k b = score t D (k-2) b + 4*((t : ℤ)+b) - 2 := by
      unfold score
      ring
    omega
  change score t D k b ≤ _
  by_cases h2 : 2 ≤ b
  · have hlb : (t : ℤ)+b ≤ (l : ℤ)-1-b := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ (t : ℤ)+b by omega),
      mul_le_mul_of_nonneg_left hlb (show 0 ≤ b by omega)]
  have hb1 : b = 1 := by omega
  by_cases h3 : 2*(t : ℤ) ≤ (l : ℤ)-2
  · rw [hb1] at hup ⊢
    omega
  have ht1 : t = 1 := by omega
  have hd3 : D = 3 := by omega
  have hl3 : l = 3 := by omega
  have hk3 : k = 3 := by omega
  rw [hk3,hb1,ht1,hd3,hl3]
  norm_num [score]

end Irr

#print axioms Irr.step
#print axioms Irr.step_spec
#print axioms Irr.root_bound
#print axioms Irr.step_lower
#print axioms Irr.root_size
#print axioms Irr.step_range
#print axioms Irr.two_class_score
