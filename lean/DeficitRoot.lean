import DeficitBase

/-! The corrected square-root ceiling is the exact threshold for a nonnegative score. -/
namespace Deficit

/-- Completing the square in the score. -/
theorem four_score (t D q m : ℤ) :
    4*score t D q m = (q+3*t-2)^2 - 4*radicand t D - (q-t-4*m)^2 := by
  unfold score radicand
  ring

theorem radicand_large {t D : ℤ} (ht : 1 ≤ t) (hd : 2*t < D) :
    (4*t-1)^2 < 4*radicand t D := by
  have h : t*(2*t+1) ≤ t*D := mul_le_mul_of_nonneg_left (by omega) (by omega)
  unfold radicand
  nlinarith

/-- `ceilRoot` is the ceiling of the square root of `4*radicand`. -/
theorem ceilRoot_spec {t D : ℤ} (h : 0 < 4*radicand t D) :
    1 ≤ ceilRoot t D ∧ (ceilRoot t D - 1)^2 < 4*radicand t D ∧
      4*radicand t D ≤ (ceilRoot t D)^2 := by
  have hn : (((4*radicand t D - 1).toNat : ℕ) : ℤ) = 4*radicand t D - 1 :=
    Int.toNat_of_nonneg (by omega)
  have lo : ((Nat.sqrt (4*radicand t D - 1).toNat : ℕ) : ℤ)^2
      ≤ (((4*radicand t D - 1).toNat : ℕ) : ℤ) := by
    exact_mod_cast Nat.sqrt_le' (4*radicand t D - 1).toNat
  have hi : (((4*radicand t D - 1).toNat : ℕ) : ℤ)
      < (((Nat.sqrt (4*radicand t D - 1).toNat : ℕ) : ℤ) + 1)^2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (4*radicand t D - 1).toNat
  rw [hn] at lo hi
  unfold ceilRoot
  refine ⟨by omega, ?_, by omega⟩
  rw [add_sub_cancel_right]
  omega

/-- Any positive integer whose square reaches `4*radicand` is at least `ceilRoot`. -/
private theorem ceilRoot_le {t D z : ℤ} (h : 0 < 4*radicand t D) (hz : 0 ≤ z)
    (hs : 4*radicand t D ≤ z^2) : ceilRoot t D ≤ z := by
  obtain ⟨_, lo, _⟩ := ceilRoot_spec h
  by_contra hc
  have h1 : z ≤ ceilRoot t D - 1 := by omega
  have h2 : z^2 ≤ (ceilRoot t D - 1)^2 := pow_le_pow_left₀ hz h1 2
  omega

private theorem corrected_cases (t D : ℤ) :
    (ceilRoot t D % 4 = 0 ∧ (ceilRoot t D)^2 = 4*radicand t D ∧
        corrected t D = ceilRoot t D + 1) ∨
      (¬(ceilRoot t D % 4 = 0 ∧ (ceilRoot t D)^2 = 4*radicand t D) ∧
        corrected t D = ceilRoot t D) := by
  unfold corrected
  by_cases h : ceilRoot t D % 4 = 0 ∧ (ceilRoot t D)^2 = 4*radicand t D
  · exact Or.inl ⟨h.1, h.2, ite_eq_left h⟩
  · exact Or.inr ⟨h, ite_eq_right h⟩

/-- The corrected root reaches `4*radicand`, and never with equality at a multiple of four. -/
private theorem corrected_spec {t D : ℤ} (h : 0 < 4*radicand t D) :
    4*radicand t D ≤ (corrected t D)^2 ∧
      ¬(corrected t D % 4 = 0 ∧ (corrected t D)^2 = 4*radicand t D) := by
  obtain ⟨pos, _, hi⟩ := ceilRoot_spec h
  rcases corrected_cases t D with ⟨_, eq, hc⟩ | ⟨hn, hc⟩
  · have step : (ceilRoot t D + 1)^2 = (ceilRoot t D)^2 + 2*ceilRoot t D + 1 := by ring
    rw [hc]
    constructor
    · omega
    · rintro ⟨_, h2⟩
      omega
  · rw [hc]
    exact ⟨hi, hn⟩

theorem root_large {t D : ℤ} (ht : 1 ≤ t) (hd : 2*t < D) : t < qStar t D := by
  have big := radicand_large ht hd
  have pos : 0 < 4*radicand t D := lt_of_le_of_lt (sq_nonneg _) big
  obtain ⟨p, _, hi⟩ := ceilRoot_spec pos
  have h : 4*t-1 < ceilRoot t D :=
    lt_of_pow_lt_pow_left₀ 2 (by omega) (lt_of_lt_of_le big hi)
  unfold qStar
  rcases corrected_cases t D with ⟨_, _, hc⟩ | ⟨_, hc⟩ <;> omega

theorem root_lower {t D q m : ℤ} (ht : 1 ≤ t) (hd : 2*t < D) (hq : 0 ≤ q)
    (hf : 0 ≤ score t D q m) : qStar t D ≤ q := by
  have pos : 0 < 4*radicand t D := lt_of_le_of_lt (sq_nonneg _) (radicand_large ht hd)
  have key := four_score t D q m
  have hr : 0 ≤ (q-t-4*m)^2 := sq_nonneg _
  have hz : ceilRoot t D ≤ q+3*t-2 := ceilRoot_le pos (by omega) (by omega)
  unfold qStar
  rcases corrected_cases t D with ⟨h4, eq, hc⟩ | ⟨_, hc⟩
  · have ne : ceilRoot t D ≠ q+3*t-2 := by
      intro e
      rw [e] at eq h4
      have r0 : q-t-4*m = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by omega)
      omega
    omega
  · omega

theorem root_upper {t D : ℤ} (ht : 1 ≤ t) (hd : 2*t < D) :
    ∃ m : ℤ, 0 ≤ m ∧ 2*m ≤ qStar t D ∧ 0 ≤ score t D (qStar t D) m := by
  have pos : 0 < 4*radicand t D := lt_of_le_of_lt (sq_nonneg _) (radicand_large ht hd)
  have large := root_large ht hd
  obtain ⟨hi, hn⟩ := corrected_spec pos
  have hc : qStar t D + 3*t - 2 = corrected t D := by unfold qStar; ring
  refine ⟨(qStar t D - t + 1)/4, by omega, by omega, ?_⟩
  have key := four_score t D (qStar t D) ((qStar t D - t + 1)/4)
  rw [hc] at key
  generalize hm : (qStar t D - t + 1)/4 = m at key ⊢
  by_contra neg
  have cases : qStar t D - t - 4*m = -1 ∨ qStar t D - t - 4*m = 0 ∨
      qStar t D - t - 4*m = 1 ∨ qStar t D - t - 4*m = 2 := by omega
  rcases cases with r | r | r | r <;> rw [r] at key
  · omega
  · omega
  · omega
  · exact hn ⟨by omega, by omega⟩

end Deficit

#print axioms Deficit.four_score
#print axioms Deficit.radicand_large
#print axioms Deficit.ceilRoot_spec
#print axioms Deficit.root_large
#print axioms Deficit.root_lower
#print axioms Deficit.root_upper
