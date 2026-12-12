import PowerMid

namespace RationalPower.Balance

/-- Retained-charge alternatives at one midpoint. The second group of bounds
uses the distinguished class when its period is at most two fifths of the midpoint. -/
def SlackData (φ : ℝ) (s Y j : ℕ) (δ : ℝ) : Prop :=
  ((2 * c φ - 1 / 2) * mid j ≤ δ ∨
    4 * c φ * mid j - (mid j + (1 - 33 / 40) * (s : ℝ)) ≤ δ ∨
    4 * c φ * mid j - (mid j / 2 +
      2 * min (397 / 1000 * mid j) (mid j - 33 / 40 * (s : ℝ))) ≤ δ) ∧
  (5 * (Y : ℝ) ≤ 2 * mid j →
    (4 * c φ - 4 / 5) * mid j - Y ≤ δ ∨
    (4 * c φ - 87 / 80) * mid j - 7 / 40 * Y ≤ δ)

private theorem slack_rates {φ : ℝ} {s Y j : ℕ} {δ : ℝ}
    (hz : 0 ≤ mid j) (hc : 421 / 1250 * mid j ≤ c φ * mid j)
    (hs : s ≤ j) (h : SlackData φ s Y j δ) :
    13 / 250 * mid j ≤ δ ∧
    (5 * mid j ≤ 6 * (s : ℝ) → 43 / 250 * mid j ≤ δ) ∧
    (10 * mid j ≤ 13 * (s : ℝ) → 14 / 125 * mid j ≤ δ) := by
  rcases h.1 with ha | hb | hr
  · refine ⟨?_, fun _ => ?_, fun _ => ?_⟩ <;> linarith only [hz, hc, ha]
  · have hsz : (s : ℝ) ≤ mid j := by
      unfold mid
      linarith only [show (s : ℝ) ≤ (j : ℝ) from Nat.cast_le.mpr hs]
    refine ⟨?_, fun _ => ?_, fun _ => ?_⟩ <;> linarith only [hz, hc, hb, hsz]
  · have hleft := min_le_left (397 / 1000 * mid j) (mid j - 33 / 40 * (s : ℝ))
    have hright := min_le_right (397 / 1000 * mid j) (mid j - 33 / 40 * (s : ℝ))
    refine ⟨?_, fun h₅ => ?_, fun h₁₀ => ?_⟩
    · linarith only [hz, hc, hr, hleft]
    · linarith only [hz, hc, hr, hright, h₅]
    · linarith only [hz, hc, hr, hright, h₁₀]

private theorem reserve_increment {φ : ℝ} {s Y j : ℕ} {δ : ℝ}
    (hz : 0 ≤ mid j) (hc : 421 / 1250 * mid j ≤ c φ * mid j)
    (hd : 111 / 1000 ≤ d φ) (hu : 2 * d φ ≤ 28 / 125)
    (hk : 1309 / 500 ≤ kappa φ) (h : SlackData φ s Y j δ)
    (hy : 5 * (Y : ℝ) ≤ 2 * mid j) :
    L φ (j + 1 : ℕ) Y - L φ j Y ≤ δ := by
  have hy0 : 0 ≤ (Y : ℝ) := Nat.cast_nonneg Y
  have hdk : 29 / 100 ≤ d φ * kappa φ := by
    calc
      _ ≤ 111 / 1000 * (1309 / 500 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul hd hk (by norm_num) (by linarith only [hd])
  calc
    _ = 2 * d φ * mid j - d φ * kappa φ * (Y : ℝ) := by
      simp only [L, mid, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ 28 / 125 * mid j - 29 / 100 * (Y : ℝ) :=
      sub_le_sub (mul_le_mul_of_nonneg_right hu hz) (mul_le_mul_of_nonneg_right hdk hy0)
    _ ≤ δ := by
      rcases h.2 hy with ha | hb
      · linarith only [ha, hc, hz, hy]
      · linarith only [hb, hc, hz, hy0]

/-- If the distinguished period is too large, integrality puts the next
endpoint below the threshold where the reserve becomes positive. -/
private theorem reserve_inactive {φ : ℝ} {Y j : ℕ}
    (hd : 0 ≤ d φ) (hk : 1309 / 500 ≤ kappa φ)
    (hy : ¬ 5 * (Y : ℝ) ≤ 2 * mid j) : L φ (j + 1 : ℕ) Y ≤ 0 := by
  have hlt : 2 * j + 1 < 5 * Y := by
    have hr : 2 * (j : ℝ) + 1 < 5 * (Y : ℝ) := by
      unfold mid at hy
      linarith only [hy]
    exact_mod_cast hr
  have hle : 2 * (j : ℝ) + 1 + 1 ≤ 5 * (Y : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hY := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)
  unfold L
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd (Nat.cast_nonneg _))
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hle, hY, Nat.cast_nonneg (α := ℝ) Y]

/-- Discrete slack bounds and the one-step increase of the low reserve. -/
theorem slack {φ : ℝ} (hp : 1 < φ) (he : φ ^ 2 = φ + 1) {s Y j : ℕ} {δ : ℝ}
    (hs : s ≤ j) (h : SlackData φ s Y j δ) :
    13 / 250 * mid j ≤ δ ∧
    (5 * mid j ≤ 6 * (s : ℝ) → 43 / 250 * mid j ≤ δ) ∧
    (10 * mid j ≤ 13 * (s : ℝ) → 14 / 125 * mid j ≤ δ) ∧
    R φ (j + 1 : ℕ) Y ≤ R φ j Y + δ := by
  obtain ⟨hl, hu⟩ := golden_bounds hp he
  have hz : 0 ≤ mid j := by unfold mid; positivity
  have hc := mul_le_mul_of_nonneg_right
    (show 421 / 1250 ≤ c φ by unfold c; linarith only [hu]) hz
  have hd : 111 / 1000 ≤ d φ := by unfold d; linarith only [hu]
  have hk : 1309 / 500 ≤ kappa φ := by unfold kappa; linarith only [hl]
  obtain ⟨h₁, h₂, h₃⟩ := slack_rates hz hc hs h
  refine ⟨h₁, h₂, h₃, ?_⟩
  have hδ : 0 ≤ δ := by linarith only [hz, h₁]
  have h0 : 0 ≤ R φ j Y + δ := add_nonneg (le_max_left _ _) hδ
  refine max_le h0 ?_
  by_cases hy : 5 * (Y : ℝ) ≤ 2 * mid j
  · have hd' : 2 * d φ ≤ 28 / 125 := by unfold d; linarith only [hl]
    have hR : L φ j Y ≤ R φ j Y := le_max_right _ _
    linarith only [hR, reserve_increment hz hc hd hd' hk h hy]
  · exact (reserve_inactive (by linarith only [hd]) hk hy).trans h0

end RationalPower.Balance
