import RegionDefs

namespace SketchRegion
open SketchLimit

variable {k : ℕ} {a b : ℝ}

private theorem gate_odds (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2) :
    0 < odds a ∧ odds a ≤ odds b ∧ odds b < 1 := by
  have ha' : 0 < 1 - a := by linarith
  have hb' : 0 < 1 - b := by linarith
  unfold odds
  refine ⟨div_pos ha ha', (div_le_div_iff₀ ha' hb').2 ?_, (div_lt_iff₀ hb').2 ?_⟩ <;>
    linarith

-- Once the inequality fails, the drop at b dominates the drop at a.
private theorem gate_drop (ha : 0 < a) (hab : a < b) (hb : b < 1 / 2)
    (hf : g k b < g k a) :
    a * odds a ^ k * (1 - odds a) ≤ b * odds b ^ k * (1 - odds b) := by
  obtain ⟨hs, hst, ht⟩ := gate_odds ha hab hb
  induction k with
  | zero => simp [g] at hf
  | succ n ih =>
    have hdrop : a * odds a ^ n * (1 - odds a) ≤ b * odds b ^ n * (1 - odds b) := by
      by_cases h : g n b < g n a
      · exact ih h
      · unfold g at h hf
        rw [pow_succ, pow_succ] at hf
        linarith only [h, hf]
    have hpos : 0 ≤ a * odds a ^ n * (1 - odds a) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (hst.trans ht.le))
    have hh := (mul_le_mul_of_nonneg_left hst hpos).trans
      (mul_le_mul_of_nonneg_right hdrop (hs.le.trans hst))
    rw [pow_succ, pow_succ]
    linarith only [hh]

theorem Gate.mono (hg : Gate k a b) {j : ℕ} (hj : j ≤ k) : Gate j a b := by
  obtain ⟨ha, hab, hb, hc⟩ := hg
  refine ⟨ha, hab, hb, ?_⟩
  by_contra! hf
  apply hc.not_gt
  clear hc
  induction k, hj using Nat.le_induction with
  | base => exact hf
  | succ n _ ih =>
    have hd := gate_drop ha hab hb ih
    unfold g at ih ⊢
    rw [pow_succ, pow_succ]
    linarith only [ih, hd]

theorem Gate.root_bound (hg : Gate k a b) :
    1 ≤ odds b ^ k * (1 + (k : ℝ) * (1 + odds b)) := by
  obtain ⟨ha, hab, hb, hc⟩ := hg
  obtain ⟨hs, hst, _⟩ := gate_odds ha hab hb
  have ht := hs.trans_le hst
  have hd : a * (odds b - odds a) ≤ (b - a) * (1 + odds b) * odds b := by
    calc
      _ = (b - a) * (1 + odds b) * odds a := by
        unfold odds
        have ha' : 0 < 1 - a := by linarith
        have hb' : 0 < 1 - b := by linarith
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hst
        (mul_nonneg (sub_nonneg.mpr hab.le) (by positivity))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  unfold g at hc
  calc
    _ ≤ b * odds b ^ k - a * odds a ^ k := by linarith only [hc]
    _ ≤ _ := by
      clear hc
      induction k with
      | zero => simp
      | succ n ih =>
        calc
          _ = (b * odds b ^ n - a * odds a ^ n) * odds b +
              a * (odds b - odds a) * odds a ^ n := by ring
          _ ≤ ((b - a) * (odds b ^ n * (1 + (n : ℝ) * (1 + odds b)))) * odds b +
              ((b - a) * (1 + odds b) * odds b) * odds b ^ n := by
            exact add_le_add (mul_le_mul_of_nonneg_right ih ht.le)
              (mul_le_mul hd (pow_le_pow_left₀ hs.le hst n) (pow_nonneg hs.le n)
                (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (by positivity)) ht.le))
          _ = _ := by push_cast; ring

theorem Gate.bound (hg : Gate k a b) :
    beta a b ≤ (1 - odds b + 2 * odds b ^ (k + 1)) / (1 + odds b) := by
  obtain ⟨ha, hab, hb, hc⟩ := hg
  obtain ⟨hs, hst, _⟩ := gate_odds ha hab hb
  have ht := hs.trans_le hst
  have hp : 0 < 1 + odds b := by positivity
  have he : (1 + odds b) * b = odds b := by
    unfold odds
    have hb' : 0 < 1 - b := by linarith
    field_simp
    ring
  unfold g at hc
  have hh : 0 ≤ a - b + b * odds b ^ k := by
    linarith only [hc, mul_nonneg ha.le (pow_nonneg hs.le k)]
  unfold beta
  rw [le_div_iff₀ hp, pow_succ]
  have hh' := mul_nonneg hp.le hh
  rw [mul_add, mul_sub, ← mul_assoc, he] at hh'
  linarith only [hh']

theorem Gate.one (hg : Gate 1 a b) : beta a b ≤ odds b := by
  obtain ⟨ha, hab, hb, hc⟩ := hg
  have ha' : 0 < 1 - a := by linarith
  have hb' : 0 < 1 - b := by linarith
  unfold g odds at hc
  rw [pow_one, pow_one] at hc
  field_simp at hc
  unfold beta odds
  rw [le_div_iff₀ hb']
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [hc]

theorem Gate.positive {x y : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y < 1 / 2) (hc : g k x ≤ g k y) : Gate k x y := by
  refine ⟨hx.lt_of_ne ?_, hxy, hy, hc⟩
  rintro rfl
  have ht : odds y < 1 := by
    unfold odds
    rw [div_lt_iff₀ (show 0 < 1 - y by linarith)]
    linarith
  have ht' : 0 ≤ odds y := div_nonneg hxy.le (by linarith)
  have hh := mul_lt_mul_of_pos_left (pow_lt_one₀ ht' ht hk.ne') hxy
  unfold g at hc
  linarith only [hc, hh]

end SketchRegion
