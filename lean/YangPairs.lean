import YangChord

open Set
noncomputable section
namespace YangSharp

/-- Neuman–Sándor mean for distinct positive arguments. -/
def mean (a b : ℝ) : ℝ := (a - b) / (2 * Real.arsinh ((a - b) / (a + b)))

/-- Power mean of order p for p > 0. -/
def pm (p a b : ℝ) : ℝ := ((a ^ p + b ^ p) / 2) ^ (1 / p)

/-- Sharp multiplier over all ordered pairs of distinct positive arguments. -/
def sharp (p : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ mean a b / pm p a b = r}

theorem mean_unit (x : ℝ) : mean 1 x = ns x := rfl

theorem pm_unit (p x : ℝ) : pm p 1 x = power p x := by
  rw [pm, Real.one_rpow, power]

theorem mean_symm (a b : ℝ) : mean a b = mean b a := by
  unfold mean
  rw [← neg_sub b a, add_comm a b, neg_div (b + a) (b - a), Real.arsinh_neg,
    mul_neg, neg_div, div_neg, neg_neg]

theorem pm_symm (p a b : ℝ) : pm p a b = pm p b a := by
  unfold pm
  rw [add_comm (a ^ p)]

theorem mean_homogeneous {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    mean (t * a) (t * b) = t * mean a b := by
  unfold mean
  rw [← mul_sub, ← mul_add, mul_div_mul_left _ _ ht.ne', mul_div_assoc]

theorem pm_homogeneous {p t a b : ℝ} (hp : 0 < p) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) : pm p (t * a) (t * b) = t * pm p a b := by
  unfold pm
  rw [Real.mul_rpow ht.le ha.le, Real.mul_rpow ht.le hb.le, ← mul_add,
    mul_div_assoc, Real.mul_rpow (by positivity) (by positivity), one_div,
    Real.rpow_rpow_inv ht.le hp.ne']

theorem pm_pos {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < pm p a b := by
  unfold pm
  positivity

theorem ratio_normalize {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    mean a b / pm p a b = ns (b / a) / power p (b / a) := by
  have hx := div_pos hb ha
  calc
    _ = mean (a * 1) (a * (b / a)) / pm p (a * 1) (a * (b / a)) := by
      rw [mul_one, mul_div_cancel₀ _ ha.ne']
    _ = _ := by
      rw [mean_homogeneous ha, pm_homogeneous hp ha zero_lt_one hx,
        mul_div_mul_left _ _ ha.ne', mean_unit, pm_unit]

/-- Normalization preserves the entire set of attainable ratios. -/
theorem ratios_eq {p : ℝ} (hp : 0 < p) :
    {r : ℝ | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ mean a b / pm p a b = r} =
      (fun x => ns x / power p x) '' Ioo (0 : ℝ) 1 := by
  ext r
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    rcases hab.lt_or_gt with h | h
    · rw [mean_symm a b, pm_symm p a b]
      exact ⟨a / b, ⟨div_pos ha hb, (div_lt_one hb).mpr h⟩, (ratio_normalize hp hb ha).symm⟩
    · exact ⟨b / a, ⟨div_pos hb ha, (div_lt_one ha).mpr h⟩, (ratio_normalize hp ha hb).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨1, x, zero_lt_one, hx.1, hx.2.ne', by rw [mean_unit, pm_unit]⟩

theorem sharp_eq {p : ℝ} (hp : 1 ≤ p) : sharp p = beta p := by
  rw [sharp, ratios_eq (zero_lt_one.trans_le hp), beta]

/-- A constant works for every pair exactly when it is at least beta p. -/
theorem beta_le_iff {p k : ℝ} (hp : 1 ≤ p) :
    beta p ≤ k ↔ ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → mean a b ≤ k * pm p a b := by
  constructor
  · intro hk a b ha hb hab
    apply (div_le_iff₀ (pm_pos ha hb)).mp
    apply le_trans _ hk
    unfold beta
    apply le_csSup
    · use 1 / Real.arsinh 1
      rintro _ ⟨x, hx, rfl⟩
      exact ratio_le hp hx
    · rw [← ratios_eq (zero_lt_one.trans_le hp)]
      exact ⟨a, b, ha, hb, hab, rfl⟩
  · intro h
    unfold beta
    apply csSup_le
    · exact ⟨_, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have h' := (div_le_iff₀ (pm_pos zero_lt_one hx.1)).mpr (h 1 x zero_lt_one hx.1 hx.2.ne')
      rwa [mean_unit, pm_unit] at h'

theorem beta_isLeast {p : ℝ} (hp : 1 ≤ p) :
    IsLeast {k : ℝ | ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b → mean a b ≤ k * pm p a b}
      (beta p) :=
  ⟨(beta_le_iff hp).mp le_rfl, fun _ hk => (beta_le_iff hp).mpr hk⟩

end YangSharp
