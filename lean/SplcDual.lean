import SplcRates

/-! A finite dual test for all real alternatives under one budget. -/
noncomputable section
namespace SplcMarket.Sack
variable {A : Type} [Fintype A] (S : Sack A)

def profit (a : A → ℝ) := ∑ i, S.rate i * a i

def bound (r : ℝ) :=
  r * S.budget + ∑ i, max 0 (S.rate i - r * S.price i) * S.len i

def fits (a : A → ℝ) : Prop := ∀ i, 0 ≤ a i ∧ a i ≤ S.len i

omit [Fintype A] in
private theorem per_item {a : A → ℝ} (ha : S.fits a) (r : ℝ) (i : A) :
    (S.rate i - r * S.price i) * a i ≤ max 0 (S.rate i - r * S.price i) * S.len i :=
  mul_le_mul (le_max_right _ _) (ha i).2 (ha i).1 (le_max_left ..)

private theorem revenue (r : ℝ) (a : A → ℝ) :
    S.profit a = r * S.spending a + ∑ i, (S.rate i - r * S.price i) * a i := by
  unfold spending profit
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem upper {r : ℝ} (hr : 0 ≤ r) {a : A → ℝ} (ha : S.fits a)
    (hb : S.spending a ≤ S.budget) : S.profit a ≤ S.bound r := by
  rw [S.revenue r a]
  exact add_le_add (mul_le_mul_of_nonneg_left hb hr)
    (Finset.sum_le_sum fun i _ => S.per_item ha r i)

/-- The same fraction of all tied segments suffices. -/
def blend (r t : ℝ) (i : A) := S.strict r i + t * (S.weak r i - S.strict r i)

omit [Fintype A] in
theorem blend_fits (r : ℝ) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    S.fits (S.blend r t) := by
  intro i
  have h := S.len_nonneg i
  rcases lt_trichotomy (r * S.price i) (S.rate i) with hp | hp | hp
  · simp [blend,weak,strict,hp,hp.le,h]
  · simp [blend,weak,strict,hp,mul_nonneg hl h,mul_le_of_le_one_left h hu]
  · simp [blend,weak,strict,not_lt.mpr hp.le,not_le.mpr hp,h]

private theorem blend_spending (r t : ℝ) :
    S.spending (S.blend r t) = S.spending (S.strict r) +
      t * (S.spending (S.weak r) - S.spending (S.strict r)) := by
  unfold spending
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by unfold blend; ring)

omit [Fintype A] in
private theorem blend_term (r t : ℝ) (i : A) :
    (S.rate i - r * S.price i) * S.blend r t i =
      max 0 (S.rate i - r * S.price i) * S.len i := by
  rcases lt_trichotomy (r * S.price i) (S.rate i) with hp | hp | hp
  · rw [max_eq_right (sub_nonneg.mpr hp.le)]
    simp [blend, weak, strict, hp, hp.le]
  · simp [hp]
  · rw [max_eq_left (sub_nonpos.mpr hp.le)]
    simp [blend,weak,strict,not_lt.mpr hp.le,not_le.mpr hp]

private theorem interpolate {x y b r : ℝ} (h : x ≤ b) (hl : r = 0 ∨ b ≤ y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x + t * (y - x) ≤ b ∧ r * (x + t * (y-x)) = r * b := by
  rcases hl with rfl | hl
  · exact ⟨0, le_rfl, zero_le_one, by simpa using h, by simp⟩
  rcases h.eq_or_lt with rfl | h
  · exact ⟨0, le_rfl, zero_le_one, by simp, by simp⟩
  have hp := sub_pos.mpr (h.trans_le hl)
  refine ⟨(b-x)/(y-x), div_nonneg (sub_nonneg.mpr h.le) hp.le,
    (div_le_one hp).mpr (by linarith), ?_⟩
  rw [div_mul_cancel₀ _ hp.ne',add_sub_cancel]
  exact ⟨le_rfl,rfl⟩

theorem attain :
    ∃ r ∈ S.multipliers, ∃ a, S.fits a ∧ S.spending a ≤ S.budget ∧ S.profit a = S.bound r := by
  obtain ⟨r,hr,hx,hy⟩ := S.threshold
  obtain ⟨t,hl,hu,hb,he⟩ := interpolate hx hy
  refine ⟨r,hr,S.blend r t,S.blend_fits r hl hu,?_,?_⟩
  · rwa [S.blend_spending]
  · rw [S.revenue r _, S.blend_spending, he]
    exact congrArg _ (Finset.sum_congr rfl (fun i _ => S.blend_term r t i))

theorem all_iff (target : ℝ) :
    (∀ a, S.fits a → S.spending a ≤ S.budget → S.profit a ≤ target) ↔
    ∃ r ∈ S.multipliers, S.bound r ≤ target := by
  constructor
  · intro h
    obtain ⟨r,hr,a,ha,hb,he⟩ := S.attain
    exact ⟨r,hr,he ▸ h a ha hb⟩
  · rintro ⟨r,hr,he⟩ a ha hb
    exact (S.upper (S.multiplier_nonneg hr) ha hb).trans he

end SplcMarket.Sack
end

#print axioms SplcMarket.Sack.profit
#print axioms SplcMarket.Sack.bound
#print axioms SplcMarket.Sack.fits
#print axioms SplcMarket.Sack.upper
#print axioms SplcMarket.Sack.blend
#print axioms SplcMarket.Sack.blend_fits
#print axioms SplcMarket.Sack.attain
#print axioms SplcMarket.Sack.all_iff
