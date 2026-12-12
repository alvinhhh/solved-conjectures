import RegionDefs
import RegionGate

noncomputable section
namespace SketchRegion
open SketchLimit

variable {k j : ℕ} {a b p : ℝ}

private theorem pair_mass (hp : p < 1) (x : Cube k) :
    mass p x = (1 - p) ^ k * odds p ^ wt x := by
  have he (i : Fin k) :
      bitMass p (x i) = (1 - p) * (if x i ≠ 0 then odds p else 1) := by
    by_cases hx : x i = 0
    · simp [bitMass, hx]
    · simp only [bitMass, ite_eq_right hx, ite_eq_left hx, odds]
      exact (mul_div_cancel₀ _ (sub_pos.mpr hp).ne').symm
  unfold mass wt
  simp_rw [he]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
  simp

-- The flip rates at the higher and lower weights, respectively.
private def high (a b : ℝ) (j : ℕ) : ℝ :=
  (g j b - g j a) / (odds b ^ j - odds a ^ j)

private def low (a b : ℝ) (j : ℕ) : ℝ :=
  a * (1 - odds a ^ j) + high a b j * odds a ^ j

private theorem pair_rates (hg : Gate j a b) (hj : j ≠ 0) :
    (0 ≤ high a b j ∧ high a b j ≤ 1) ∧
    (0 ≤ low a b j ∧ low a b j ≤ 1) ∧
    ∀ p ∈ ({a,b} : Set ℝ), low a b j - p = (high a b j - p) * odds p ^ j := by
  obtain ⟨ha, hab, hb, hc⟩ := hg
  have ha' : 0 < 1 - a := by linarith
  have hb' : 0 < 1 - b := by linarith
  have hs : 0 < odds a := div_pos ha ha'
  have hst : odds a < odds b := by
    unfold odds
    rw [div_lt_div_iff₀ ha' hb']
    linarith
  have ht : odds b ≤ 1 := by
    unfold odds
    rw [div_le_iff₀ hb']
    linarith
  have hS := pow_nonneg hs.le j
  have hST := pow_lt_pow_left₀ hst hs.le hj
  have hT : odds b ^ j ≤ 1 := pow_le_one₀ (hs.trans hst).le ht
  have hd := sub_pos.mpr hST
  have hv : 0 ≤ high a b j := div_nonneg (sub_nonneg.mpr hc) hd.le
  have hv' : high a b j ≤ 1 := by
    unfold high g
    rw [div_le_iff₀ hd]
    have h := mul_le_mul (sub_le_sub_left hab.le 1) (sub_le_sub_left hST.le 1)
      (sub_nonneg.mpr hT) ha'.le
    linarith only [h]
  have hU := sub_nonneg.mpr (hST.le.trans hT)
  refine ⟨⟨hv, hv'⟩, ⟨add_nonneg (mul_nonneg ha.le hU) (mul_nonneg hv hS), ?_⟩, ?_⟩
  · unfold low
    linarith only [mul_le_mul_of_nonneg_right (show a ≤ 1 by linarith) hU,
      mul_le_mul_of_nonneg_right hv' hS]
  · intro p hp
    rcases hp with rfl | hp
    · unfold low
      ring
    · obtain rfl : p = b := hp
      have he : high a p j * (odds p ^ j - odds a ^ j) = g j p - g j a :=
        div_mul_cancel₀ _ hd.ne'
      unfold g at he
      unfold low
      linarith only [he]

private def flipRate (a b : ℝ) (x y : Cube k) : ℝ :=
  if wt x < wt y then low a b (wt y - wt x)
  else if wt y < wt x then high a b (wt x - wt y)
  else 0

private theorem ordered_rates (hg : Gate k a b) (x y : Cube k) (hxy : wt x ≤ wt y) :
    (0 ≤ flipRate a b x y ∧ flipRate a b x y ≤ 1) ∧
    (0 ≤ flipRate a b y x ∧ flipRate a b y x ≤ 1) ∧
    ∀ p ∈ ({a,b} : Set ℝ),
      (flipRate a b x y - p) * mass p x = (flipRate a b y x - p) * mass p y := by
  have hp (p : ℝ) (h : p ∈ ({a,b} : Set ℝ)) : p < 1 := by
    have hab := hg.2.1
    have hb := hg.2.2.1
    rcases h with rfl | h
    · linarith
    · obtain rfl : p = b := h
      linarith
  rcases hxy.eq_or_lt with he | hlt
  · simp only [flipRate, he, lt_self_iff_false, ite_false]
    refine ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, fun p h => ?_⟩
    rw [pair_mass (hp p h) x, pair_mass (hp p h) y, he]
  · have hy : wt y ≤ k := by
      simpa [wt] using Finset.card_filter_le Finset.univ (fun i => y i ≠ 0)
    have hj : wt y - wt x ≤ k := (Nat.sub_le _ _).trans hy
    obtain ⟨hv, hu, he⟩ := pair_rates (hg.mono hj) (Nat.sub_pos_of_lt hlt).ne'
    simp only [flipRate, ite_eq_left hlt, ite_eq_right hlt.not_gt]
    refine ⟨hu, hv, fun p h => ?_⟩
    have hpow : odds p ^ wt y = odds p ^ wt x * odds p ^ (wt y - wt x) := by
      rw [← pow_add, Nat.add_sub_of_le hxy]
    rw [he p h, pair_mass (hp p h) x, pair_mass (hp p h) y, hpow]
    ring

theorem pair_flip {k : ℕ} {a b : ℝ} (hg : Gate k a b) (h : Cube k) :
    ∃ D : Cube k → ℝ, (∀ x, 0 ≤ D x ∧ D x ≤ 1) ∧ ∀ p ∈ ({a,b} : Set ℝ), ∀ x,
      (1-D x)*mass p x + D (x+h)*mass p (x+h) = (1-p)*mass p x + p*mass p (x+h) := by
  refine ⟨fun x => flipRate a b x (x + h), fun x => ?_, fun p hp x => ?_⟩
  · rcases le_total (wt x) (wt (x+h)) with hx | hx
    · exact (ordered_rates hg x (x+h) hx).1
    · exact (ordered_rates hg (x+h) x hx).2.1
  · have hh : h + h = 0 := by
      funext i
      exact (show ∀ z : Bit, z + z = 0 by decide) (h i)
    simp only [add_assoc x h h, hh, add_zero]
    rcases le_total (wt x) (wt (x+h)) with hx | hx
    · linarith only [(ordered_rates hg x (x+h) hx).2.2 p hp]
    · linarith only [(ordered_rates hg (x+h) x hx).2.2 p hp]

end SketchRegion
