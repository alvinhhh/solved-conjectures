import PowerMid
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace RationalPower.Balance

private theorem isum_succ {a b : ℕ} (h : a ≤ b) (g : ℕ → ℝ) :
    isum a (b + 1) g = isum a b g + g b :=
  Finset.sum_Ico_succ_top h g

private theorem isum_drop {a b : ℕ} (h : a ≤ b) (F : ℕ → ℝ) :
    isum a b (fun j => F j - F (j + 1)) = F a - F b := by
  induction b, h using Nat.le_induction with
  | base => simp [isum]
  | succ b hab ih => rw [isum_succ hab, ih]; ring

private theorem energy_self (p : ℕ) : energy p p = 0 := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have ha : pos ((p : ℝ) - p) = 0 := by simp only [sub_self, pos, max_self]
  have hb : pos ((p : ℝ) - 2 * p) = 0 :=
    max_eq_left (by linarith only [hp0])
  rw [energy, ha, hb]
  ring

private theorem hinge_step (t h : ℝ) (hh : 0 ≤ h) :
    2 * h * pos (t - h / 2) ≤ pos t ^ 2 - pos (t - h) ^ 2 := by
  by_cases ht : t ≤ 0
  · rw [show pos (t - h / 2) = 0 from max_eq_left (by linarith only [ht, hh]),
      show pos t = 0 from max_eq_left ht,
      show pos (t - h) = 0 from max_eq_left (by linarith only [ht, hh])]
    norm_num
  · have ht0 : 0 ≤ t := (lt_of_not_ge ht).le
    by_cases hth : t ≤ h
    · rw [show pos t = t from max_eq_right ht0,
        show pos (t - h) = 0 from max_eq_left (by linarith only [hth])]
      by_cases hmid : t - h / 2 ≤ 0
      · rw [show pos (t - h / 2) = 0 from max_eq_left hmid]
        nlinarith only [sq_nonneg t]
      · rw [show pos (t - h / 2) = t - h / 2 from
          max_eq_right (le_of_lt (lt_of_not_ge hmid))]
        nlinarith only [sq_nonneg (t - h)]
    · have hht : h ≤ t := le_of_lt (lt_of_not_ge hth)
      rw [show pos t = t from max_eq_right ht0,
        show pos (t - h) = t - h from max_eq_right (sub_nonneg.mpr hht),
        show pos (t - h / 2) = t - h / 2 from
          max_eq_right (by linarith only [hht, hh])]
      nlinarith only []

private theorem discount_identity (j p : ℕ) :
    397 / 1000 * mid j - uncapped j p =
      pos (33 / 40 * (p : ℝ) - 603 / 1000 * mid j) := by
  unfold uncapped
  by_cases h : 397 / 1000 * mid j ≤ mid j - 33 / 40 * (p : ℝ)
  · rw [min_eq_left h,
      show pos (33 / 40 * (p : ℝ) - 603 / 1000 * mid j) = 0 from
        max_eq_left (by linarith only [h])]
    ring
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h)),
      show pos (33 / 40 * (p : ℝ) - 603 / 1000 * mid j) =
          33 / 40 * (p : ℝ) - 603 / 1000 * mid j from
        max_eq_right (by linarith only [h])]
    ring

private theorem discount_step (j p : ℕ) :
    603 / 500 * (397 / 1000 * mid j - uncapped j p) ≤
      pos (33 / 40 * (p : ℝ) - 603 / 1000 * (j : ℝ)) ^ 2 -
      pos (33 / 40 * (p : ℝ) - 603 / 1000 * ((j + 1 : ℕ) : ℝ)) ^ 2 := by
  rw [discount_identity]
  have h := hinge_step (33 / 40 * (p : ℝ) - 603 / 1000 * (j : ℝ))
    (603 / 1000) (by norm_num)
  have hm : 33 / 40 * (p : ℝ) - 603 / 1000 * (j : ℝ) - 603 / 1000 / 2 =
      33 / 40 * (p : ℝ) - 603 / 1000 * mid j := by unfold mid; ring
  have hn : 33 / 40 * (p : ℝ) - 603 / 1000 * (j : ℝ) - 603 / 1000 =
      33 / 40 * (p : ℝ) - 603 / 1000 * ((j + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [hm, hn] at h
  nlinarith only [h]

private theorem uncapped_large {p v : ℕ} (hv : 2 * p ≤ v) :
    energy p v ≤ isum p v (fun j => uncapped j p) := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hv' : 2 * (p : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have hpv : p ≤ v := by omega
  have hs : 603 / 500 * isum p v (fun j => 397 / 1000 * mid j - uncapped j p) ≤
      pos (33 / 40 * (p : ℝ) - 603 / 1000 * (p : ℝ)) ^ 2 -
        pos (33 / 40 * (p : ℝ) - 603 / 1000 * (v : ℝ)) ^ 2 := by
    calc
      603 / 500 * isum p v (fun j => 397 / 1000 * mid j - uncapped j p) =
          isum p v (fun j => 603 / 500 * (397 / 1000 * mid j - uncapped j p)) := by
        simp only [isum, Finset.mul_sum]
      _ ≤ isum p v (fun j =>
          pos (33 / 40 * (p : ℝ) - 603 / 1000 * (j : ℝ)) ^ 2 -
            pos (33 / 40 * (p : ℝ) - 603 / 1000 * ((j + 1 : ℕ) : ℝ)) ^ 2) := by
        apply Finset.sum_le_sum
        intro j hj
        exact discount_step j p
      _ = _ := isum_drop hpv (fun j => pos (33 / 40 * (p : ℝ) - 603 / 1000 * (j : ℝ)) ^ 2)
  have hstart : pos (33 / 40 * (p : ℝ) - 603 / 1000 * (p : ℝ)) = 111 / 500 * (p : ℝ) := by
    rw [show 33 / 40 * (p : ℝ) - 603 / 1000 * (p : ℝ) = 111 / 500 * (p : ℝ) by ring]
    exact max_eq_right (by positivity)
  have hsum : isum p v (fun j => 397 / 1000 * mid j - uncapped j p) =
      397 / 1000 * isum p v mid - isum p v (fun j => uncapped j p) := by
    simp only [isum, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hstart, hsum, sum_mid hpv] at hs
  have hbound : 603 / 500 * (397 / 1000 * (((v : ℝ) ^ 2 - (p : ℝ) ^ 2) / 2) -
      isum p v (fun j => uncapped j p)) ≤ (111 / 500 * (p : ℝ)) ^ 2 := by
    nlinarith only [hs, sq_nonneg (pos (33 / 40 * (p : ℝ) - 603 / 1000 * (v : ℝ)))]
  have he : energy p v = (p : ℝ) * (v : ℝ) - 3 / 2 * (p : ℝ) ^ 2 := by
    rw [energy,
      show pos ((v : ℝ) - p) = (v : ℝ) - p from
        max_eq_right (by linarith only [hv', hp0]),
      show pos ((v : ℝ) - 2 * p) = (v : ℝ) - 2 * p from
        max_eq_right (by linarith only [hv'])]
    ring
  rw [he]
  nlinarith only [hbound, sq_nonneg (397 / 1000 * (v : ℝ) - (p : ℝ)), sq_nonneg (p : ℝ)]

private theorem charge_linear {j p : ℕ} (hpj : p ≤ j) (hjp : j < 2 * p) :
    charge j p = mid j - (p : ℝ) := by
  have h : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hpj
  have h' : (j : ℝ) + 1 ≤ 2 * (p : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hjp)
  unfold charge mid
  rw [show pos ((j : ℝ) + 1 / 2 - p) = (j : ℝ) + 1 / 2 - p from
      max_eq_right (by linarith only [h]),
    min_eq_right (by linarith only [h'])]

private theorem deficit_identity {j p : ℕ} (hpj : p ≤ j) (hjp : j < 2 * p) :
    charge j p - uncapped j p = max (603 / 1000 * mid j - (p : ℝ)) (-7 / 40 * (p : ℝ)) := by
  rw [charge_linear hpj hjp]
  unfold uncapped
  by_cases h : 397 / 1000 * mid j ≤ mid j - 33 / 40 * (p : ℝ)
  · rw [min_eq_left h, max_eq_left (by linarith only [h])]
    ring
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h)), max_eq_right (by linarith only [h])]
    ring

private theorem uncapped_bound {p v : ℕ} (hv : p ≤ v) :
    energy p v ≤ isum p v (fun j => uncapped j p) := by
  by_cases hv2 : 2 * p ≤ v
  · exact uncapped_large hv2
  · have hv' : v ≤ 2 * p := (lt_of_not_ge hv2).le
    let g : ℕ → ℝ := fun j => charge j p - uncapped j p
    have hg : ∀ i ∈ Finset.Ico p (2 * p), ∀ j ∈ Finset.Ico p (2 * p), i ≤ j → g i ≤ g j := by
      intro i hi j hj hij
      have hi' := Finset.mem_Ico.mp hi
      have hj' := Finset.mem_Ico.mp hj
      dsimp only [g]
      rw [deficit_identity hi'.1 hi'.2, deficit_identity hj'.1 hj'.2]
      apply max_le_max _ le_rfl
      have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      unfold mid
      linarith only [h]
    have hfull : isum p (2 * p) g ≤ 0 := by
      have h := uncapped_large (p := p) (v := 2 * p) le_rfl
      have he : isum p (2 * p) g = energy p (2 * p) - isum p (2 * p) (fun j => uncapped j p) := by
        dsimp only [g]
        simp only [isum, Finset.sum_sub_distrib]
        rw [show (∑ j ∈ Finset.Ico p (2 * p), charge j p) = energy p (2 * p) from by
          have hs := sum_charge (show p ≤ 2 * p by omega) p
          rw [energy_self, sub_zero] at hs
          exact hs]
      rw [he]
      linarith only [h]
    have hpre := prefix_max g hv hv' hg
    rw [max_eq_left hfull] at hpre
    have he : isum p v g = energy p v - isum p v (fun j => uncapped j p) := by
      dsimp only [g]
      simp only [isum, Finset.sum_sub_distrib]
      rw [show (∑ j ∈ Finset.Ico p v, charge j p) = energy p v from by
        have hs := sum_charge hv p
        rw [energy_self, sub_zero] at hs
        exact hs]
    rw [he] at hpre
    linarith only [hpre]

private theorem uncapped_mono (p : ℕ) : Monotone (fun j => uncapped j p) := by
  intro i j hij
  have h : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  unfold uncapped mid
  exact min_le_min (by linarith only [h]) (by linarith only [h])

theorem cumulative {p v : ℕ} (hp : 0 < p) (hv : p ≤ v) :
    energy p v ≤ isum p v (fun j => q j p) := by
  by_cases hz : p = 0
  · subst p
    exact False.elim (Nat.lt_irrefl 0 hp)
  · have hcap : ∀ v, p ≤ v → isum p v (fun j => charge j p) ≤ isum p v (fun j => q j p) := by
      intro v hv
      induction v, hv using Nat.le_induction with
      | base => simp [isum]
      | succ v hpv ih =>
        by_cases hc : uncapped v p ≤ (p : ℝ)
        · have he : isum p (v + 1) (fun j => q j p) = isum p (v + 1) (fun j => uncapped j p) := by
            apply Finset.sum_congr rfl
            intro j hj
            have hj' := Finset.mem_Ico.mp hj
            unfold q
            exact min_eq_left ((uncapped_mono p (by omega : j ≤ v)).trans hc)
          rw [he, sum_charge (by omega) p, energy_self, sub_zero]
          exact uncapped_bound (by omega)
        · rw [isum_succ hpv, isum_succ hpv,
            show q v p = (p : ℝ) from min_eq_right (le_of_lt (lt_of_not_ge hc))]
          exact add_le_add ih (min_le_left _ _)
    have h := hcap v hv
    rw [sum_charge hv p, energy_self, sub_zero] at h
    exact h

end RationalPower.Balance
end
