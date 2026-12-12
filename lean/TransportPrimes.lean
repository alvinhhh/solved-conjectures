import PNTWiener

open Filter Chebyshev Asymptotics
open scoped Topology

namespace TransportPrimes

/-- The sum in WeakPNT stops just before its natural-number argument. -/
theorem tendsto_psi_div : Tendsto (fun x : ℝ => psi x / x) atTop (𝓝 1) := by
  have hN : Tendsto (fun x : ℝ => ⌊x⌋₊ + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  have hratio : Tendsto (fun x : ℝ => ((⌊x⌋₊ + 1 : ℕ) : ℝ) / x) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [Nat.cast_add, Nat.cast_one, add_div, add_zero] using
      (tendsto_nat_floor_div_atTop.add h)
  have h := (WeakPNT.comp hN).mul hratio
  rw [one_mul] at h
  refine h.congr fun x => ?_
  simp only [Function.comp_apply, cumsum, Nat.range_succ_eq_Icc_zero, psi_eq_sum_Icc]
  exact div_mul_div_cancel₀ (by positivity)

/-- The contribution from proper prime powers is negligible at scale x. -/
theorem tendsto_theta_div : Tendsto (fun x : ℝ => theta x / x) atTop (𝓝 1) := by
  have hs : Real.sqrt =o[atTop] (id : ℝ → ℝ) := by
    refine isLittleO_of_tendsto (fun x hx => by simp [show x = 0 from hx]) ?_
    simp only [id_eq, Real.sqrt_div_self]
    exact tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have h := tendsto_psi_div.sub
    (isBigO_psi_sub_theta_sqrt.trans_isLittleO hs).tendsto_div_nhds_zero
  simpa only [Pi.sub_apply, id_eq, sub_div, sub_sub_cancel, sub_zero] using h

private theorem exists_prime_of_theta_lt {y x : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x)
    (hlt : theta y < theta x) : ∃ q : ℕ, Nat.Prime q ∧ y < q ∧ (q : ℝ) ≤ x := by
  by_contra! hn
  apply hlt.ne
  rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE]
  have he : Nat.primesLE ⌊y⌋₊ = Nat.primesLE ⌊x⌋₊ := by
    refine Finset.Subset.antisymm (Nat.primesLE_mono (Nat.floor_mono hyx)) ?_
    intro p hp
    obtain ⟨hpx, hprime⟩ := Nat.mem_primesLE.mp hp
    refine Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hy).mpr (le_of_not_gt ?_), hprime⟩
    intro hyp
    exact (hn p hprime hyp).not_ge ((Nat.le_floor_iff (hy.trans hyx)).mp hpx)
  rw [he]

theorem eventually_exists_prime (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, Nat.Prime q ∧ (1 - ε) * x ≤ q ∧ (q : ℝ) ≤ x := by
  obtain ⟨c, hc, hc1⟩ := exists_between (show max 0 (1 - ε) < (1 : ℝ) from
    max_lt zero_lt_one (sub_lt_self 1 hε))
  obtain ⟨hc0, hεc⟩ := max_lt_iff.mp hc
  have hscale : Tendsto (fun x : ℝ => theta (c * x) / x) atTop (𝓝 c) := by
    have h := (tendsto_theta_div.comp (tendsto_id.const_mul_atTop hc0)).mul_const c
    rw [one_mul] at h
    refine h.congr fun x => ?_
    change theta (c * x) / (c * x) * c = theta (c * x) / x
    rw [mul_comm c x, div_mul_eq_div_div, div_mul_cancel₀ _ hc0.ne']
  filter_upwards [hscale.eventually_lt tendsto_theta_div hc1,
    eventually_gt_atTop (0 : ℝ)] with x hlt hx
  obtain ⟨q, hq, hlo, hhi⟩ := exists_prime_of_theta_lt (mul_pos hc0 hx).le
    (mul_le_of_le_one_left hx.le hc1.le) ((div_lt_div_iff_of_pos_right hx).mp hlt)
  exact ⟨q, hq, (mul_le_mul_of_nonneg_right hεc.le hx.le).trans hlo.le, hhi⟩

end TransportPrimes

#print axioms WeakPNT
#print axioms TransportPrimes.eventually_exists_prime
