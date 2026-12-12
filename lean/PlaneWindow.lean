import PlaneApprox
import PlaneLocal
import PlaneGrowth
import PlaneFinish

/-! The signed difference on the coverage window. -/

namespace SteinerTime
open Finset
noncomputable section
universe u

private def bound : ℝ := 2^90 * 4 + 4
private def err (r : ℝ) := (Real.log r)^3/r^4

private theorem err_bounds {r : ℝ} (hr : 2 ≤ r) (hl : 2 ≤ Real.log r) :
    1/r^9 ≤ err r ∧ 1/r^4 ≤ err r := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have h : 1/r^4 ≤ err r := div_le_div_of_nonneg_right
    (one_le_pow₀ (show 1 ≤ Real.log r by linarith only [hl])) (by positivity)
  exact ⟨(one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ hr1 (by decide : 4 ≤ 9))).trans h,h⟩

private theorem slice_symm {α : Type u} [Fintype α] (Y : Finset α → ℝ)
    (a : ℝ) (k : ℕ) (hk : k ≤ Fintype.card α) :
    sliceExp (symmSlice Y) a k = Real.exp (a * avg k Y) := by
  refine Eq.trans ?_ (avg_constant k hk _)
  unfold sliceExp avg
  congr 1
  apply sum_congr rfl
  intro E hE
  change Real.exp (a * avg E.card Y) = Real.exp (a * avg k Y)
  rw [(mem_powersetCard.mp hE).2]

private theorem early_estimate {C B r x y : ℝ} (hr : 0 < r)
    (hc : bound + B ≤ C) (hxy : |x-y| ≤ bound/r^4) (hy : |y| ≤ B/r^4) :
    x ≤ C / r^4 := by
  have h := div_le_div_of_nonneg_right hc (show 0 ≤ r^4 by positivity)
  rw [add_div] at h
  linarith only [h, (abs_le.mp hxy).2, (abs_le.mp hy).2]

private theorem diff_estimate {x y X Y z a b : ℝ} (hx : |x-X| ≤ a)
    (hy : |y-Y| ≤ a) (h : |X-Y-z| ≤ b) :
    |x-y-z| ≤ 2*a+b := by
  rw [abs_le] at hx hy h ⊢
  constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,h.1,h.2]

private theorem window_gap (n K : ℕ) (r t τ C J : ℝ) (c d : ℕ → ℝ)
    (f g : ℕ → ℝ) (v w : ℝ) (hcut : Cutoff n K r)
    (hl : 2 ≤ Real.log r) (ht : 0 ≤ t) (ht' : t ≤ rightEnd r)
    (hJ : 0 < J) (hC : 2 * bound + 91*2^90*(2+J) ≤ C)
    (hf : ∀ k, k ≤ 90 → |f k - binEval 90 c k| ≤ 1/r^9)
    (hg : ∀ k, k ≤ 90 → |g k - binEval 90 d k| ≤ 1/r^9)
    (hv : |v - tilt n t c| ≤ bound/r^4)
    (hw : |w - tilt n t d| ≤ bound/r^4)
    (hj : ∀ k : ℕ, k ≤ 90 → ∀ a : ℝ, a = t/r → 0 ≤ a → a ≤ 8 * Real.log r / r →
      a * (1+(k:ℝ))^2 ≤ 1 →
      |f k - g k - a^2 * τ / 2 * (k.choose 3 : ℝ)| ≤ J * (Real.log r)^3 / r^4) :
    |w - v - τ / (2*r^2) * t^2 * kernel n 3 t| ≤ C * (Real.log r)^3 / r^4 := by
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) hcut.hr
  have he := err_bounds hcut.hr hl
  have he0 : 0 ≤ err r := (show 0 ≤ 1/r^4 by positivity).trans he.2
  let a := t/r
  have ha : 0 ≤ a := div_nonneg ht hr.le
  have ha' : a ≤ 8 * Real.log r / r := div_le_div_of_nonneg_right ht' hr.le
  have hb (k : ℕ) (hk : k ≤ 90) :
      |binEval 90 c k - binEval 90 d k - a^2 * τ / 2 * (k.choose 3 : ℝ)| ≤
        (2+J)*err r := by
    have hkn : (k:ℝ) ≤ K := by exact_mod_cast hk.trans hcut.lower
    have hsmall : a * (1+(k:ℝ))^2 ≤ 1 :=
      (mul_le_mul ha' (pow_le_pow_left₀ (by positivity)
        (show 1+(k:ℝ) ≤ 2+(K:ℝ) by linarith only [hkn]) 2)
        (by positivity) (ha.trans ha')).trans hcut.small
    have h1 := (hf k hk).trans he.1
    have h2 := (hg k hk).trans he.1
    rw [abs_sub_comm] at h1 h2
    rw [add_mul]
    apply diff_estimate h1 h2
    rw [err, ← mul_div_assoc]
    exact hj k hk a rfl ha ha' hsmall
  have htrans := tilt_gap n t (a^2 * τ / 2) ((2+J)*err r) c d ht (by positivity) hb
  have scale : bound/r^4 ≤ bound * err r := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left he.2
      (show 0 ≤ bound by unfold bound; positivity)
  have hmain : τ / (2*r^2) * t^2 = a^2 * τ / 2 := by
    unfold a
    rw [div_pow]
    ring
  rw [hmain]
  refine (diff_estimate (hw.trans scale) (hv.trans scale) htrans).trans ?_
  rw [← mul_assoc, ← mul_assoc (91 * 2^90 : ℝ), ← add_mul]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hC he0

/-- The full family completes sooner on the central time window to leading order.
The separate endpoint bounds control the entire early interval by monotonicity. -/
theorem window : WindowEstimate.{u} := by
  obtain ⟨R,hR,hgrowth⟩ := growth
  obtain ⟨J,hJ,hlocal⟩ := local_exp.{u}
  obtain ⟨B,hB,hearly⟩ := tilt_early
  let C := max (bound+B) (2 * bound + 91*2^90*(2+J))
  have hbound : 0 < bound := by unfold bound; positivity
  have hC : 0 < C := lt_of_lt_of_le (add_pos hbound hB) (le_max_left _ _)
  refine ⟨C,R,hC,hR,?_⟩
  intro α _ _ D s hd hr
  let n := Fintype.card α
  let r := rep α s
  let p := prob α s
  let A := leftEnd n r
  let Y := saving D s
  let U := truncSaving D 10
  have hr0 : 0 < r := rep_pos D s hd
  have hp : 0 < p := prob_pos D s hd
  obtain ⟨hn1,hn2⟩ := size_bounds D s hd
  obtain ⟨hlog,hn,hA,hAB,hstart,K,hlo,hhi,hsize,hsmall,htr,hacc⟩ :=
    hgrowth r hr n hn1 hn2
  have hcut : Cutoff n K r := ⟨hR.trans hr,hlo,hhi,hsize,hsmall,htr,hacc⟩
  obtain ⟨hD,hF⟩ := tilt_data D s hd (by change 180 ≤ Fintype.card α at hn; omega)
  have approxD (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ rightEnd r)
      (hl : (n:ℝ) * Real.exp (-t) ≤ 5 * Real.log r) :=
    approximation D p r t Y U K hD hcut hp ht ht' hl
      (fun E => (normalized_rates D s hd E).1)
  have approxF (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ rightEnd r)
      (hl : (n:ℝ) * Real.exp (-t) ≤ 5 * Real.log r) :=
    approximation (full α s) p r t (symmSlice Y) (symmSlice U) K hF hcut hp ht ht' hl
      (fun E => (normalized_rates D s hd E).2)
  refine ⟨hA,hAB,?_,?_,?_⟩
  · obtain ⟨c,hc,_,hv⟩ := approxD A hA hAB hstart.le
    exact early_estimate hr0 (le_max_left _ _) hv (hearly n A r c hA hr0 hstart.ge hc)
  · obtain ⟨d,hd',_,hw⟩ := approxF A hA hAB hstart.le
    exact early_estimate hr0 (le_max_left _ _) hw (hearly n A r d hA hr0 hstart.ge hd')
  · intro t ht
    have ht0 := hA.trans ht.1
    have hl : (n:ℝ) * Real.exp (-t) ≤ 5 * Real.log r :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ht.1))
        (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans hstart.le
    obtain ⟨c,_,hf,hv⟩ := approxD t ht0 ht.2 hl
    obtain ⟨d,_,hg,hw⟩ := approxF t ht0 ht.2 hl
    apply window_gap n K r t (tau α s) C J c d (sliceExp Y (t/r))
      (sliceExp (symmSlice Y) (t/r)) _ _ hcut hlog ht0 ht.2 hJ (le_max_right _ _)
      hf hg hv hw
    intro k hk a ha ha0 ha' hasmall
    subst a
    have hkn : k ≤ Fintype.card α := hk.trans (hlo.trans hhi.le)
    rw [slice_symm _ _ _ hkn]
    exact hlocal α D s hd hlog hn k hk _ ha0 ha' hasmall

end
end SteinerTime

#print axioms SteinerTime.window
