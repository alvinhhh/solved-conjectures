import ElephantRecurrence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

open MeasureTheory Real Set Elephant.Inversion
noncomputable section
namespace Elephant.Interpolation

variable {F G : SeqR} {K L b : ℝ}

theorem Regular.enlarge (hf : Regular K F) (h : K ≤ L) : Regular L F := by
  obtain ⟨C,w,hC,hw,hn,he⟩ := hf
  exact ⟨C,w,hC.trans h,hw,hn.trans h,he⟩

theorem Regular.plus (hf : Regular K F) (hg : Regular L G) : Regular (K+L) (F+G) := by
  obtain ⟨C,w,hC,hw,hn,he⟩ := hf
  obtain ⟨D,v,hD,hv,hm,hu⟩ := hg
  refine ⟨C+D,fun x => w x + v x,(abs_add_le _ _).trans (add_le_add hC hD),
    hw.add hv, (hw.norm_add hv).trans (add_le_add hn hm), fun n => ?_⟩
  have hn0 : (0:ℝ) ≤ ↑(2*n : ℕ) := by positivity
  rw [Pi.add_apply, he, hu, hw.lap_add hv (by linarith)]
  ring

theorem Regular.times (hf : Regular K F) {u : ℝ} (hu : 0 ≤ u) : Regular (u*K) (u • F) := by
  obtain ⟨C,w,hC,hw,hn,he⟩ := hf
  refine ⟨u*C, fun t => u*w t, ?_, hw.scale u, ?_, fun n => ?_⟩
  · rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hC hu
  · rw [wnorm_scale, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left hn hu
  rw [Pi.smul_apply, smul_eq_mul, he, lap_scale]
  ring

theorem base_bounds (hb : 0 ≤ b) (hb' : b ≤ 1) : 1/2 ≤ base b ∧ base b ≤ 1 := by
  unfold base
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < 1+b)]
    linarith
  · rw [div_le_iff₀ (by positivity : 0 < 1+b)]
    linarith

theorem regular_nonlin (hb : 0 ≤ b) (hbk : b ≤ K) (hk : K ≤ 1)
    (hff : Regular (8*K*K) (mix F F))
    (hgf : Regular (8*K*K) (mix (flipSeq F) F))
    (h1 : Regular (8*K) (mix (atom 1) F))
    (hm : Regular (8*K) (mix (atom (-1)) F))
    (hg : Regular (8*K) (mix (atom 1) (flipSeq F)))
    (hop : Regular 8 (mix (atom (-1)) (atom 1))) :
    Regular (64*K) (fun n => nonlinear b (total b F) n - base b) := by
  have hk0 := hb.trans hbk
  obtain ⟨hc1,hc2⟩ := base_bounds hb (hbk.trans hk)
  have hc : 0 ≤ base b := by linarith
  have he : (fun n => nonlinear b (total b F) n - base b) =
      (2:ℝ) • mix (atom 1) F + ((1+b) • mix F F + b • mix (flipSeq F) F +
      (b*base b) • (mix (atom (-1)) F + mix (atom 1) (flipSeq F) +
        base b • mix (atom (-1)) (atom 1))) := by
    funext n
    rw [expansion hb]
    simp only [rhs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he]
  have hkk : 8*K*K ≤ 8*K := mul_le_of_le_one_right (by positivity) hk
  have hA := (hff.enlarge hkk).times (show 0 ≤ 1+b by positivity)
  have hB := (hgf.enlarge hkk).times hb
  have hC := ((hm.plus hg).plus (hop.times hc)).times (mul_nonneg hb hc)
  have hC' : b*base b*(8*K + 8*K + base b * 8) ≤ K*24 :=
    mul_le_mul ((mul_le_of_le_one_right hb hc2).trans hbk) (by linarith)
      (by positivity) hk0
  apply ((h1.times (show (0:ℝ) ≤ 2 by norm_num)).plus ((hA.plus hB).plus hC)).enlarge
  nlinarith [mul_le_of_le_one_right hk0 (hbk.trans hk)]

theorem regular_pole {C : ℝ} {w : ℝ → ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/16)
    (hw : Weighted (3/2) w)
    (he : ∀ n : ℕ, F (2*n) + 2*b * ((base b + F (2*n)) / (↑(2*n : ℕ) + 1)) =
        C / (↑(2*n : ℕ) + 1) + lap w ↑(2*n : ℕ)) :
    ∀ n : ℕ, denom (base b) (1+2*b) (C-2*b*base b-2*b*lap w (-(1+2*b)))
      (removed 1 (1+2*b) w) ↑(2*n : ℕ) = total b F (2*n) := by
  intro n
  have hs : (0:ℝ) ≤ ↑(2*n : ℕ) := by positivity
  have hs1 : (↑(2*n : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  have hs2 : (↑(2*n : ℕ) : ℝ) + (1+2*b) ≠ 0 := by positivity
  rw [denom, total, hw.lap_removed (by linarith) (by linarith) (by linarith)]
  have e := he n
  field_simp at e ⊢
  linear_combination -e

private theorem small_flip_aux (hF : Small K F) : Small K (flipSeq F) := by
  obtain ⟨f,hf,hk,rfl⟩ := hF
  refine ⟨fun x => f (-x), ⟨hf.meas.comp measurable_neg, ?_, hf.int.comp_neg, ?_⟩, ?_, ?_⟩
  · intro x hx
    exact hf.support _ (by simpa using hx)
  · simpa only [weight, abs_neg] using hf.weighted.comp_neg
  · unfold cost at *
    rw [← integral_neg_eq_self (fun x => weight (3/4) x * |f x|)] at hk
    simpa only [weight, abs_neg] using hk
  · ext n
    rw [moment, flipSeq, moment, ← integral_const_mul,
      ← integral_neg_eq_self (fun x => x^n * f (-x))]
    simp only [neg_neg]
    congr 1
    funext x
    rw [← mul_assoc, ← mul_pow, neg_one_mul]

private theorem small_one_aux (hF : Small K F) : |F 1| ≤ K := by
  obtain ⟨f,hf,hk,rfl⟩ := hF
  refine (abs_integral_le_integral_abs.trans ?_).trans hk
  have he (x : ℝ) : |x^1 * f x| ≤ weight (3/4) x * |f x| := by
    by_cases hx : 1 < |x|
    · simp [hf.support _ hx]
    rw [pow_one, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    by_cases hx' : x = 0
    · subst x
      simp only [abs_zero, weight]
      positivity
    exact (le_of_not_gt hx).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (abs_pos.mpr hx') (le_of_not_gt hx) (by norm_num))
  have hi : Integrable (fun x : ℝ => |x^1 * f x|) := by
    have hm := hf.meas
    refine hf.weighted.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simpa only [Real.norm_eq_abs, abs_abs] using he x
  exact integral_mono hi hf.weighted he



theorem glrs_of_full {a : ℝ} {m : SeqR}
    (hz : m 0 = 1) (ho : m 1 = 1)
    (h : ∀ n : ℕ, (1+a*n)*m n = ∑ i ∈ Finset.range (n+1),
      (if Even i then (1:ℝ) else a)*m i*m (n-i)) : GLRS a m := by
  refine ⟨hz,ho,fun n hn => ?_⟩
  have he := h n
  rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ n),
    Finset.sum_range_one, Nat.sub_self, Nat.sub_zero, hz, ite_eq_left (by simp : Even 0)] at he
  unfold coeff
  linarith only [he]

theorem extract {b K : ℝ} {F : SeqR} (hb : 0 ≤ b) (hb' : b ≤ 1/16)
    (hbk : b ≤ K) (hk : K ≤ 1/10000) (h : Balanced b (total b F))
    (hr : Regular (64*K) (fun n => nonlinear b (total b F) n - base b)) :
    ∃ d : ℝ, ∃ w : ℝ → ℝ, |d| ≤ 68*K ∧ Weighted (3/2) w ∧ wnorm (3/2) w ≤ 128*K ∧
      ∀ n : ℕ, denom (base b) (1+2*b) d w ↑(2*n) = total b F (2*n) := by
  obtain ⟨C,v,hC,hv,hn,he⟩ := hr
  have hl : 1+2*b < 3/2 := by linarith
  refine ⟨C-2*b*base b-2*b*lap v (-(1+2*b)), removed 1 (1+2*b) v, ?_,
    hv.removed_weighted hl 1, ?_, regular_pole hb hb' hv ?_⟩
  · obtain ⟨hc,hc'⟩ := base_bounds hb (by linarith)
    have ha : |lap v (-(1+2*b))| ≤ 1 :=
      (hv.lap_bound (by linarith)).trans (hn.trans (by linarith))
    refine (abs_sub _ _).trans ?_
    refine (add_le_add_left (abs_sub _ _) _).trans ?_
    rw [abs_mul (2*b) (base b), abs_mul (2*b) (lap v _), abs_of_nonneg (show 0 ≤ 2*b by positivity),
      abs_of_nonneg (show 0 ≤ base b by linarith)]
    linarith [mul_le_of_le_one_right (show 0 ≤ 2*b by positivity) ha,
      mul_le_of_le_one_right (show 0 ≤ 2*b by positivity) hc']
  · have h1 : |1+2*b-1| / (3/2-(1+2*b)) ≤ 1 := by
      rw [div_le_iff₀ (by linarith : 0 < 3/2-(1+2*b)),
        abs_of_nonneg (show 0 ≤ 1+2*b-1 by linarith)]
      linarith
    refine (hv.removed_norm hl 1).trans ?_
    have h2 := mul_le_mul_of_nonneg_right
      (show 1 + |1+2*b-1| / (3/2-(1+2*b)) ≤ 2 by linarith) (wnorm_nonneg (3/2) v)
    linarith
  · intro n
    rw [← he]
    have hm := h (2*n)
    change _ = nonlinear b (total b F) (2*n) - base b
    rw [← hm, total]
    ring

def Interpolates (a : ℝ) (m : SeqR) : Prop :=
  ∃ ρ d : ℝ, ∃ w : ℝ → ℝ, 0 < ρ ∧ 3/4 ≤ 2*a/(1+a) ∧ |1/a-1| ≤ 1/8 ∧
    |d| < 1/16 ∧ Weighted (3/2) w ∧ wnorm (3/2) w < 1/16 ∧
    |d| ≤ 6800000*(1-a) ∧ wnorm (3/2) w ≤ 12800000*(1-a) ∧
    ∀ n : ℕ, denom (2*a/(1+a)) (1/a) d w ↑(2*n) = m (2*n) / ρ^(2*n)

variable
    (hmm : ∀ {K L : ℝ} {F G : SeqR}, Small K F → Small L G → Regular (8*K*L) (mix F G))
    (h1 : ∀ {K x : ℝ} {F : SeqR}, Small K F → |x| = 1 → Regular (8*K) (mix (atom x) F))
    (hop : Regular 8 (mix (atom (-1)) (atom 1)))

include hmm h1 hop in
theorem interpolate_of_fixed {a b : ℝ} {m F : SeqR}
    (ha : 3/4 ≤ a) (ha' : a ≤ 1) (hm : GLRS a m)
    (hab : a*(1+2*b) = 1) (hb : 0 ≤ b) (hb' : b ≤ 1/1000000000)
    (hf : Small (100000*b) F) (hs : Solves (rhs b F) F) :
    Interpolates a m := by
  have hba : b ≤ 1-a := by nlinarith
  have hba' : 1/a = 1+2*b := by
    rw [div_eq_iff (by linarith : a ≠ 0), mul_comm, hab]
  have hbase : 2*a/(1+a) = base b := by
    rw [base, div_eq_div_iff (by linarith : 1+a ≠ 0) (by linarith : 1+b ≠ 0)]
    linarith
  have hc := base_bounds hb (by linarith)
  have hpos : 0 < total b F 1 := by
    unfold total
    linarith [(abs_le.mp (small_one_aux hf)).1]
  have hneg := small_flip_aux hf
  have hr := regular_nonlin hb (by linarith : b ≤ 100000*b) (by linarith)
    (hmm hf hf) (hmm hneg hf) (h1 hf (by norm_num : |(1:ℝ)| = 1))
    (h1 hf (by norm_num : |(-1:ℝ)| = 1)) (h1 hneg (by norm_num : |(1:ℝ)| = 1)) hop
  obtain ⟨d,w,hd,hw,hn,he⟩ := extract hb (by linarith) (by linarith) (by linarith)
    (hs.normalize hb hpos).2 hr
  refine ⟨1/total b F 1,d,w,by positivity,?_,?_,by linarith,hw,by linarith,
    by linarith,by linarith,fun n => ?_⟩
  · rw [le_div_iff₀ (by linarith : 0 < 1+a)]
    linarith
  · rw [hba']
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [hbase,hba',he,hm.scaled ha ha' hab hb hs hpos]

include hmm h1 hop in
theorem interpolation_interval
    (hfixed : ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℝ, 0 < b → b < δ →
      ∃ F, Small (100000*b) F ∧ Solves (rhs b F) F) :
    ∃ a₀ : ℝ, 3/4 < a₀ ∧ a₀ < 1 ∧ ∀ a : ℝ, a₀ < a → a < 1 →
      ∀ m : SeqR, GLRS a m → Interpolates a m := by
  obtain ⟨δ,hδ,hf⟩ := hfixed
  let ε := min δ (1/1000000000)
  have he : 0 < ε := lt_min hδ (by norm_num)
  have he1 : ε ≤ δ := min_le_left _ _
  have he2 : ε ≤ 1/1000000000 := min_le_right _ _
  refine ⟨1-ε,by linarith,by linarith,fun a ha ha' m hm => ?_⟩
  let b := (1/a-1)/2
  have h0 : 0 < a := by linarith
  have hb : 0 < b := by
    have : 1 < 1/a := (lt_div_iff₀ h0).mpr (by linarith)
    unfold b
    linarith
  have hab : a*(1+2*b) = 1 := by
    unfold b
    field_simp
    ring
  have hba : b ≤ 1-a := by nlinarith
  obtain ⟨F,hF,hs⟩ := hf b hb (by linarith)
  exact interpolate_of_fixed hmm h1 hop (by linarith) ha'.le hm hab hb.le (by linarith) hF hs

#print axioms glrs_of_full
#print axioms regular_pole
#print axioms interpolation_interval

end Elephant.Interpolation
