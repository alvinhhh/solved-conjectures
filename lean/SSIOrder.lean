import SSILower
import SSIUpper

namespace SSI
open Finset
noncomputable section

variable {α : Type} [DecidableEq α] [Fintype α]

/-- The strict version of the labelled order average, with equality allowed
on the losing side of the threshold. -/
theorem strict_order_bridge (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (q : ℝ) (i : α) :
    phi (V true w q) i =
      (GLT.orderMean i (fun S =>
        if W w S ≤ q ∧ q < W w S + w i then 1 else 0) : ℝ) := by
  rw [GLT.order_mean, Rat.cast_sum, phi]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h => notMem_erase i univ (mem_powerset.mp hS h)
  have hiw : W w (insert i S) = W w S + w i := by
    rw [W, W, sum_insert hi, add_comm]
  simp only [V, test, ↓reduceIte, hiw, coeff, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  by_cases h : q < W w S
  · have hg := lt_of_lt_of_le h (le_add_of_nonneg_right (hw i))
    simp [h, hg, not_le.mpr h]
  · by_cases hg : q < W w S + w i
    · simp [h, hg, le_of_not_gt h]
    · simp [h, hg]

omit [DecidableEq α] in
private theorem signed_mass (v w : α → ℝ) (hv : (∑ i, v i) = 1) (hw : W w univ = 1)
    (C : ℝ) (h : ∀ E : Finset α, |(∑ i ∈ E, v i) - W w E| ≤ C) :
    (∑ i, |v i - w i|) ≤ 2*C := by
  let E := univ.filter (fun i => w i < v i)
  have hid : ∀ i, |v i - w i| + (v i - w i) =
      if w i < v i then 2 * (v i - w i) else 0 := by
    intro i
    split
    · next hp => rw [abs_of_pos (sub_pos.mpr hp), two_mul]
    · next hp => rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hp)), neg_add_cancel]
  have heq : (∑ i, |v i - w i|) + ∑ i, (v i - w i) =
      2 * ((∑ i ∈ E, v i) - W w E) := by
    rw [← sum_add_distrib]
    simp_rw [hid]
    rw [← sum_filter, ← mul_sum, sum_sub_distrib]
    rfl
  unfold W at hw
  rw [sum_sub_distrib, hv, hw, sub_self, add_zero] at heq
  rw [heq]
  exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (h E)) (by norm_num)

private theorem absolute_limit (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (s : Bool) (q : ℝ) (hq : 0 < q) (hq1 : q < 1) : distance s w q ≤ 2 := by
  obtain ⟨hpos, hone⟩ := power_vector w hw h1 s q hq hq1
  unfold W at h1
  calc
    _ ≤ ∑ i, (phi (V s w q) i + w i) := by
      exact sum_le_sum fun i _ => (abs_sub _ _).trans
        (by rw [abs_of_nonneg (hpos i), abs_of_nonneg (hw i)])
    _ = 2 := by rw [sum_add_distrib, hone, h1]; norm_num

/-- Uniform bound for every normalized finite vector, allowing zero weights. -/
theorem upper_both (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (s : Bool) (q δ : ℝ) (hq : 0 < q) (hq1 : q < 1) (hδ : ∀ i, w i ≤ δ) :
    distance s w q ≤ min 2 (512 * rate q δ) := by
  have hd : 0 < δ := by
    by_contra! he
    have h := sum_nonpos (s := univ) fun i _ => (hδ i).trans he
    exact not_le.mpr zero_lt_one (h1 ▸ (show W w univ ≤ 0 from h))
  have htwo := absolute_limit w hw h1 s q hq hq1
  refine le_min htwo ?_
  let μ := min q (1-q)
  let θ := Real.sqrt (δ/μ)
  have hm : 0 < μ := lt_min hq (sub_pos.mpr hq1)
  have hm' : μ ≤ 1/2 := by
    unfold μ
    rcases le_total q (1-q) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have ht : 0 < θ := Real.sqrt_pos.mpr (div_pos hd hm)
  change distance s w q ≤ 512 * min 1 θ
  rcases le_total θ (1/256) with hs | hs
  · have hd' : μ * θ^2 = δ := by
      rw [show θ^2 = δ/μ from Real.sq_sqrt (div_pos hd hm).le, mul_div_cancel₀ _ hm.ne']
    have hcap : ∀ i, w i ≤ μ * θ^2 := by rw [hd']; exact hδ
    obtain ⟨b,hb⟩ := reduce_quota s w h1 q
    have hvec := power_vector w hw h1 b μ hm (by linarith only [hm'])
    have he := signed_mass _ w hvec.2 h1 _ (upper_small w hw h1 b μ θ hm hm' ht hs hcap)
    rw [hb, min_eq_right (show θ ≤ 1 by linarith only [hs])]
    change (∑ i, |phi (V b w μ) i - w i|) ≤ _
    linarith only [he]
  · have hr : (1:ℝ)/256 ≤ min 1 θ := le_min (by norm_num) hs
    linarith only [hr, htwo]

theorem upper (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : W w univ = 1)
    (q δ : ℝ) (hq : 0 < q) (hq1 : q < 1) (hδ : ∀ i, w i ≤ δ) :
    err w q ≤ min 2 (512 * rate q δ) :=
  upper_both w hw h1 false q δ hq hq1 hδ

/-- All finite electorates at a prescribed cap. When exactMax is true,
some voter must have exactly that weight. -/
def errors (s exactMax : Bool) (q δ : ℝ) : Set ℝ :=
  {d | ∃ (β : Type) (fin : Fintype β) (dec : DecidableEq β) (w : β → ℝ),
    (∀ i, 0 ≤ w i) ∧ W w (@Finset.univ β fin) = 1 ∧ (∀ i, w i ≤ δ) ∧
    (exactMax = true → ∃ i, w i = δ) ∧ @distance β dec fin s w q = d}

/-- Uniform two-sided order at every quota and cap, also with a prescribed
maximum for caps through one quarter. -/
theorem worst_case (s exactMax : Bool) (q δ : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (hd : 0 < δ) (hmax : exactMax = true → δ ≤ 1/4) :
    rate q δ / 512 ≤ sSup (errors s exactMax q δ) ∧
    sSup (errors s exactMax q δ) ≤ min 2 (512 * rate q δ) := by
  have hu : ∀ d ∈ errors s exactMax q δ, d ≤ min 2 (512 * rate q δ) := by
    rintro _ ⟨β, fin, dec, w, hw, h1, hδ, _, rfl⟩
    exact @upper_both β dec fin w hw h1 s q δ hq hq1 hδ
  obtain ⟨m, w, hw, h1, hcap, hhit, hlo⟩ := lower_both q δ hq hq1 hd
  have hm : distance s w q ∈ errors s exactMax q δ := by
    refine ⟨Voters m, inferInstance, inferInstance, w, fun i => (hw i).le, h1,
      fun i => (hcap i).trans (min_le_left _ _), ?_, rfl⟩
    intro he
    rwa [min_eq_left (hmax he)] at hhit
  have hbound : BddAbove (errors s exactMax q δ) :=
    ⟨min 2 (512 * rate q δ), fun d hd' => hu d hd'⟩
  refine ⟨le_trans ?_ (le_csSup hbound hm), csSup_le ⟨_, hm⟩ hu⟩
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 512)).mpr
  rw [mul_comm]
  exact hlo s

end
end SSI

#print axioms SSI.strict_order_bridge
#print axioms SSI.upper_both
#print axioms SSI.upper
#print axioms SSI.worst_case
