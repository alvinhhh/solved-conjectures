import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace GateCycle

/-- The clipped quotient, with value one if the denominator vanishes. -/
def clip (a b : ℝ) : ℝ := if b ≤ 0 then 1 else min 1 (a / b)

theorem clip_nonneg {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : 0 ≤ clip a b := by
  unfold clip
  split
  · exact zero_le_one
  · rename_i h
    exact le_min zero_le_one (div_nonneg ha (le_of_not_ge h))

theorem clip_le_one (a b : ℝ) : clip a b ≤ 1 := by
  unfold clip
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem clip_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : clip a b * b = min b a := by
  rcases hb.eq_or_lt with h | h
  · subst b
    rw [mul_zero, min_eq_left ha]
  · rw [clip, ite_eq_right (not_le.mpr h), min_mul_of_nonneg _ _ hb, one_mul,
      div_mul_cancel₀ _ h.ne']

theorem le_clip {a b c : ℝ} (hc : c ≤ 1) (h : c * b ≤ a) : c ≤ clip a b := by
  unfold clip
  split
  · exact hc
  · rename_i hpos
    exact le_min hc ((le_div_iff₀ (lt_of_not_ge hpos)).mpr h)

theorem clip_mono {a a' b b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ a') (h2 : b' ≤ b) : clip a b ≤ clip a' b' := by
  apply le_clip (clip_le_one _ _)
  calc
    clip a b * b' ≤ clip a b * b := mul_le_mul_of_nonneg_left h2 (clip_nonneg ha _)
    _ = min b a := clip_mul ha hb
    _ ≤ a' := (min_le_right _ _).trans h1

/-- A bounded primitive with linear behavior near zero. -/
def potential (n y : ℝ) : ℝ := n * y / max 1 (n * y) + Real.log (max 1 (n * y))

theorem potential_nonneg {n y : ℝ} (hn : 0 ≤ n) (hy : 0 ≤ y) :
    0 ≤ potential n y :=
  add_nonneg (div_nonneg (mul_nonneg hn hy) (le_trans zero_le_one (le_max_left _ _)))
    (Real.log_nonneg (le_max_left _ _))

theorem potential_le {n y : ℝ} (hn : 1 ≤ n) (hy : y ≤ 1) :
    potential n y ≤ 1 + Real.log n := by
  have hp : 0 < max 1 (n * y) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply add_le_add
  · exact (div_le_iff₀ hp).mpr (by rw [one_mul]; exact le_max_right _ _)
  · apply Real.log_le_log hp
    exact max_le hn (mul_le_of_le_one_right (zero_le_one.trans hn) hy)

theorem potential_step {n y u : ℝ} (hn : 0 ≤ n) (hu : u ≤ y) :
    n / max 1 (n * y) * (y - u) ≤ potential n y - potential n u := by
  let v := max 1 (n * y)
  let w := max 1 (n * u)
  have hv : 0 < v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 : w ≤ v := max_le_max le_rfl (mul_le_mul_of_nonneg_left hu hn)
  have h2 : n * u / w ≤ 1 :=
    (div_le_iff₀ hw).mpr (by rw [one_mul]; exact le_max_right _ _)
  have h3 : w / v ≤ 1 := (div_le_iff₀ hv).mpr (by simpa only [one_mul] using h1)
  have h4 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr h3)
  rw [one_mul, mul_sub, mul_one, show n * u / w * (w / v) = n * u / v by
    field_simp] at h4
  have h5 := Real.log_le_sub_one_of_pos (div_pos hw hv)
  rw [Real.log_div hw.ne' hv.ne'] at h5
  change n / v * (y - u) ≤ n * y / v + Real.log v - (n * u / w + Real.log w)
  rw [show n / v * (y - u) = n * y / v - n * u / v by ring]
  linarith only [h4, h5]

end GateCycle

namespace GateCycle

/-- Record the largest earlier post-step weighted residual. -/
def record (R b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t+1 => max (record R b t) (b t * R (t+1))

theorem record_nonneg (R b : ℕ → ℝ) (t : ℕ) : 0 ≤ record R b t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact ih.trans (le_max_left _ _)

theorem record_le {R b : ℕ → ℝ} {C : ℝ} {t : ℕ} (hC : 0 ≤ C)
    (h : ∀ f < t, b f * R (f+1) ≤ C) : record R b t ≤ C := by
  induction t with
  | zero => exact hC
  | succ t ih =>
    exact max_le (ih fun f hf => h f (Nat.lt_succ_of_lt hf)) (h t (Nat.lt_succ_self t))

theorem record_bound {R b : ℕ → ℝ} {n D : ℝ} {t : ℕ}
    (hD : 0 < D) (hR : 0 ≤ R t) (hr : R t ≤ n * D)
    (hb : ∀ f < t, b f ≤ 1)
    (hx : ∀ f < t, b f * (R (f+1) - R t) ≤ n * (n - 1) * D) :
    record R b t ≤ n^2 * D := by
  apply record_le (by positivity)
  intro f hf
  calc
    b f * R (f+1) = b f * (R (f+1) - R t) + b f * R t := by ring
    _ ≤ n * (n - 1) * D + n * D :=
      add_le_add (hx f hf) ((mul_le_of_le_one_left hR (hb f hf)).trans hr)
    _ = n^2 * D := by ring

/-- Accounting at the start of a step, using clipped ratios in both directions. -/
def budget (n R H : ℝ) := n * (1 - clip H R + potential n (clip R H))

theorem budget_nonneg {n R H : ℝ} (hn : 0 ≤ n) (hR : 0 ≤ R) :
    0 ≤ budget n R H :=
  mul_nonneg hn (add_nonneg (sub_nonneg.mpr (clip_le_one _ _))
    (potential_nonneg hn (clip_nonneg hR _)))

theorem budget_le {n R H : ℝ} (hn : 1 ≤ n) (hH : 0 ≤ H) :
    budget n R H ≤ n * (2 + Real.log n) := by
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hn)
  linarith only [clip_nonneg hH R, potential_le hn (clip_le_one R H)]

theorem budget_step {n R S H J b D : ℝ} (hn : 0 ≤ n) (hD : 0 < D)
    (hS : 0 ≤ S) (hH : 0 ≤ H) (hR : S ≤ R) (hJ : H ≤ J)
    (hb : b ≤ 1) (hnew : b * S ≤ J) (hr : R ≤ n * D) (hh : H ≤ n^2 * D) :
    b * (R - S) / D ≤ budget n R H - budget n S J := by
  have hr0 := hS.trans hR
  have hj0 := hH.trans hJ
  have hz := clip_mono hH hr0 hJ hR
  have hy := clip_mono hS hj0 hR hJ
  have hz0 : clip H R * R = clip R H * H := by
    rw [clip_mul hH hr0, clip_mul hr0 hH, min_comm]
  have hz1 : clip J S * S = clip S J * J := by
    rw [clip_mul hj0 hS, clip_mul hS hj0, min_comm]
  have hm : b * (R - S) ≤ R * (clip J S - clip H R) + H * (clip R H - clip S J) := by
    have h1 := mul_le_mul_of_nonneg_right (le_clip hb hnew) (sub_nonneg.mpr hR)
    have h2 := mul_le_mul_of_nonneg_left hJ (clip_nonneg hS J)
    linarith only [h1, h2, hz0, hz1]
  have hh' : H * max 1 (n * clip R H) ≤ n * D * n := by
    rw [mul_max_of_nonneg _ _ hH, mul_one]
    apply max_le
    · linarith only [hh]
    · calc
        H * (n * clip R H) = clip R H * H * n := by ring
        _ ≤ n * D * n := mul_le_mul_of_nonneg_right
          (by rw [clip_mul hr0 hH]; exact (min_le_right _ _).trans hr) hn
  have hv : 0 < max 1 (n * clip R H) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hweight : H ≤ n * D * (n / max 1 (n * clip R H)) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hv).mpr hh'
  have hcost : H * (clip R H - clip S J) ≤
      n * D * (potential n (clip R H) - potential n (clip S J)) := by
    refine (mul_le_mul_of_nonneg_right hweight (sub_nonneg.mpr hy)).trans ?_
    rw [mul_assoc (n * D)]
    exact mul_le_mul_of_nonneg_left (potential_step hn hy) (mul_nonneg hn hD.le)
  apply (div_le_iff₀ hD).mpr
  refine hm.trans ((add_le_add (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hz)) hcost).trans ?_)
  unfold budget
  exact le_of_eq (by ring)

theorem scalar_bound {n : ℝ} {T : ℕ} {R b D : ℕ → ℝ}
    (hn : 1 ≤ n) (hR : ∀ t ≤ T, 0 ≤ R t)
    (hstep : ∀ t < T, R (t+1) ≤ R t) (hb : ∀ t < T, b t ≤ 1)
    (hD : ∀ t < T, 0 < D t) (hr : ∀ t < T, R t ≤ n * D t)
    (hx : ∀ t < T, ∀ f < t, b f * (R (f+1) - R t) ≤ n * (n-1) * D t) :
    ∑ t ∈ Finset.range T, b t * (R t - R (t+1)) / D t ≤ n * (2 + Real.log n) := by
  let B := fun t => budget n (R t) (record R b t)
  have hn0 := zero_le_one.trans hn
  have H : ∀ t < T, b t * (R t - R (t+1)) / D t ≤ B t - B (t+1) := by
    intro t ht
    have hbound := record_bound (hD t ht) (hR t ht.le) (hr t ht)
      (fun f hf => hb f (hf.trans ht)) (hx t ht)
    exact budget_step hn0 (hD t ht) (hR (t+1) ht) (record_nonneg R b t)
      (hstep t ht) (le_max_left _ _) (hb t ht) (le_max_right _ _) (hr t ht) hbound
  have hsum : ∀ k ≤ T, ∑ t ∈ Finset.range k, b t * (R t - R (t+1)) / D t ≤ B 0 - B k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (add_le_add (ih (Nat.le_of_succ_le hk)) (H k hk)).trans (le_of_eq (by ring))
  exact (hsum T le_rfl).trans ((sub_le_self _ (budget_nonneg hn0 (hR T le_rfl))).trans
    (budget_le hn (record_nonneg R b 0)))

end GateCycle

namespace GateCycle

/-- Deterministic actions, a sequence of values, and the cycles charged at each step. -/
structure Trace (I A : Type) where
  src : A → I
  dst : A → I
  reward : A → ℝ
  disc : A → ℝ
  value : ℕ → I → ℝ
  delta : ℕ → ℝ
  cycles : ℕ → Finset A

namespace Trace

variable {I A : Type} (x : Trace I A)

def gain (t : ℕ) (a : A) : ℝ :=
  x.reward a + x.disc a * x.value t (x.dst a) - x.value t (x.src a)

def mass (t : ℕ) : ℝ := ∑ a ∈ x.cycles t, x.gain t a

/-- Cycles may be recorded as their disjoint union. The balance condition is its
source/successor permutation identity. Only inequalities at actual steps are imposed. -/
structure Valid (T : ℕ) : Prop where
  discount : ∀ a, x.disc a ≤ 1
  mono : ∀ i j : ℕ, i ≤ j → j ≤ T → ∀ s, x.value i s ≤ x.value j s
  positive : ∀ t < T, 0 < x.delta t
  ceiling : ∀ t < T, ∀ a, x.gain t a ≤ x.delta t
  selected : ∀ t < T, ∀ a ∈ x.cycles t, x.gain (t+1) a = 0
  balance : ∀ t < T, ∀ f : I → ℝ,
    ∑ a ∈ x.cycles t, f (x.src a) = ∑ a ∈ x.cycles t, f (x.dst a)
  unique : ∀ t < T, Set.InjOn x.dst ↑(x.cycles t)

variable {x} {T t u : ℕ}

theorem cycle_identity (h : x.Valid T) (hu : u < T) (t : ℕ) :
    (∑ a ∈ x.cycles u, x.gain t a) =
      ∑ a ∈ x.cycles u, (1 - x.disc a) * (x.value (u+1) (x.dst a) - x.value t (x.dst a)) := by
  let g := fun s => x.value (u+1) s - x.value t s
  calc
    _ = ∑ a ∈ x.cycles u, (g (x.src a) -
        x.disc a * g (x.dst a)) := by
      apply Finset.sum_congr rfl
      intro a ha
      have he := h.selected u hu a ha
      unfold gain at he ⊢
      dsimp only [g]
      linarith only [he]
    _ = _ := by
      rw [Finset.sum_sub_distrib, h.balance u hu g, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      dsimp only [g]
      ring

variable [Fintype I]

theorem cycles_card (h : x.Valid T) (hu : u < T) :
    ((x.cycles u).card : ℝ) ≤ (Fintype.card I : ℝ) := by
  have hc : (x.cycles u).card ≤ (Finset.univ : Finset I).card :=
    Finset.card_le_card_of_injOn x.dst (fun _ _ => Finset.mem_univ _) (h.unique u hu)
  rw [Finset.card_univ] at hc
  exact Nat.cast_le.mpr hc

theorem cycle_ceiling (h : x.Valid T) (ht : t < T) (hu : u < T) :
    (∑ a ∈ x.cycles u, x.gain t a) ≤ (Fintype.card I : ℝ) * x.delta t := by
  calc
    _ ≤ ∑ _a ∈ x.cycles u, x.delta t := Finset.sum_le_sum fun a _ => h.ceiling t ht a
    _ = ((x.cycles u).card : ℝ) * x.delta t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (cycles_card h hu) (h.positive t ht).le

omit [Fintype I] in
theorem cycle_nonneg (h : x.Valid T) (hu : u < T) (htu : t ≤ u+1) :
    0 ≤ ∑ a ∈ x.cycles u, x.gain t a := by
  rw [cycle_identity h hu]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (sub_nonneg.mpr (h.discount a))
    (sub_nonneg.mpr (h.mono t (u+1) htu hu (x.dst a)))

theorem future_action (h : x.Valid T) (ht : t < T) (hu : u < T) (htu : t ≤ u+1)
    {a : A} (ha : a ∈ x.cycles u) :
    x.delta t - x.gain t a ≤ (Fintype.card I : ℝ) * x.delta t := by
  calc
    _ ≤ ∑ b ∈ x.cycles u, (x.delta t - x.gain t b) :=
      Finset.single_le_sum (f := fun b => x.delta t - x.gain t b)
        (fun b _ => sub_nonneg.mpr (h.ceiling t ht b)) ha
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      exact (sub_le_self _ (cycle_nonneg h hu htu)).trans
        (mul_le_mul_of_nonneg_right (cycles_card h hu) (h.positive t ht).le)

theorem future_weight (h : x.Valid T) (ht : t < T) (hu : u < T) (htu : t ≤ u+1)
    {a : A} (ha : a ∈ x.cycles u) :
    (1 - x.disc a) * (x.value (u+1) (x.dst a) - x.value t (x.dst a)) ≤
      (Fintype.card I : ℝ) * x.delta t := by
  have htot := cycle_ceiling h ht hu
  rw [cycle_identity h hu] at htot
  exact le_trans (Finset.single_le_sum (f := fun b =>
    (1 - x.disc b) * (x.value (u+1) (x.dst b) - x.value t (x.dst b)))
    (fun b _ => mul_nonneg (sub_nonneg.mpr (h.discount b))
      (sub_nonneg.mpr (h.mono t (u+1) htu hu (x.dst b)))) ha) htot

end Trace
end GateCycle

namespace GateCycle.Trace

variable {I A : Type} {x : Trace I A} {T p q f t : ℕ}

/-- An action in a block occurs on a charged cycle at or beyond its right endpoint. -/
def Retained (x : Trace I A) (T p q : ℕ) : Prop :=
  ∀ t : ℕ, p ≤ t → t < q → ∀ a ∈ x.cycles t, ∃ u : ℕ, q ≤ u+1 ∧ u < T ∧ a ∈ x.cycles u

variable [DecidableEq I]

/-- Discount deficit on the unique cycle action entering a state, zero off the cycles. -/
def weight (x : Trace I A) (t : ℕ) (s : I) : ℝ :=
  ∑ a ∈ x.cycles t, if x.dst a = s then 1 - x.disc a else 0

theorem weight_nonneg (h : x.Valid T) (t : ℕ) (s : I) : 0 ≤ x.weight t s := by
  apply Finset.sum_nonneg
  intro a _
  split
  · exact sub_nonneg.mpr (h.discount a)
  · exact le_rfl

theorem weight_cases (h : x.Valid T) (ht : t < T) (s : I) :
    x.weight t s = 0 ∨ ∃ a ∈ x.cycles t, x.dst a = s ∧ x.weight t s = 1 - x.disc a := by
  by_cases he : ∃ a ∈ x.cycles t, x.dst a = s
  · obtain ⟨a, ha, rfl⟩ := he
    right
    refine ⟨a, ha, rfl, ?_⟩
    unfold weight
    rw [Finset.sum_eq_single_of_mem a ha, ite_eq_left rfl]
    intro b hb hba
    exact ite_eq_right (fun hd => hba (h.unique t ht hb ha hd))
  · left
    exact Finset.sum_eq_zero fun a ha =>
      ite_eq_right (fun hd => he ⟨a, ha, hd⟩)

variable [Fintype I]

theorem mass_weight (h : x.Valid T) (ht : t < T) :
    x.mass t = ∑ s, x.weight t s * (x.value (t+1) s - x.value t s) := by
  rw [mass, cycle_identity h ht]
  simp only [weight, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp

theorem weight_ahead (h : x.Valid T) (hq : q ≤ T) (hc : x.Retained T p q)
    (hpf : p ≤ f) (hf : f < q) (ht : t < q) (s : I) :
    x.weight f s * (x.value q s - x.value t s) ≤ (Fintype.card I : ℝ) * x.delta t := by
  have htt := ht.trans_le hq
  rcases weight_cases h (hf.trans_le hq) s with hw | ⟨a, ha, rfl, hw⟩
  · rw [hw, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (h.positive t htt).le
  · obtain ⟨u, hqu, hu, hau⟩ := hc f hpf hf a ha
    rw [hw]
    exact (mul_le_mul_of_nonneg_left
      (sub_le_sub (h.mono q (u+1) hqu hu (x.dst a)) (le_refl (x.value t (x.dst a))))
      (sub_nonneg.mpr (h.discount a))).trans
      (future_weight h htt hu (ht.le.trans hqu) hau)

theorem weight_behind (h : x.Valid T) (hq : q ≤ T) (hc : x.Retained T p q)
    (hpf : p ≤ f) (hft : f < t) (ht : t < q) (s : I) :
    x.weight f s * (x.value t s - x.value (f+1) s) ≤
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) - 1) * x.delta t := by
  have hf := hft.trans ht
  have htt := ht.trans_le hq
  have hfT := hf.trans_le hq
  let n : ℝ := Fintype.card I
  have hn : 1 ≤ n := by
    have hp : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨s⟩
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hp
  have hcap : -(∑ a ∈ x.cycles f, x.gain t a) ≤ n * (n-1) * x.delta t := by
    have h1 : (∑ a ∈ x.cycles f, -x.gain t a) ≤
        ∑ _a ∈ x.cycles f, (n-1) * x.delta t := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨u, hqu, hu, hau⟩ := hc f hpf hf a ha
      have he : x.delta t - x.gain t a ≤ n * x.delta t :=
        future_action h htt hu (ht.le.trans hqu) hau
      linarith only [he]
    rw [Finset.sum_neg_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_right (cycles_card h hfT)
      (mul_nonneg (sub_nonneg.mpr hn) (h.positive t htt).le))
  refine le_trans ?_ hcap
  rw [cycle_identity h hfT, ← Finset.sum_neg_distrib]
  have he : ∀ b : A, 0 ≤ -((1 - x.disc b) * (x.value (f+1) (x.dst b) - x.value t (x.dst b))) := by
    intro b
    rw [← mul_neg, neg_sub]
    exact mul_nonneg (sub_nonneg.mpr (h.discount b))
      (sub_nonneg.mpr (h.mono (f+1) t hft htt.le (x.dst b)))
  rcases weight_cases h hfT s with hw | ⟨a, ha, rfl, hw⟩
  · rw [hw, zero_mul]
    exact Finset.sum_nonneg fun b _ => he b
  · rw [hw, ← neg_sub (x.value (f+1) (x.dst a)) (x.value t (x.dst a)), mul_neg]
    exact Finset.single_le_sum (f := fun b =>
      -((1 - x.disc b) * (x.value (f+1) (x.dst b) - x.value t (x.dst b)))) (fun b _ => he b) ha

end GateCycle.Trace

namespace GateCycle.Trace

variable {I A : Type} [DecidableEq I] [Fintype I]
variable {x : Trace I A} {T p q : ℕ}

theorem state_block (h : x.Valid T) (hp : p < q) (hq : q ≤ T)
    (hc : x.Retained T p q) (s : I) :
    ∑ t ∈ Finset.Ico p q, x.weight t s * (x.value (t+1) s - x.value t s) / x.delta t ≤
      (Fintype.card I : ℝ) * (2 + Real.log (Fintype.card I)) := by
  let n : ℝ := Fintype.card I
  have hn : 1 ≤ n := by
    have hcard : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨s⟩
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hcard
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Ico p q) (fun t => x.weight t s)
    ⟨p, Finset.mem_Ico.mpr ⟨le_rfl, hp⟩⟩
  obtain ⟨hpm, hmq⟩ := Finset.mem_Ico.mp hm
  let M := x.weight m s
  have hM : 0 ≤ M := weight_nonneg h m s
  let R := fun j => M * (x.value q s - x.value (p+j) s)
  let b := fun j => clip (x.weight (p+j) s) M
  let D := fun j => x.delta (p+j)
  have hj : ∀ j < q - p, p+j < q := by omega
  have hR : ∀ j ≤ q - p, 0 ≤ R j := by
    intro j hle
    exact mul_nonneg hM (sub_nonneg.mpr (h.mono (p+j) q (by omega) hq s))
  have hstep : ∀ j < q - p, R (j+1) ≤ R j := by
    intro j hlt
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
      (h.mono (p+j) (p+(j+1)) (by omega) (by omega) s)) hM
  have heq : ∀ j < q - p, b j * M = x.weight (p+j) s := by
    intro j hlt
    exact (clip_mul (weight_nonneg h (p+j) s) hM).trans
      (min_eq_right (hmax (p+j) (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, hj j hlt⟩)))
  have hD : ∀ j < q - p, 0 < D j := fun j jlt => h.positive _ ((hj j jlt).trans_le hq)
  have hr : ∀ j < q - p, R j ≤ n * D j :=
    fun j jlt => weight_ahead h hq hc hpm hmq (hj j jlt) s
  have hcross : ∀ j < q - p, ∀ i < j,
      b i * (R (i+1) - R j) ≤ n * (n-1) * D j := by
    intro j hjq i hij
    have hprior := weight_behind h hq hc (Nat.le_add_right p i)
      (Nat.add_lt_add_left hij p) (hj j hjq) s
    refine le_trans (le_of_eq ?_) hprior
    rw [← heq i (hij.trans hjq)]
    dsimp only [R]
    rw [Nat.add_assoc p i 1]
    ring
  have htotal := scalar_bound hn hR hstep (fun j _ => clip_le_one (x.weight (p+j) s) M) hD hr hcross
  rw [Finset.sum_Ico_eq_sum_range]
  refine le_trans (le_of_eq ?_) htotal
  apply Finset.sum_congr rfl
  intro j hjq
  change x.weight (p+j) s * (x.value (p+j+1) s - x.value (p+j) s) / D j =
    b j * (R j - R (j+1)) / D j
  rw [← heq j (Finset.mem_range.mp hjq), Nat.add_assoc p j 1]
  dsimp only [R]
  ring

theorem block_bound (h : x.Valid T) (hp : p < q) (hq : q ≤ T)
    (hc : x.Retained T p q) :
    ∑ t ∈ Finset.Ico p q, x.mass t / x.delta t ≤
      (Fintype.card I : ℝ)^2 * (2 + Real.log (Fintype.card I)) := by
  let n : ℝ := Fintype.card I
  calc
    _ = ∑ t ∈ Finset.Ico p q, ∑ s,
        x.weight t s * (x.value (t+1) s - x.value t s) / x.delta t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [mass_weight h ((Finset.mem_Ico.mp ht).2.trans_le hq)]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = ∑ s, ∑ t ∈ Finset.Ico p q,
        x.weight t s * (x.value (t+1) s - x.value t s) / x.delta t := Finset.sum_comm
    _ ≤ ∑ _s : I, n * (2 + Real.log n) :=
      Finset.sum_le_sum fun s _ => state_block h hp hq hc s
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      dsimp only [n]
      ring

end GateCycle.Trace

namespace GateCycle

private def active {A : Type} [DecidableEq A] (C : ℕ → Finset A) (T p : ℕ) : Finset A :=
  (Finset.Ico p T).biUnion C

private theorem cut {A : Type} [DecidableEq A] (C : ℕ → Finset A)
    {T p : ℕ} (hp : p < T) :
    ∃ q : ℕ, p < q ∧ q ≤ T ∧
      (∀ t : ℕ, p ≤ t → t < q → ∀ a ∈ C t, ∃ u : ℕ, q ≤ u+1 ∧ u < T ∧ a ∈ C u) ∧
      (q < T → (active C T q).card < (active C T p).card) := by
  let good := (Finset.Ico p T).filter fun r => active C T p ⊆ active C T r
  have hne : good.Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hp⟩, fun _ ha => ha⟩⟩
  let r := good.max' hne
  have hr : r ∈ good := good.max'_mem hne
  obtain ⟨hrI, hinc⟩ := Finset.mem_filter.mp hr
  obtain ⟨hpr, hrT⟩ := Finset.mem_Ico.mp hrI
  have hpq : p < r + 1 := Nat.lt_succ_of_le hpr
  have hqT : r + 1 ≤ T := Nat.succ_le_of_lt hrT
  refine ⟨r + 1, hpq, hqT, ?_, ?_⟩
  · intro t hpt htq a hat
    have ha : a ∈ active C T p :=
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ico.mpr ⟨hpt, htq.trans_le hqT⟩, hat⟩
    obtain ⟨u, hu, hau⟩ := Finset.mem_biUnion.mp (hinc ha)
    obtain ⟨hru, huT⟩ := Finset.mem_Ico.mp hu
    exact ⟨u, Nat.succ_le_succ hru, huT, hau⟩
  · intro hlt
    apply Finset.card_lt_card
    constructor
    · intro a ha
      obtain ⟨t, ht, hat⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨hqt, htT⟩ := Finset.mem_Ico.mp ht
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ico.mpr ⟨hpq.le.trans hqt, htT⟩, hat⟩
    · intro hback
      have hmem : r + 1 ∈ good :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpq.le, hlt⟩, hback⟩
      exact Nat.not_succ_le_self r (Finset.le_max' good (r + 1) hmem)

theorem partition_bound {A : Type} [Fintype A] [DecidableEq A] {T : ℕ}
    (C : ℕ → Finset A) (f : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hblock : ∀ p q : ℕ, p < q → q ≤ T →
      (∀ t : ℕ, p ≤ t → t < q → ∀ a ∈ C t, ∃ u : ℕ, q ≤ u+1 ∧ u < T ∧ a ∈ C u) →
      (∑ t ∈ Finset.Ico p q, f t) ≤ B) :
    (∑ t ∈ Finset.range T, f t) ≤ ((Fintype.card A : ℝ) + 1) * B := by
  have aux : ∀ k p : ℕ, p ≤ T → (active C T p).card ≤ k →
      (∑ t ∈ Finset.Ico p T, f t) ≤ ((k : ℝ) + 1) * B := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hp hk
      have hbudget : B ≤ ((k : ℝ) + 1) * B := by
        rw [add_mul, one_mul]
        exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k) hB)
      rcases lt_or_eq_of_le hp with hlt | heq
      · obtain ⟨q, hpq, hqT, hcover, hdrop⟩ := cut C hlt
        have hfirst := hblock p q hpq hqT hcover
        rcases lt_or_eq_of_le hqT with hq | heq
        · let m := (active C T q).card
          have hm : m < k := (hdrop hq).trans_le hk
          have hrest := ih m hm q hqT le_rfl
          have hcast : (m : ℝ) + 1 ≤ k := by
            rw [← Nat.cast_succ]
            exact Nat.cast_le.mpr (Nat.succ_le_of_lt hm)
          calc
            (∑ t ∈ Finset.Ico p T, f t) =
                (∑ t ∈ Finset.Ico p q, f t) + ∑ t ∈ Finset.Ico q T, f t :=
              (Finset.sum_Ico_consecutive f hpq.le hqT).symm
            _ ≤ B + (k : ℝ) * B :=
              add_le_add hfirst (hrest.trans (mul_le_mul_of_nonneg_right hcast hB))
            _ = ((k : ℝ) + 1) * B := by rw [add_mul, one_mul, add_comm]
        · subst q
          exact hfirst.trans hbudget
      · subst p
        simpa using hB.trans hbudget
  have hzero : Finset.Ico 0 T = Finset.range T := by
    ext t
    simp
  rw [← hzero]
  exact aux (Fintype.card A) 0 (Nat.zero_le T) (Finset.card_le_univ _)

end GateCycle

namespace GateCycle.Trace

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty I]
variable {x : Trace I A} {T : ℕ}

/-- The sum of the normalized masses of the recorded cycles is bounded
without any lower bound on the mass of a single iteration. -/
theorem total_cycle_gain (h : x.Valid T) :
    (∑ t ∈ Finset.range T, x.mass t / x.delta t) ≤
      ((Fintype.card A : ℝ) + 1) * ((Fintype.card I : ℝ)^2 *
        (2 + Real.log (Fintype.card I))) := by
  classical
  have hn : (1 : ℝ) ≤ Fintype.card I := by
    have hcard : 1 ≤ Fintype.card I := Fintype.card_pos
    simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hcard
  apply partition_bound (T := T) x.cycles (fun t => x.mass t / x.delta t)
  · exact mul_nonneg (sq_nonneg _) (add_nonneg (by norm_num) (Real.log_nonneg hn))
  · intro p q hp hq hc
    exact block_bound h hp hq hc

/-- Iterations recording at least one cycle, counted once each. -/
def events (x : Trace I A) (T : ℕ) := (Finset.range T).filter (fun t => (x.cycles t).Nonempty)

/-- The aggregate gate controls the number of steps on which cycles are charged. -/
theorem cycle_events (h : x.Valid T) {θ : ℝ} (hθ : 0 < θ)
    (gate : ∀ t < T, (x.cycles t).Nonempty → θ * x.delta t ≤ x.mass t) :
    ((x.events T).card : ℝ) ≤ ((Fintype.card A : ℝ) + 1) *
      ((Fintype.card I : ℝ)^2 * (2 + Real.log (Fintype.card I))) / θ := by
  apply (le_div_iff₀ hθ).mpr
  calc
    _ = ∑ _t ∈ x.events T, θ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ x.events T, x.mass t / x.delta t := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨htT, he⟩ := Finset.mem_filter.mp ht
      have hlt := Finset.mem_range.mp htT
      exact (le_div_iff₀ (h.positive t hlt)).mpr (gate t hlt he)
    _ ≤ ∑ t ∈ Finset.range T, x.mass t / x.delta t := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro t ht _
      have hlt := Finset.mem_range.mp ht
      exact div_nonneg (cycle_nonneg h hlt (Nat.le_succ t)) (h.positive t hlt).le
    _ ≤ _ := total_cycle_gain h

end GateCycle.Trace

end

#print axioms GateCycle.clip
#print axioms GateCycle.clip_nonneg
#print axioms GateCycle.clip_le_one
#print axioms GateCycle.clip_mul
#print axioms GateCycle.le_clip
#print axioms GateCycle.clip_mono
#print axioms GateCycle.potential
#print axioms GateCycle.potential_nonneg
#print axioms GateCycle.potential_le
#print axioms GateCycle.potential_step
#print axioms GateCycle.record
#print axioms GateCycle.record_nonneg
#print axioms GateCycle.record_le
#print axioms GateCycle.record_bound
#print axioms GateCycle.budget
#print axioms GateCycle.budget_nonneg
#print axioms GateCycle.budget_le
#print axioms GateCycle.budget_step
#print axioms GateCycle.scalar_bound
#print axioms GateCycle.Trace
#print axioms GateCycle.Trace.gain
#print axioms GateCycle.Trace.mass
#print axioms GateCycle.Trace.Valid
#print axioms GateCycle.Trace.cycle_identity
#print axioms GateCycle.Trace.cycles_card
#print axioms GateCycle.Trace.cycle_ceiling
#print axioms GateCycle.Trace.cycle_nonneg
#print axioms GateCycle.Trace.future_action
#print axioms GateCycle.Trace.future_weight
#print axioms GateCycle.Trace.Retained
#print axioms GateCycle.Trace.weight
#print axioms GateCycle.Trace.weight_nonneg
#print axioms GateCycle.Trace.weight_cases
#print axioms GateCycle.Trace.mass_weight
#print axioms GateCycle.Trace.weight_ahead
#print axioms GateCycle.Trace.weight_behind
#print axioms GateCycle.Trace.state_block
#print axioms GateCycle.Trace.block_bound
#print axioms GateCycle.partition_bound
#print axioms GateCycle.Trace.total_cycle_gain
#print axioms GateCycle.Trace.events
#print axioms GateCycle.Trace.cycle_events
