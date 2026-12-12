import Extragradient
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Lattice

/-! Smooth price and funding variables for the capped public-goods problem. -/
noncomputable section
namespace Funding

variable {I J : Type}

structure Data (v : I → J → ℝ) (B : I → ℝ) (c : J → ℝ) : Prop where
  budget : ∀ i, 0 < B i
  cap : ∀ j, 0 < c j
  scaled : ∀ i j, v i j = 0 ∨ 1 < v i j
  supported : ∀ j, ∃ i, 0 < v i j

def score (v : I → J → ℝ) (z : I ⊕ J → ℝ) (i : I) (j : J) :=
  v i j * Real.exp (-z (.inl i))

variable [Fintype I] [Fintype J]

def total (v : I → J → ℝ) (z : I ⊕ J → ℝ) (j : J) := ∑ i, score v z i j

def price (v : I → J → ℝ) (z : I ⊕ J → ℝ) (i : I) (j : J) :=
  score v z i j / total v z j

def spend (v : I → J → ℝ) (z : I ⊕ J → ℝ) (i : I) :=
  ∑ j, price v z i j * z (.inr j)

def upper (v : I → J → ℝ) (B : I → ℝ) (c : J → ℝ) : I ⊕ J → ℝ :=
  Sum.elim (fun i => 1 + (∑ j, v i j * c j) / B i) c

def field (v : I → J → ℝ) (B : I → ℝ) (z : I ⊕ J → ℝ) : I ⊕ J → ℝ :=
  Sum.elim (fun i => B i - spend v z i) (fun j => -Real.log (total v z j))

def constant (I : Type) [Fintype I] (c : J → ℝ) : ℝ :=
  (Fintype.card (I ⊕ J) : ℝ) * (1 + ∑ j, (1 + 2 * c j)) ^ 2

variable {v : I → J → ℝ} {B : I → ℝ} {c : J → ℝ}

omit [Fintype I] [Fintype J] in
theorem Data.nonneg (h : Data v B c) (i : I) (j : J) : 0 ≤ v i j := by
  rcases h.scaled i j with e | e
  · exact e.ge
  · exact (zero_lt_one.trans e).le

omit [Fintype I] [Fintype J] in
theorem Data.score_nonneg (h : Data v B c) (z : I ⊕ J → ℝ) (i : I) (j : J) :
    0 ≤ score v z i j := mul_nonneg (h.nonneg i j) (Real.exp_pos _).le

omit [Fintype J] in
theorem Data.total_pos (h : Data v B c) (z : I ⊕ J → ℝ) (j : J) : 0 < total v z j := by
  obtain ⟨i, hi⟩ := h.supported j
  exact Finset.sum_pos' (fun k _ => h.score_nonneg z k j)
    ⟨i, Finset.mem_univ i, mul_pos hi (Real.exp_pos _)⟩

omit [Fintype J] in
theorem Data.price_nonneg (h : Data v B c) (z : I ⊕ J → ℝ) (i : I) (j : J) :
    0 ≤ price v z i j := div_nonneg (h.score_nonneg z i j) (h.total_pos z j).le

omit [Fintype J] in
theorem Data.sum_price (h : Data v B c) (z : I ⊕ J → ℝ) (j : J) :
    ∑ i, price v z i j = 1 := by
  simp only [price, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (h.total_pos z j).ne'

omit [Fintype J] in
theorem Data.price_le (h : Data v B c) (z : I ⊕ J → ℝ) (i : I) (j : J) :
    price v z i j ≤ 1 := by
  rw [← h.sum_price z j]
  exact Finset.single_le_sum (f := fun k => price v z k j)
    (fun k _ => h.price_nonneg z k j) (Finset.mem_univ i)

omit [Fintype I] in
theorem Data.upper_nonneg (h : Data v B c) : 0 ≤ upper v B c := by
  intro k
  cases k with
  | inl i =>
    exact add_nonneg zero_le_one (div_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (h.nonneg i j) (h.cap j).le) (h.budget i).le)
  | inr j => exact (h.cap j).le

end Funding
end

/-! Monotonicity and a squared Lipschitz bound for the funding field. -/
noncomputable section
namespace Funding

variable {I J : Type} [Fintype I] [Fintype J]
variable {v : I → J → ℝ} {B : I → ℝ} {c : J → ℝ}

private theorem log_price_diff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p * (Real.log p - Real.log q) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at h'
  linarith

omit [Fintype J] in
private theorem Data.price_diff (h : Data v B c) (z w : I ⊕ J → ℝ) (i : I) (j : J) :
    price v z i j - price v w i j ≤ price v z i j *
      ((Real.log (total v w j) - Real.log (total v z j)) - (z (.inl i) - w (.inl i))) := by
  rcases (h.nonneg i j).eq_or_lt with hv | hv
  · simp [price, score, ← hv]
  have hs (u : I ⊕ J → ℝ) : 0 < score v u i j := mul_pos hv (Real.exp_pos _)
  have hp (u : I ⊕ J → ℝ) : 0 < price v u i j := div_pos (hs u) (h.total_pos u j)
  refine (log_price_diff (hp z) (hp w)).trans_eq ?_
  congr 1
  rw [price, price, Real.log_div (hs z).ne' (h.total_pos z j).ne',
    Real.log_div (hs w).ne' (h.total_pos w j).ne', score, score,
    Real.log_mul hv.ne' (Real.exp_pos _).ne', Real.log_mul hv.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  ring

omit [Fintype J] in
theorem Data.column_le (h : Data v B c) (z w : I ⊕ J → ℝ) (j : J) :
    ∑ i, price v z i j * (z (.inl i) - w (.inl i)) ≤
      Real.log (total v w j) - Real.log (total v z j) := by
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.price_diff z w i j)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h.sum_price, one_mul] at hl
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

private theorem spend_dot (v : I → J → ℝ) (z w : I ⊕ J → ℝ) :
    ∑ i, spend v z i * (z (.inl i) - w (.inl i)) =
      ∑ j, (∑ i, price v z i j * (z (.inl i) - w (.inl i))) * z (.inr j) := by
  simp only [spend, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Data.mono (h : Data v B c) : BoxVI.MonoOn (upper v B c) (field v B) := by
  intro z hz w hw
  rw [BoxVI.dot, Fintype.sum_sum_type]
  change 0 ≤ (∑ i, (B i - spend v z i - (B i - spend v w i)) *
    (z (.inl i) - w (.inl i))) +
    ∑ j, (-Real.log (total v z j) - -Real.log (total v w j)) * (z (.inr j) - w (.inr j))
  have eq (i : I) : (B i - spend v z i - (B i - spend v w i)) *
      (z (.inl i) - w (.inl i)) =
      -(spend v z i * (z (.inl i) - w (.inl i))) -
        spend v w i * (w (.inl i) - z (.inl i)) := by ring
  simp only [eq, Finset.sum_sub_distrib, Finset.sum_neg_distrib, spend_dot]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro j _
  have hz' : 0 ≤ z (.inr j) := hz.1 _
  have hw' : 0 ≤ w (.inr j) := hw.1 _
  linarith only [mul_le_mul_of_nonneg_right (h.column_le z w j) hz',
    mul_le_mul_of_nonneg_right (h.column_le w z j) hw']

omit [Fintype J] in
private theorem Data.total_diff_le (h : Data v B c) (z w : I ⊕ J → ℝ) {D : ℝ}
    (hd : ∀ k, z k - w k ≤ D) (j : J) :
    Real.log (total v w j) - Real.log (total v z j) ≤ D := by
  have hl : -D ≤ ∑ i, price v w i j * (w (.inl i) - z (.inl i)) := by
    calc
      -D = ∑ i, price v w i j * (-D) := by rw [← Finset.sum_mul, h.sum_price, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (by linarith only [hd (.inl i)]) (h.price_nonneg w i j)
  linarith only [hl.trans (h.column_le w z j)]

omit [Fintype J] in
private theorem Data.price_diff_le (h : Data v B c) (z w : I ⊕ J → ℝ) {D : ℝ}
    (hD : 0 ≤ D) (hd : ∀ k, |z k - w k| ≤ D) (i : I) (j : J) :
    price v z i j - price v w i j ≤ 2 * D := by
  have hl := h.total_diff_le z w (fun k => (abs_le.mp (hd k)).2) j
  apply (h.price_diff z w i j).trans
  calc
    _ ≤ price v z i j * (2 * D) := mul_le_mul_of_nonneg_left
      (by linarith only [hl, (abs_le.mp (hd (.inl i))).1]) (h.price_nonneg z i j)
    _ ≤ 2 * D := mul_le_of_le_one_left (mul_nonneg zero_le_two hD) (h.price_le z i j)

private theorem Data.spend_diff_le (h : Data v B c) (z w : I ⊕ J → ℝ)
    (hw : w ∈ BoxVI.box (upper v B c)) {D : ℝ}
    (hD : 0 ≤ D) (hd : ∀ k, |z k - w k| ≤ D) (i : I) :
    spend v z i - spend v w i ≤ (∑ j, (1 + 2 * c j)) * D := by
  rw [spend, spend, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  have hw0 : 0 ≤ w (.inr j) := hw.1 _
  have hwc : w (.inr j) ≤ c j := hw.2 _
  have hz := mul_le_mul_of_nonneg_left (abs_le.mp (hd (.inr j))).2 (h.price_nonneg z i j)
  have hp := mul_le_mul_of_nonneg_right (h.price_diff_le z w hD hd i j) hw0
  linarith only [hz.trans (mul_le_of_le_one_left hD (h.price_le z i j)),
    hp.trans (mul_le_mul_of_nonneg_left hwc (mul_nonneg zero_le_two hD))]

private theorem Data.field_diff_le (h : Data v B c) (z w : I ⊕ J → ℝ)
    (hz : z ∈ BoxVI.box (upper v B c)) {D : ℝ}
    (hD : 0 ≤ D) (hd : ∀ k, |z k - w k| ≤ D) (k : I ⊕ J) :
    field v B z k - field v B w k ≤ (1 + ∑ j, (1 + 2 * c j)) * D := by
  cases k with
  | inl i =>
    have hd' : ∀ k, |w k - z k| ≤ D := fun k => (abs_sub_comm _ _).trans_le (hd k)
    change B i - spend v z i - (B i - spend v w i) ≤ _
    linarith only [h.spend_diff_le w z hz hD hd' i, hD]
  | inr j =>
    have hs : 0 ≤ ∑ j, (1 + 2 * c j) :=
      Finset.sum_nonneg fun l _ => add_nonneg zero_le_one (mul_nonneg zero_le_two (h.cap l).le)
    change -Real.log (total v z j) - -Real.log (total v w j) ≤ _
    linarith only [h.total_diff_le z w (fun k => (abs_le.mp (hd k)).2) j, mul_nonneg hs hD]

theorem Data.bound (h : Data v B c) :
    BoxVI.Bound (upper v B c) (field v B) (constant I c) := by
  intro z hz w hw
  let D := Real.sqrt (BoxVI.sq (z - w))
  let L := 1 + ∑ j, (1 + 2 * c j)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hd : ∀ k, |z k - w k| ≤ D := by
    intro k
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun l => ((z - w) l) ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ k)
  have hd' : ∀ k, |w k - z k| ≤ D := fun k => (abs_sub_comm _ _).trans_le (hd k)
  have hsq : D ^ 2 = BoxVI.sq (z - w) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _ : I ⊕ J, (L * D) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      change (field v B z k - field v B w k) ^ 2 ≤ (L * D) ^ 2
      apply sq_le_sq' _ (h.field_diff_le z w hz hD hd k)
      simpa only [neg_sub] using neg_le_neg (h.field_diff_le w z hw hD hd' k)
    _ = _ := by
      change _ = (Fintype.card (I ⊕ J) : ℝ) * L ^ 2 * BoxVI.sq (z - w)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, hsq, ← mul_assoc]

end Funding
end

/-! Recover the budget and cap signs from the box variational inequality.
The upper bounds on the logarithmic prices never bind at a solution. -/
noncomputable section

namespace BoxVI

variable {K : Type} [Fintype K] {u z : K → ℝ} {F : (K → ℝ) → K → ℝ}

theorem Solves.coordinate (s : Solves u F z) (k : K) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ u k) :
    0 ≤ F z k * (a - z k) := by
  classical
  let q := Function.update z k a
  have hq : q ∈ box u := by
    constructor
    · intro l
      by_cases h : l = k
      · subst l
        simpa only [q, Function.update_self, Pi.zero_apply] using ha
      exact (s.1.1 l).trans_eq (Function.update_of_ne h a z).symm
    · intro l
      by_cases h : l = k
      · subst l
        simpa only [q, Function.update_self] using hb
      exact (Function.update_of_ne h a z).trans_le (s.1.2 l)
  have h := s.2 q hq
  rw [dot, Finset.sum_eq_single k] at h
  · simpa only [q, Pi.sub_apply, Function.update_self] using h
  · intro l _ hl
    simp [q, Function.update_of_ne hl]
  · simp

end BoxVI

namespace Funding

variable {I J : Type} [Fintype I] [Fintype J]
variable {v : I → J → ℝ} {B : I → ℝ} {c : J → ℝ} {z : I ⊕ J → ℝ}

omit [Fintype I] [Fintype J] in
theorem continuous_score (v : I → J → ℝ) (i : I) (j : J) :
    Continuous (fun z => score v z i j) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_apply (Sum.inl i : I ⊕ J)).neg)

omit [Fintype J] in
theorem continuous_total (v : I → J → ℝ) (j : J) :
    Continuous (fun z => total v z j) :=
  continuous_finsetSum _ fun i _ => continuous_score v i j

omit [Fintype J] in
theorem Data.continuous_price (h : Data v B c) : Continuous (price v) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_score v i j).div (continuous_total v j) fun z => (h.total_pos z j).ne'

theorem Data.continuous_spend (h : Data v B c) : Continuous (spend v) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_apply j).comp ((continuous_apply i).comp h.continuous_price)).mul
    (continuous_apply (Sum.inr j : I ⊕ J))

theorem Data.continuous_field (h : Data v B c) : Continuous (field v B) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => exact continuous_const.sub ((continuous_apply i).comp h.continuous_spend)
  | inr j => exact ((continuous_total v j).log (fun z => (h.total_pos z j).ne')).neg

theorem Data.signs (h : Data v B c) (s : BoxVI.Solves (upper v B c) (field v B) z) :
    (∀ i, spend v z i ≤ B i) ∧
    (∀ i, 0 < z (.inl i) → spend v z i = B i) ∧
    (∀ j, z (.inr j) < c j → total v z j ≤ 1) ∧
    (∀ j, 0 < z (.inr j) → 1 ≤ total v z j) := by
  have hi (i : I) (hp : 0 < z (.inl i)) : B i ≤ spend v z i := by
    have ha := s.coordinate (.inl i) 0 le_rfl (h.upper_nonneg (.inl i))
    change 0 ≤ (B i - spend v z i) * (0 - z (.inl i)) at ha
    by_contra! hlt
    exact (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hp)).not_ge ha
  have hge (j : J) (hp : 0 < z (.inr j)) : 1 ≤ total v z j := by
    have ha := s.coordinate (.inr j) 0 le_rfl (h.cap j).le
    change 0 ≤ -Real.log (total v z j) * (0 - z (.inr j)) at ha
    by_contra! hlt
    exact (mul_neg_of_pos_of_neg (neg_pos.mpr (Real.log_neg (h.total_pos z j) hlt))
      (sub_neg.mpr hp)).not_ge ha
  have hle (j : J) (hp : z (.inr j) < c j) : total v z j ≤ 1 := by
    have ha := s.coordinate (.inr j) (c j) (h.cap j).le le_rfl
    change 0 ≤ -Real.log (total v z j) * (c j - z (.inr j)) at ha
    by_contra! hlt
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.log_pos hlt)) (sub_pos.mpr hp)).not_ge ha
  have interior (i : I) : z (.inl i) < upper v B c (.inl i) := by
    by_contra! hh
    change 1 + (∑ j, v i j * c j) / B i ≤ z (.inl i) at hh
    have ht := Finset.sum_nonneg (s := Finset.univ)
      (fun j _ => mul_nonneg (h.nonneg i j) (h.cap j).le)
    have hp : 0 < z (.inl i) :=
      lt_of_lt_of_le (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg ht (h.budget i).le)) hh
    have hu : spend v z i * Real.exp (z (.inl i)) ≤ ∑ j, v i j * c j := by
      rw [spend, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      have hn : 0 ≤ z (.inr j) := s.1.1 (.inr j)
      rcases hn.eq_or_lt with hzero | hpos
      · rw [← hzero, mul_zero, zero_mul]
        exact mul_nonneg (h.nonneg i j) (h.cap j).le
      have hprice : price v z i j ≤ score v z i j :=
        div_le_self (h.score_nonneg z i j) (hge j hpos)
      calc
        _ ≤ (score v z i j * c j) * Real.exp (z (.inl i)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hprice (s.1.2 (.inr j)) hn (h.score_nonneg z i j)) (Real.exp_pos _).le
        _ = v i j * c j := by
          rw [score, Real.exp_neg]
          have hne := (Real.exp_pos (z (.inl i))).ne'
          field_simp
    have hg : (∑ j, v i j * c j) / B i < Real.exp (z (.inl i)) := by
      linarith only [hh, Real.add_one_le_exp (z (.inl i))]
    exact ((div_lt_iff₀ (h.budget i)).mp hg).not_ge
      (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right (hi i hp) (Real.exp_pos _).le).trans hu)
  have hb (i : I) : spend v z i ≤ B i := by
    have ha := s.coordinate (.inl i) _ (h.upper_nonneg (.inl i)) le_rfl
    change 0 ≤ (B i - spend v z i) * (upper v B c (.inl i) - z (.inl i)) at ha
    by_contra! hlt
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr (interior i))).not_ge ha
  exact ⟨hb, fun i hp => le_antisymm (hb i) (hi i hp), hle, hge⟩

end Funding
end

/-! Explicit parameters for every instance with positive real budgets. -/
noncomputable section
namespace Funding

variable {I J : Type}

structure Instance (a : I → J → ℝ) (B : I → ℝ) (C : J → Option ℝ) : Prop where
  budget : ∀ i, 0 < B i
  cap : ∀ j t, C j = some t → 0 < t
  nonneg : ∀ i j, 0 ≤ a i j
  supported : ∀ j, ∃ i, 0 < a i j

variable [Fintype I] [Fintype J]

/-- Zero terms contribute zero to the sum of reciprocals. -/
def scale (a : I → J → ℝ) (i : I) := 2 * (1 + ∑ j, (a i j)⁻¹)

def normalized (a : I → J → ℝ) (i : I) (j : J) := scale a i * a i j

def internal (B : I → ℝ) (C : J → Option ℝ) (j : J) :=
  let d := 2 * ∑ i, B i
  min ((C j).getD d) d

def step (I : Type) [Fintype I] (c : J → ℝ) := 1 / (1 + constant I c)

variable {a : I → J → ℝ} {B : I → ℝ} {C : J → Option ℝ}

omit [Fintype I] in
theorem Instance.scale_pos (h : Instance a B C) (i : I) : 0 < scale a i :=
  mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => inv_nonneg.mpr (h.nonneg i j)))

omit [Fintype I] in
theorem Instance.normalization (h : Instance a B C) (i : I) (j : J) (hp : 0 < a i j) :
    2 ≤ normalized a i j := by
  have hle := Finset.single_le_sum (s := Finset.univ) (f := fun k => (a i k)⁻¹)
    (fun k _ => inv_nonneg.mpr (h.nonneg i k)) (Finset.mem_univ j)
  have ht := mul_le_mul_of_nonneg_right hle hp.le
  rw [inv_mul_cancel₀ hp.ne'] at ht
  unfold normalized scale
  linarith only [ht, hp]

omit [Fintype J] in
theorem internal_le (B : I → ℝ) (C : J → Option ℝ) (j : J) (r : ℝ)
    (hr : C j = some r) : internal B C j ≤ r := by
  simp [internal, hr]

omit [Fintype J] in
theorem Instance.genuine [Nonempty I] (h : Instance a B C) (j : J)
    (hl : internal B C j ≤ ∑ i, B i) : C j = some (internal B C j) := by
  have ht : 0 < ∑ i, B i := Finset.sum_pos (fun i _ => h.budget i) Finset.univ_nonempty
  cases hc : C j with
  | none =>
    simp [internal, hc] at hl
    linarith
  | some r =>
    have he : r ≤ 2 * ∑ i, B i := by
      by_contra! hh
      simp [internal, hc, min_eq_right hh.le] at hl
      linarith
    simp [internal, hc, min_eq_left he]

theorem Instance.data [Nonempty I] (h : Instance a B C) :
    Data (normalized a) B (internal B C) where
  budget := h.budget
  cap j := by
    have ht : 0 < 2 * ∑ i, B i :=
      mul_pos (by norm_num) (Finset.sum_pos (fun i _ => h.budget i) Finset.univ_nonempty)
    unfold internal
    cases hc : C j with
    | some r => exact lt_min (h.cap j r hc) ht
    | none => exact lt_min ht ht
  scaled i j := by
    rcases (h.nonneg i j).eq_or_lt with he | hp
    · left
      rw [normalized, ← he, mul_zero]
    exact Or.inr (lt_of_lt_of_le (by norm_num) (h.normalization i j hp))
  supported j := by
    obtain ⟨i, hi⟩ := h.supported j
    exact ⟨i, mul_pos (h.scale_pos i) hi⟩

theorem constant_nonneg (I : Type) [Fintype I] (c : J → ℝ) : 0 ≤ constant I c :=
  mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem step_pos (I : Type) [Fintype I] (c : J → ℝ) : 0 < step I c :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (constant_nonneg I c))

theorem step_bound (I : Type) [Fintype I] (c : J → ℝ) :
    step I c ^ 2 * constant I c < 1 := by
  have h := constant_nonneg I c
  rw [step, div_pow, one_pow, div_mul_eq_mul_div, one_mul]
  apply (div_lt_iff₀ (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one h) 2)).mpr
  nlinarith

end Funding
end

/-! Recover Lindahl demand under the original caps, including uncapped goods. -/
noncomputable section
namespace Funding

variable {I J : Type}

def allocation (z : I ⊕ J → ℝ) (j : J) := z (.inr j)

variable [Fintype I] [Fintype J]

/-- A missing cap imposes no restriction. Only the common allocation has an
aggregate budget constraint. Prices clear even the unfunded columns. -/
structure Lindahl (v : I → J → ℝ) (B : I → ℝ) (C : J → Option ℝ)
    (x : J → ℝ) (p : I → J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ x j
  capped : ∀ j t, C j = some t → x j ≤ t
  budget : ∑ j, x j ≤ ∑ i, B i
  price_nonneg : ∀ i j, 0 ≤ p i j
  zero_price : ∀ i j, v i j = 0 → p i j = 0
  sum_price : ∀ j, ∑ i, p i j = 1
  affordable : ∀ i, ∑ j, p i j * x j ≤ B i
  optimal : ∀ i (y : J → ℝ), (∀ j, 0 ≤ y j) → (∀ j t, C j = some t → y j ≤ t) →
    ∑ j, p i j * y j ≤ B i → ∑ j, v i j * y j ≤ ∑ j, v i j * x j

variable {v : I → J → ℝ} {B : I → ℝ} {c : J → ℝ} {C : J → Option ℝ} {z : I ⊕ J → ℝ}

theorem Lindahl.rescale {a : I → J → ℝ} {r : I → ℝ} {x : J → ℝ} {p : I → J → ℝ}
    (hl : Lindahl v B C x p) (hr : ∀ i, 0 < r i) (hv : ∀ i j, v i j = r i * a i j) :
    Lindahl a B C x p := by
  refine ⟨hl.nonneg, hl.capped, hl.budget, hl.price_nonneg, ?_, hl.sum_price,
    hl.affordable, ?_⟩
  · intro i j hij
    exact hl.zero_price i j (by rw [hv, hij, mul_zero])
  · intro i y hy hcy hpy
    have h := hl.optimal i y hy hcy hpy
    simp only [hv, mul_assoc, ← Finset.mul_sum] at h
    exact (mul_le_mul_iff_right₀ (hr i)).mp h

omit [Fintype J] in
/-- If an alternative increases a coordinate, its score is at most its price.
For a decrease the opposite inequality suffices. -/
private theorem Data.score_change (h : Data v B c) (i : I) (j : J) (t : ℝ)
    (ht : 0 ≤ t) (hle : z (.inr j) < t → total v z j ≤ 1)
    (hge : 0 < z (.inr j) → 1 ≤ total v z j) :
    score v z i j * (t - z (.inr j)) ≤ price v z i j * (t - z (.inr j)) := by
  rcases lt_trichotomy (z (.inr j)) t with hlt | heq | hgt
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hlt.le)
    exact (le_div_iff₀ (h.total_pos z j)).mpr
      (mul_le_of_le_one_right (h.score_nonneg z i j) (hle hlt))
  · rw [heq, sub_self, mul_zero, mul_zero]
  · apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr hgt.le)
    exact (div_le_iff₀ (h.total_pos z j)).mpr
      (le_mul_of_one_le_right (h.score_nonneg z i j) (hge (ht.trans_lt hgt)))

theorem Data.demand (h : Data v B c)
    (hc : ∀ j r, C j = some r → c j ≤ r)
    (hs : ∀ j, c j ≤ ∑ i, B i → C j = some (c j))
    (hz : z ∈ BoxVI.box (upper v B c))
    (hb : ∀ i, spend v z i ≤ B i)
    (he : ∀ i, 0 < z (.inl i) → spend v z i = B i)
    (hle : ∀ j, z (.inr j) < c j → total v z j ≤ 1)
    (hge : ∀ j, 0 < z (.inr j) → 1 ≤ total v z j) :
    Lindahl v B C (allocation z) (price v z) := by
  have hx : ∀ j, 0 ≤ allocation z j := fun j => hz.1 (.inr j)
  have hxc : ∀ j, allocation z j ≤ c j := fun j => hz.2 (.inr j)
  have hall : ∑ j, allocation z j ≤ ∑ i, B i := by
    calc
      ∑ j, allocation z j = ∑ i, spend v z i := by
        unfold spend
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, h.sum_price, one_mul, allocation]
      _ ≤ ∑ i, B i := Finset.sum_le_sum fun i _ => hb i
  refine ⟨hx, fun j t hj => (hxc j).trans (hc j t hj), hall, h.price_nonneg z, ?_,
    h.sum_price z, hb, ?_⟩
  · intro i j hij
    simp only [price, score, hij, zero_mul, zero_div]
  intro i y hy hcy hpy
  -- An artificial ceiling is strictly above every funded amount.
  have hinc (j : J) (hj : z (.inr j) < y j) : total v z j ≤ 1 := by
    apply hle
    by_contra! hfull
    have hjB : allocation z j ≤ ∑ i, B i :=
      (Finset.single_le_sum (f := allocation z) (fun k _ => hx k) (Finset.mem_univ j)).trans hall
    exact hj.not_ge ((hcy j (c j) (hs j (hfull.trans hjB))).trans hfull)
  rcases (show 0 ≤ z (.inl i) from hz.1 (.inl i)).eq_or_lt with hzero | hpos
  · -- At zero multiplier every liked good has total strictly above one.
    apply Finset.sum_le_sum
    intro j _
    rcases h.scaled i j with hij | hij
    · simp only [hij, zero_mul, le_refl]
    apply mul_le_mul_of_nonneg_left _ (h.nonneg i j)
    by_contra! hj
    have hscore : 1 < score v z i j := by
      simpa only [score, ← hzero, neg_zero, Real.exp_zero, mul_one] using hij
    have hlarge : 1 < total v z j := hscore.trans_le
      (Finset.single_le_sum (f := fun k => score v z k j)
        (fun k _ => h.score_nonneg z k j) (Finset.mem_univ i))
    exact hlarge.not_ge (hinc j hj)
  · -- Scale the utility difference by exp(-λ) to compare it to the cost difference.
    apply (mul_le_mul_iff_left₀ (Real.exp_pos (-z (.inl i)))).mp
    apply sub_nonpos.mp
    calc
      _ = ∑ j, score v z i j * (y j - z (.inr j)) := by
        simp only [allocation, Finset.sum_mul, score, mul_sub, Finset.sum_sub_distrib]
        simp only [mul_right_comm (v i _) (y _), mul_right_comm (v i _) (z _)]
      _ ≤ ∑ j, price v z i j * (y j - z (.inr j)) :=
        Finset.sum_le_sum fun j _ => h.score_change i j (y j) (hy j) (hinc j) (hge j)
      _ ≤ 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        exact sub_nonpos.mpr (hpy.trans_eq (he i hpos).symm)

end Funding
end

/-! Reduce the reported bundle by a common factor to respect all individual budgets. -/
noncomputable section
namespace Funding

variable {I J : Type} [Fintype I] [Fintype J]

/-- Allocation and price conditions that hold before reaching equilibrium. -/
structure FeasibleReport (v : I → J → ℝ) (B : I → ℝ) (C : J → Option ℝ)
    (x : J → ℝ) (p : I → J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ x j
  capped : ∀ j t, C j = some t → x j ≤ t
  budget : ∑ j, x j ≤ ∑ i, B i
  price_nonneg : ∀ i j, 0 ≤ p i j
  zero_price : ∀ i j, v i j = 0 → p i j = 0
  sum_price : ∀ j, ∑ i, p i j = 1
  affordable : ∀ i, ∑ j, p i j * x j ≤ B i

variable {v : I → J → ℝ} {B : I → ℝ} {c : J → ℝ} {C : J → Option ℝ} {z : I ⊕ J → ℝ}

theorem FeasibleReport.rescale {a : I → J → ℝ} {r : I → ℝ} {x : J → ℝ} {p : I → J → ℝ}
    (hl : FeasibleReport v B C x p) (_hr : ∀ i, 0 < r i) (hv : ∀ i j, v i j = r i * a i j) :
    FeasibleReport a B C x p := by
  refine ⟨hl.nonneg, hl.capped, hl.budget, hl.price_nonneg, ?_, hl.sum_price, hl.affordable⟩
  intro i j hij
  exact hl.zero_price i j (by rw [hv, hij, mul_zero])

variable [Nonempty I]

def divisor (v : I → J → ℝ) (B : I → ℝ) (z : I ⊕ J → ℝ) : ℝ :=
  max 1 (Finset.univ.sup' Finset.univ_nonempty fun i => spend v z i / B i)

def reported (v : I → J → ℝ) (B : I → ℝ) (z : I ⊕ J → ℝ) (j : J) : ℝ :=
  allocation z j / divisor v B z

theorem Data.continuous_reported (h : Data v B c) : Continuous (reported v B) := by
  have hd : Continuous (divisor v B) := by
    unfold divisor
    exact continuous_const.max (Continuous.finset_sup'_apply
      (f := fun i z => spend v z i / B i) Finset.univ_nonempty fun i _ =>
        ((continuous_apply i).comp h.continuous_spend).div_const (B i))
  refine continuous_pi fun j => (continuous_apply (Sum.inr j : I ⊕ J)).div hd fun z => ?_
  have h1 : 1 ≤ divisor v B z := le_max_left _ _
  exact (zero_lt_one.trans_le h1).ne'

theorem reported_eq (v : I → J → ℝ) (B : I → ℝ) (z : I ⊕ J → ℝ)
    (hB : ∀ i, 0 < B i) (hb : ∀ i, spend v z i ≤ B i) : reported v B z = allocation z := by
  have hd : divisor v B z = 1 := by
    apply max_eq_left
    exact (Finset.sup'_le_iff _ _).mpr fun i _ => (div_le_one (hB i)).mpr (hb i)
  funext j
  rw [reported, hd, div_one]

theorem Data.report_feasible (h : Data v B c)
    (hc : ∀ j r, C j = some r → c j ≤ r)
    (hz : z ∈ BoxVI.box (upper v B c)) :
    FeasibleReport v B C (reported v B z) (price v z) := by
  have hd : 1 ≤ divisor v B z := le_max_left _ _
  have hpos := zero_lt_one.trans_le hd
  have hx : ∀ j, 0 ≤ allocation z j := fun j => hz.1 (.inr j)
  have ha (i : I) : ∑ j, price v z i j * reported v B z j ≤ B i := by
    have hi : spend v z i / B i ≤ divisor v B z :=
      (Finset.le_sup' (fun k => spend v z k / B k) (Finset.mem_univ i)).trans (le_max_right _ _)
    calc
      _ = spend v z i / divisor v B z := by
        simp only [reported, allocation, spend, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
      _ ≤ B i := by
        apply (div_le_iff₀ hpos).mpr
        rw [mul_comm (B i)]
        exact (div_le_iff₀ (h.budget i)).mp hi
  refine ⟨fun j => div_nonneg (hx j) hpos.le, ?_, ?_, h.price_nonneg z, ?_, h.sum_price z, ha⟩
  · intro j t hj
    have hu : allocation z j ≤ c j := hz.2 (.inr j)
    exact (div_le_self (hx j) hd).trans (hu.trans (hc j t hj))
  · calc
      _ = ∑ i, ∑ j, price v z i j * reported v B z j := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, h.sum_price, one_mul]
      _ ≤ ∑ i, B i := Finset.sum_le_sum fun i _ => ha i
  · intro i j hij
    simp only [price, score, hij, zero_mul, zero_div]

end Funding
end

/-! Explicit dynamics for capped Lindahl equilibrium. The provisional
projects are clipped twice, both times starting at the old state.
Only the reported allocation is divided by the affordability factor. -/
noncomputable section
namespace Funding

open Filter Topology

variable {I J : Type} [Fintype I] [Fintype J]

def orbit (v : I → J → ℝ) (B : I → ℝ) (c : J → ℝ) (η : ℝ)
    (z : I ⊕ J → ℝ) (n : ℕ) :=
  (BoxVI.update (upper v B c) (field v B) η)^[n] z

variable {a v : I → J → ℝ} {B : I → ℝ} {c : J → ℝ} {C : J → Option ℝ}
    {z : I ⊕ J → ℝ} {η : ℝ}

theorem Data.orbit_mem (h : Data v B c) (hz : z ∈ BoxVI.box (upper v B c))
    (η : ℝ) (n : ℕ) : orbit v B c η z n ∈ BoxVI.box (upper v B c) := by
  cases n with
  | zero => exact hz
  | succ n =>
    rw [orbit, Function.iterate_succ_apply']
    exact BoxVI.clip_mem h.upper_nonneg _

theorem Data.orbit_converges (h : Data v B c) (hz : z ∈ BoxVI.box (upper v B c))
    (hη : 0 < η) (hstep : η ^ 2 * constant I c < 1) :
    ∃ q, BoxVI.Solves (upper v B c) (field v B) q ∧
      Tendsto (orbit v B c η z) atTop (𝓝 q) := by
  have hex := BoxVI.exists_solution h.upper_nonneg h.continuous_field h.mono h.bound
    (constant_nonneg I c)
  exact BoxVI.converges h.upper_nonneg hz h.continuous_field h.mono h.bound hη hstep hex

variable [Nonempty I]

/-- For any admissible normalization and step size the feasible allocation
and the price vector converge together to a Lindahl equilibrium. -/
theorem Data.converges (h : Data v B c) (hc : ∀ j r, C j = some r → c j ≤ r)
    (hs : ∀ j, c j ≤ ∑ i, B i → C j = some (c j))
    (hz : z ∈ BoxVI.box (upper v B c))
    (hη : 0 < η) (hstep : η ^ 2 * constant I c < 1) :
    (∀ n, FeasibleReport v B C (reported v B (orbit v B c η z n)) (price v (orbit v B c η z n))) ∧
    ∃ x p, Lindahl v B C x p ∧
      Tendsto (fun n => reported v B (orbit v B c η z n)) atTop (𝓝 x) ∧
      Tendsto (fun n => price v (orbit v B c η z n)) atTop (𝓝 p) := by
  refine ⟨fun n => h.report_feasible hc (h.orbit_mem hz η n), ?_⟩
  obtain ⟨q, hq, ht⟩ := h.orbit_converges hz hη hstep
  obtain ⟨hb, he, hl, hg⟩ := h.signs hq
  refine ⟨allocation q, price v q, h.demand hc hs hq.1 hb he hl hg, ?_,
    (h.continuous_price.tendsto q).comp ht⟩
  rw [← reported_eq v B q h.budget hb]
  exact (h.continuous_reported.tendsto q).comp ht

omit [Nonempty I] in
def trajectory (a : I → J → ℝ) (B : I → ℝ) (C : J → Option ℝ) :=
  orbit (normalized a) B (internal B C) (step I (internal B C)) 0

def output (a : I → J → ℝ) (B : I → ℝ) (C : J → Option ℝ) (n : ℕ) :=
  reported (normalized a) B (trajectory a B C n)

def prices (a : I → J → ℝ) (B : I → ℝ) (C : J → Option ℝ) (n : ℕ) :=
  price (normalized a) (trajectory a B C n)

/-- A concrete choice of every parameter, starting from zero, for the
original, unscaled utilities. The individual maximization problems use
the original caps, with no total budget condition on alternatives. -/
theorem Instance.converges (h : Instance a B C) :
    (∀ n, FeasibleReport a B C (output a B C n) (prices a B C n)) ∧
    ∃ x p, Lindahl a B C x p ∧ Tendsto (output a B C) atTop (𝓝 x) ∧
      Tendsto (prices a B C) atTop (𝓝 p) := by
  have hz : (0 : I ⊕ J → ℝ) ∈ BoxVI.box (upper (normalized a) B (internal B C)) :=
    ⟨le_rfl, h.data.upper_nonneg⟩
  obtain ⟨hf, x, p, he, hx, hp⟩ := h.data.converges (internal_le B C) h.genuine hz
    (step_pos I _) (step_bound I _)
  have hscale : ∀ i j, normalized a i j = scale a i * a i j := fun _ _ => rfl
  exact ⟨fun n => (hf n).rescale h.scale_pos hscale,
    x, p, he.rescale h.scale_pos hscale, hx, hp⟩

end Funding
end

#print axioms Funding.Data.nonneg
#print axioms Funding.Data.score_nonneg
#print axioms Funding.Data.total_pos
#print axioms Funding.Data.price_nonneg
#print axioms Funding.Data.sum_price
#print axioms Funding.Data.price_le
#print axioms Funding.Data.upper_nonneg
#print axioms Funding.Data.column_le
#print axioms Funding.Data.mono
#print axioms Funding.Data.bound
#print axioms BoxVI.Solves.coordinate
#print axioms Funding.continuous_score
#print axioms Funding.continuous_total
#print axioms Funding.Data.continuous_price
#print axioms Funding.Data.continuous_spend
#print axioms Funding.Data.continuous_field
#print axioms Funding.Data.signs
#print axioms Funding.Instance.scale_pos
#print axioms Funding.Instance.normalization
#print axioms Funding.internal_le
#print axioms Funding.Instance.genuine
#print axioms Funding.Instance.data
#print axioms Funding.constant_nonneg
#print axioms Funding.step_pos
#print axioms Funding.step_bound
#print axioms Funding.Lindahl.rescale
#print axioms Funding.Data.demand
#print axioms Funding.FeasibleReport.rescale
#print axioms Funding.Data.continuous_reported
#print axioms Funding.reported_eq
#print axioms Funding.Data.report_feasible
#print axioms Funding.Data.orbit_mem
#print axioms Funding.Data.orbit_converges
#print axioms Funding.Data.converges
#print axioms Funding.Instance.converges
