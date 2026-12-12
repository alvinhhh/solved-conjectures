import SplcBids
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import SplcMap

namespace ThresholdMarket

/-- The project levels, marginal values and five relevant payments at one edge. -/
structure EdgeData (x y r q k h a b f g j : ℝ) : Prop where
  x_box : 0 ≤ x ∧ x ≤ 1 + tol
  y_box : 0 ≤ y ∧ y ≤ 1 + tol
  r_box : R - 3 ≤ r ∧ r ≤ R + 1
  q_box : 0 ≤ q ∧ q ≤ 1 + tol
  k_box : 0 < k ∧ k ≤ 1 + leak
  h_box : 0 < h ∧ h ≤ 5 * c
  a_nonneg : 0 ≤ a
  b_nonneg : 0 ≤ b
  f_nonneg : 0 ≤ f
  g_nonneg : 0 ≤ g
  j_nonneg : 0 ≤ j
  k_budget : 1 - c - leak ≤ a + b ∧ a + b ≤ 1 - c
  h_budget : 4 * c - leak ≤ f + g + j ∧ f + g + j ≤ 4 * c
  funding : q - 2 * leak ≤ a + f ∧ a + f ≤ q
  a_upper : a ≤ k * q + leak
  a_lower : (k - leak) * q ≤ a
  b_upper : b ≤ k * c * x + leak
  b_lower : (k * c - leak) * x ≤ b
  g_upper : g ≤ h * (1 / R) * r + leak
  g_lower : (h * (1 / R) - leak) * r ≤ g
  j_upper : j ≤ h * d + leak
  f_lower : q < 1 - tol → (5 * h - 1 / 10 ^ 16) * q ≤ f

namespace EdgeData

variable {x y r q k h a b f g j : ℝ}

/-- K's budget leaves almost the entire unit cost for the edge. -/
private lemma main_payment (D : EdgeData x y r q k h a b f g j) :
    1 - (2001 / 1000) * c ≤ a := by
  have hc : 0 ≤ c := by norm_num [c]
  have hbx := mul_le_mul (mul_le_mul_of_nonneg_right D.k_box.2 hc) D.x_box.2
    D.x_box.1 (mul_nonneg (D.k_box.1.le.trans D.k_box.2) hc)
  have hb := D.b_upper
  have hk := D.k_budget.1
  norm_num [c, tol, leak] at hbx hb hk ⊢
  linarith only [hbx, hb, hk]

private lemma value_k (D : EdgeData x y r q k h a b f g j) :
    |k - 1| ≤ (201 / 100) * c := by
  have hq := mul_le_mul_of_nonneg_left D.q_box.2 D.k_box.1.le
  have ha := D.main_payment
  have hu := D.a_upper
  have hk := D.k_box.2
  rw [abs_le]
  norm_num [c, tol, leak] at hq ha hu hk ⊢
  constructor <;> linarith only [hq, ha, hu, hk]

/-- The payment for the reservoir approximates H's marginal value. -/
private lemma reservoir_payment (D : EdgeData x y r q k h a b f g j) :
    |g - h| ≤ c / 100000 := by
  have hp : 0 ≤ h * (1 / R) := mul_nonneg D.h_box.1.le (by norm_num [R])
  have hr := D.r_box.2
  have hlo := mul_le_mul_of_nonneg_left D.r_box.1 hp
  have hhi := mul_le_mul_of_nonneg_left hr hp
  have hl := D.g_lower
  have hu := D.g_upper
  have hm := D.h_box.2
  rw [abs_le]
  norm_num [R, c, leak] at hr hlo hhi hl hu hm ⊢
  constructor <;> linarith only [hr, hlo, hhi, hl, hu, hm]

/-- Below the kink H would spend more on the edge than its residual cost. -/
lemma pin (D : EdgeData x y r q k h a b f g j) : 1 - tol ≤ q := by
  have ha := D.main_payment
  have hq := D.q_box.2
  have hf := D.funding.2
  have hg := (abs_le.mp D.reservoir_payment).2
  have hj := D.j_upper
  have hh := D.h_budget.1
  by_contra! hlt
  have hl := D.f_lower hlt
  norm_num [R, c, d, tol, leak] at ha hq hg hj hh hl
  have hv : 9 / 10 ^ 6 ≤ 5 * h - 1 / 10 ^ 16 := by
    norm_num
    linarith only [ha, hq, hf, hg, hj, hh]
  have hm := mul_le_mul_of_nonneg_right hv D.q_box.1
  norm_num at hm
  linarith only [hm, hl, ha, hf, hq, D.f_nonneg]

/-- K's payment on the source tracks its capped level, including at the kink. -/
private lemma source_payment (D : EdgeData x y r q k h a b f g j) :
    |b - c * min x 1| ≤ c / 100000 := by
  have hx := D.x_box.2
  have hcap : x - tol ≤ min x 1 := le_min
    (sub_le_self _ (by norm_num [tol])) (by linarith only [hx])
  have hraw := min_le_left x (1 : ℝ)
  have hc : 0 ≤ c := by norm_num [c]
  have hl := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_le.mp D.value_k).1 hc) D.x_box.1
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_le.mp D.value_k).2 hc) D.x_box.1
  have hb := D.b_lower
  have ht := D.b_upper
  rw [abs_le]
  rw [show tol = 1 / 10000000000000 by norm_num [tol]] at hcap
  norm_num [c, tol, leak] at hx hl hu hb ht ⊢
  constructor <;> linarith only [hx, hcap, hraw, hl, hu, hb, ht]

theorem transmit (D : EdgeData x y r q k h a b f g j) :
    |k - 1| ≤ (201 / 100) * c ∧ |h - c * (3 - min x 1)| ≤ (6 / 1000) * c := by
  refine ⟨D.value_k, ?_⟩
  obtain ⟨hbl, hbu⟩ := abs_le.mp D.source_payment
  obtain ⟨hgl, hgu⟩ := abs_le.mp D.reservoir_payment
  obtain ⟨hkl, hku⟩ := D.k_budget
  obtain ⟨hhl, hhu⟩ := D.h_budget
  obtain ⟨hfl, hfu⟩ := D.funding
  have hql := D.pin
  have hqu := D.q_box.2
  have hj := D.j_upper
  have hh := D.h_box.2
  rw [abs_le]
  norm_num [c, tol, d, leak] at hbl hbu hgl hgu hkl hku hhl hhu hfl hql hqu hj hh ⊢
  constructor
  · linarith only [hbu, hgu, hkl, hhl, hfu, hqu, hj, hh]
  · linarith only [hbl, hgl, hku, hhu, hfl, hql, D.j_nonneg]

end EdgeData

end ThresholdMarket

noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype E] [DecidableEq V]

def signal (G : Graph V E) (t : Person V E → ℝ) (v : V) :=
  A G v * t (P v) + c * (∑ e ∈ enter G.tail v, t (K e)) +
    d * (∑ e ∈ enter G.head v, t (H e))

omit [Fintype E] in
private theorem sum_error (s : Finset E) (hs : s.card ≤ 2)
    (f g : E → ℝ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ e, |f e - g e| ≤ a) :
    |(∑ e ∈ s, f e) - ∑ e ∈ s, g e| ≤ 2 * a := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ e ∈ s, |f e - g e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ s, a := Finset.sum_le_sum fun e _ => h e
    _ = (s.card : ℝ) * a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) ha

/-- The offsets in A cancel the constant parts of both edge sums. -/
theorem signal_error (G : Graph V E) (z : Good V E → ℝ) (t : Person V E → ℝ)
    (hp : ∀ v, |t (P v) - 1| ≤ 1 / 10^14)
    (hk : ∀ e, |t (K e) - 1| ≤ (201/100)*c)
    (hh : ∀ e, |t (H e) - c*(3-decode z (G.tail e))| ≤ (6/1000)*c)
    (v : V) :
    |signal G t v - (1 + c*d*(1/2 - ∑ e ∈ enter G.head v, decode z (G.tail e)))| <
      (2/100)*(c*d) := by
  have hA : |A G v| ≤ 2 := by
    have ho : ((enter G.tail v).card : ℝ) ≤ 2 := by exact_mod_cast G.out_two v
    have hi : ((enter G.head v).card : ℝ) ≤ 2 := by exact_mod_cast G.in_two v
    have ho' : (0 : ℝ) ≤ (enter G.tail v).card := by positivity
    have hi' : (0 : ℝ) ≤ (enter G.head v).card := by positivity
    rw [abs_le]
    unfold A c d
    constructor <;> linarith
  have hP : |A G v * (t (P v) - 1)| ≤ 2 * (1 / 10^14) := by
    rw [abs_mul]
    exact mul_le_mul hA (hp v) (abs_nonneg _) (by norm_num)
  have hK := sum_error (enter G.tail v) (G.out_two v) (fun e => t (K e))
    (fun _ => 1) ((201/100)*c) (by unfold c; positivity) hk
  have hH := sum_error (enter G.head v) (G.in_two v) (fun e => t (H e))
    (fun e => c*(3-decode z (G.tail e))) ((6/1000)*c) (by unfold c; positivity) hh
  rw [mul_sub, mul_one, abs_le] at hP
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, abs_le] at hK
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, abs_le] at hH
  rw [abs_lt]
  unfold signal
  unfold A at hP ⊢
  unfold c d at hP ⊢
  unfold c at hK hH
  constructor <;> linarith only [hP.1, hP.2, hK.1, hK.2, hH.1, hH.2]

theorem vertex_margins (G : Graph V E) (z : Good V E → ℝ) (t : Person V E → ℝ)
    (hp : ∀ v, |t (P v) - 1| ≤ 1 / 10^14)
    (hk : ∀ e, |t (K e) - 1| ≤ (201/100)*c)
    (hh : ∀ e, |t (H e) - c*(3-decode z (G.tail e))| ≤ (6/1000)*c)
    (hl : ∀ v, z (X v) ≤ 95/100 → signal G t v ≤ 1 + 20*leak)
    (hu : ∀ v, 5/100 ≤ z (X v) → 1 - 21*leak ≤ signal G t v) (v : V) :
    ((∑ e ∈ enter G.head v, decode z (G.tail e)) < 45/100 → 95/100 < z (X v)) ∧
    (55/100 < (∑ e ∈ enter G.head v, decode z (G.tail e)) → z (X v) < 5/100) := by
  have hb := abs_lt.mp (signal_error G z t hp hk hh v)
  unfold c d at hb
  constructor
  · intro h
    by_contra! hz
    have hs := hl v hz
    unfold leak at hs
    linarith only [hb.1, h, hs]
  · intro h
    by_contra! hz
    have hs := hu v hz
    unfold leak at hs
    linarith only [hb.2, h, hs]

theorem vertex_decode (G : Graph V E) (z : Good V E → ℝ) (t : Person V E → ℝ)
    (hn : ∀ v, 0 ≤ z (X v))
    (hp : ∀ v, |t (P v) - 1| ≤ 1 / 10^14)
    (hk : ∀ e, |t (K e) - 1| ≤ (201/100)*c)
    (hh : ∀ e, |t (H e) - c*(3-decode z (G.tail e))| ≤ (6/1000)*c)
    (hl : ∀ v, z (X v) ≤ 95/100 → signal G t v ≤ 1 + 20*leak)
    (hu : ∀ v, 5/100 ≤ z (X v) → 1 - 21*leak ≤ signal G t v) :
    Threshold G (decode z) := by
  intro v
  have hm := vertex_margins G z t hp hk hh hl hu v
  refine ⟨⟨le_min (hn v) zero_le_one, min_le_right _ _⟩, ?_, ?_⟩
  · intro h
    have hz := hm.1 (lt_trans h (by norm_num))
    exact le_min (by linarith only [hz]) (by norm_num)
  · intro h
    have hz := hm.2 (lt_trans (by norm_num) h)
    exact le_trans (min_le_left _ _) (by linarith only [hz])

end ThresholdMarket
end

noncomputable section
namespace ThresholdMarket

private theorem clip_error (x y : ℝ) (hx : 0 ≤ x) (h : |y - x| ≤ 1/100) :
    |max 0 (min y 1) - min x 1| ≤ 1/100 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have lower : min x 1 - 1/100 ≤ max 0 (min y 1) := by
    apply le_trans _ (le_max_right _ _)
    exact le_min (by linarith only [hl, min_le_left x (1 : ℝ)])
      (by linarith only [min_le_right x (1 : ℝ)])
  have upper : max 0 (min y 1) - 1/100 ≤ min x 1 := by
    apply le_min
    · rw [sub_le_iff_le_add]
      exact max_le (by linarith only [hx]) (by linarith only [hu, min_le_left y (1 : ℝ)])
    · have hb : max 0 (min y 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      linarith only [hb]
  exact abs_le.mpr ⟨by linarith only [lower], by linarith only [upper]⟩

variable {V E : Type} [Fintype E] [DecidableEq V]

/-- Rounding each vertex level to within a hundredth and clipping to the unit
interval changes each incoming sum by at most two hundredths. -/
theorem rounded_threshold (G : Graph V E) (z : Good V E → ℝ)
    (hn : ∀ v, 0 ≤ z (X v))
    (hm : ∀ v, ((∑ e ∈ enter G.head v, decode z (G.tail e)) < 45/100 → 95/100 < z (X v)) ∧
      (55/100 < (∑ e ∈ enter G.head v, decode z (G.tail e)) → z (X v) < 5/100))
    (y : V → ℝ) (hy : ∀ v, |y v - z (X v)| ≤ 1/100) :
    Threshold G (fun v => max 0 (min (y v) 1)) := by
  intro v
  let f := fun v => max 0 (min (y v) 1)
  have hs : |(∑ e ∈ enter G.head v, f (G.tail e)) -
      ∑ e ∈ enter G.head v, decode z (G.tail e)| ≤ 2 * (1/100) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ e ∈ enter G.head v, |f (G.tail e) - decode z (G.tail e)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ enter G.head v, (1/100 : ℝ) :=
        Finset.sum_le_sum fun e _ => clip_error _ _ (hn (G.tail e)) (hy (G.tail e))
      _ = ((enter G.head v).card : ℝ) * (1/100) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (1/100) := mul_le_mul_of_nonneg_right (by exact_mod_cast G.in_two v) (by norm_num)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hs
  obtain ⟨hyl, hyu⟩ := abs_le.mp (hy v)
  change (0 ≤ f v ∧ f v ≤ 1) ∧
    ((∑ e ∈ enter G.head v, f (G.tail e)) < 2/5 → 9/10 ≤ f v) ∧
    (3/5 < (∑ e ∈ enter G.head v, f (G.tail e)) → f v ≤ 1/10)
  refine ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_, ?_⟩
  · intro h
    have hz := (hm v).1 (by linarith only [h, hlo])
    exact le_trans (le_min (by linarith only [hz, hyl]) (by norm_num)) (le_max_right _ _)
  · intro h
    have hz := (hm v).2 (by linarith only [h, hhi])
    exact max_le (by norm_num) (le_trans (min_le_left _ _) (by linarith only [hz, hyu]))

end ThresholdMarket
end

/-! Aggregate bid comparisons for a vertex project. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {ε : ℝ} {z : Good V E → ℝ} {p : Person V E → Good V E → ℝ}
    {t : Person V E → ℝ}

private theorem signal_sum (G : Graph V E) (t : Person V E → ℝ) (v : V) :
    (∑ i, t i * (line G i (X v) + kink G i (X v))) = signal G t v := by
  simp [Fintype.sum_sum_type, X, line, kink, signal, P, K, H, enter, Finset.sum_filter,
    Finset.mul_sum, mul_ite, mul_comm, add_assoc]

theorem Bids.signal_low (h : Bids G ε z p t) (v : V) (hx : z (X v) ≤ 95/100) :
    signal G t v ≤ 1 + 20 * leak := by
  have hsum : signal G t v * (1 - z (X v)) ≤
      (∑ i, p i (X v)) * (1 - z (X v)) + ∑ _i : Person V E, 2 * R * ε := by
    rw [← signal_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := h.at_one i (X v)
    simp only [value, min_self, min_eq_left (show z (X v) ≤ 1 by linarith)] at hi
    linarith only [hi]
  have hgap : 1/20 ≤ 1 - z (X v) := by linarith only [hx]
  have hup := mul_le_mul_of_nonneg_right (h.approx.upper (X v))
    (show 0 ≤ 1 - z (X v) by linarith only [hgap])
  have hleak := mul_le_mul_of_nonneg_left hgap (by norm_num [leak] : 0 ≤ leak)
  apply le_of_mul_le_mul_right _ (show 0 < 1 - z (X v) by linarith only [hgap])
  linarith only [hsum, h.total_margin, hup, hleak]

theorem Bids.signal_high (h : Bids G ε z p t) (v : V) (hx : 5/100 ≤ z (X v)) :
    1 - 21 * leak ≤ signal G t v := by
  have hsum : (∑ i, p i (X v)) * z (X v) ≤
      signal G t v * z (X v) + ∑ _i : Person V E, 2 * R * ε := by
    rw [← signal_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => (h.payment_upper i (X v)).trans ?_
    have hk := mul_le_mul_of_nonneg_left (min_le_left (z (X v)) 1) (kink_nonneg G i (X v))
    have ht := mul_le_mul_of_nonneg_left hk (h.pos i).le
    unfold value
    linarith only [ht]
  have hleak := mul_le_mul_of_nonneg_left hx (by norm_num [leak] : 0 ≤ leak)
  have he : ε ≤ leak / 20 := (h.acc.small G).trans (by norm_num [err, leak])
  apply le_of_mul_le_mul_right _ (show 0 < z (X v) by linarith only [hx])
  linarith only [hsum, h.total_margin, h.approx.lower (X v), hleak, he]

end ThresholdMarket
end

/-! From the public-goods demand conditions to threshold-game coordinates. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {ε : ℝ} {z : Good V E → ℝ} {p : Person V E → Good V E → ℝ}
    {t : Person V E → ℝ}

private theorem Bids.linear_payment (h : Bids G ε z p t) (i : Person V E)
    (j : Good V E) (hk : kink G i j = 0) :
    p i j * z j ≤ t i * line G i j * z j + leak ∧
    (t i * line G i j - leak) * z j ≤ p i j * z j := by
  constructor
  · have ha := h.payment_upper i j
    simp only [value, hk, zero_mul, add_zero, ← mul_assoc] at ha
    exact ha.trans (add_le_add_right h.margin _)
  · exact mul_le_mul_of_nonneg_right ((sub_le_sub_left h.margin _).trans
      (h.linear_lower i j hk)) (h.approx.feasible j).1

private theorem Bids.edge_data (h : Bids G ε z p t) (e : E) :
    EdgeData (z (X (G.tail e))) (z (X (G.head e))) (z (U (G.head e))) (z (Q e))
      (t (K e)) (t (H e))
      (p (K e) (Q e) * z (Q e))
      (p (K e) (X (G.tail e)) * z (X (G.tail e)))
      (p (H e) (Q e) * z (Q e))
      (p (H e) (U (G.head e)) * z (U (G.head e)))
      (p (H e) (X (G.head e)) * z (X (G.head e))) := by
  have hn (i : Person V E) (j : Good V E) : 0 ≤ p i j * z j :=
    mul_nonneg (h.approx.nonneg i j) (h.approx.feasible j).1
  have ha := h.linear_payment (K e) (Q e) (by simp [kink])
  have hb := h.linear_payment (K e) (X (G.tail e)) (by simp [kink])
  have hg := h.linear_payment (H e) (U (G.head e)) (by simp [kink])
  simp [line] at ha hb
  simp only [line, ite_true] at hg
  refine ⟨h.X_box _, h.X_box _, h.reservoir _, h.Q_box _, h.K_bound _, h.H_bound _,
    hn _ _, hn _ _, hn _ _, hn _ _, hn _ _, ?_, ?_, h.Q_funding e, ha.1, ha.2, hb.1, hb.2,
    hg.1, hg.2, ?_, ?_⟩
  · have hk := h.K_rows e
    exact ⟨(sub_le_sub_left h.margin _).trans hk.1, hk.2⟩
  · have hh := h.H_rows e
    exact ⟨(sub_le_sub_left h.margin _).trans hh.1, hh.2⟩
  · have hj := h.payment_upper (H e) (X (G.head e))
    simp [value, line, kink, ← mul_assoc] at hj
    have htd := mul_nonneg (h.pos (H e)).le (by norm_num [d] : 0 ≤ d)
    exact hj.trans (add_le_add (mul_le_of_le_one_right htd (min_le_right _ _)) h.margin)
  · intro hq
    have hl : tol < 1 - z (Q e) := by linarith only [hq]
    have hu := h.at_one (H e) (Q e)
    have hq' : z (Q e) ≤ 1 := by unfold tol at hq; linarith only [hq]
    simp [value, line, kink, min_eq_left hq'] at hu
    have hp : 5 * t (H e) - 1 / 10 ^ 16 ≤ p (H e) (Q e) := by
      apply le_of_mul_le_mul_right _ (lt_trans (by norm_num [tol]) hl)
      have he : 2 * R * ε ≤ (1 / 10 ^ 16) * (1 - z (Q e)) :=
        h.margin.trans ((by norm_num [leak, tol] : leak ≤ (1 / 10 ^ 16) * tol).trans
          (mul_le_mul_of_nonneg_left hl.le (by norm_num)))
      linarith only [hu, he]
    exact mul_le_mul_of_nonneg_right hp (h.Q_box e).1

theorem Bids.edge (h : Bids G ε z p t) (e : E) :
    |t (K e) - 1| ≤ (201 / 100) * c ∧
    |t (H e) - c * (3 - decode z (G.tail e))| ≤ (6 / 1000) * c :=
  (h.edge_data e).transmit

/-- The prices are needed only in the proof. Decoding uses just the vertex levels. -/
theorem Approx.decode_threshold (h : Approx G ε z p) (ha : Accurate V E ε) :
    Threshold G (decode z) ∧
    ∀ y : V → ℝ, (∀ v, |y v - z (X v)| ≤ 1/100) →
      Threshold G (fun v => max 0 (min (y v) 1)) := by
  obtain ⟨t, ht⟩ := h.bids ha
  have hn (v : V) := (h.feasible (X v)).1
  have hk (e : E) := (ht.edge e).1
  have hh (e : E) := (ht.edge e).2
  refine ⟨vertex_decode G z t hn ht.P_bound hk hh ht.signal_low ht.signal_high, ?_⟩
  exact rounded_threshold G z hn (vertex_margins G z t ht.P_bound hk hh
    ht.signal_low ht.signal_high)

end ThresholdMarket
end

/-! The threshold market as a two-segment public-goods market. -/
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

noncomputable def Graph.market (G : Graph V E) :
    SplcMarket.Market (Person V E) (Good V E) Bool where
  budget := budget
  len _ k := if k then money V E - 1 else 1
  slope i j k := if k then line G i j else line G i j + kink G i j
  B := money V E
  b := c
  W := 6
  B_pos := zero_lt_one.trans (legal G).high
  b_pos := by norm_num [c]
  W_nonneg := by norm_num
  total := rfl
  lower := by
    intro i
    rcases i with v | e | e <;> norm_num [budget, c, R]
  length_nonneg := by
    intro _ k
    cases k
    · exact zero_le_one
    · exact sub_nonneg.mpr (legal G).high.le
  capacity := by
    intro _
    rw [Fintype.sum_bool]
    exact sub_add_cancel _ _
  rates := by
    intro i j k
    obtain ⟨hl, hk⟩ := (legal G).slopes i j
    have h₁ : line G i j ≤ 1 := by
      rcases i with v | e | e <;> rcases j with w | w | f <;> norm_num [line]
      all_goals split <;> norm_num [c, R]
    have h₂ : kink G i j ≤ 5 := by
      rcases i with v | e | e <;> rcases j with w | w | f <;> norm_num [kink]
      · split
        · exact (A_bound G v).2.trans (by norm_num)
        · norm_num
      all_goals split <;> norm_num [d]
    cases k
    · exact ⟨add_nonneg hl hk, (add_le_add h₁ h₂).trans (by norm_num)⟩
    · exact ⟨hl, h₁.trans (by norm_num)⟩

theorem Graph.utility_eq (G : Graph V E) (i : Person V E) (x : Good V E → ℝ)
    (hx : box (money V E) x) : G.market.utility i x = util G i x := by
  unfold SplcMarket.Market.utility
  apply IsGreatest.csSup_eq
  constructor
  · let a : Good V E → Bool → ℝ := fun j k =>
      if k then x j - min (x j) 1 else min (x j) 1
    refine ⟨a, ?_, ?_, ?_⟩
    · intro j k
      cases k
      · exact ⟨le_min (hx j).1 zero_le_one, min_le_right _ _⟩
      · change 0 ≤ x j - min (x j) 1 ∧ x j - min (x j) 1 ≤ money V E - 1
        refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
        rcases le_total (x j) 1 with hj | hj
        · rw [min_eq_left hj, sub_self]
          exact sub_nonneg.mpr (legal G).high.le
        · rw [min_eq_right hj]
          exact sub_le_sub_right (hx j).2 _
    · intro j
      rw [SplcMarket.amount, Fintype.sum_bool]
      exact (sub_add_cancel (x j) (min (x j) 1)).le
    · apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_bool]
      change line G i j * x j + kink G i j * min (x j) 1 =
        line G i j * (x j - min (x j) 1) + (line G i j + kink G i j) * min (x j) 1
      ring
  · rintro w ⟨a, ha, hax, rfl⟩
    apply Finset.sum_le_sum
    intro j _
    have hsum := hax j
    rw [SplcMarket.amount, Fintype.sum_bool] at hsum
    have hfirst : a j false ≤ min (x j) 1 :=
      le_min ((le_add_of_nonneg_left (ha j true).1).trans hsum) (ha j false).2
    rw [Fintype.sum_bool]
    calc
      _ = line G i j * (a j true + a j false) + kink G i j * a j false := by
        change line G i j * a j true + (line G i j + kink G i j) * a j false = _
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hsum ((legal G).slopes i j).1)
        (mul_le_mul_of_nonneg_left hfirst (kink_nonneg G i j))

theorem Graph.solution_approx {G : Graph V E} {ε : ℝ} {x : Good V E → ℝ}
    {p : Person V E → Good V E → ℝ} (he : 0 ≤ ε) (h : G.market.Solution ε x p) :
    Approx G ε x p where
  nonneg := h.nonneg
  feasible := h.feasible
  total := h.resources.trans (le_add_of_nonneg_right he)
  affordable := h.affordable
  demand := by
    intro i y hy hyb
    rw [← G.utility_eq i y hy, ← G.utility_eq i x h.feasible]
    exact h.demand i y hy hyb
  upper j := (h.clearing j).le
  lower j := by rw [h.clearing j, sub_self, mul_zero]; exact he

end ThresholdMarket

/-! A single market definition for both directions of the construction. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] in
/-- If every vertex has an outgoing edge, even the second segment of
each project has a positive slope for some buyer. -/
theorem covered_tails (G : Graph V E) (ho : ∀ v, ∃ e, G.tail e = v)
    (j : Good V E) : ∃ i, 0 < line G i j := by
  rcases j with v | v | e
  · obtain ⟨e, he⟩ := ho v
    exact ⟨K e, by norm_num [line, he, c]⟩
  · exact ⟨P v, by simp [line]⟩
  · exact ⟨K e, by simp [line]⟩

def precision (V E : Type) [Fintype V] [Fintype E] := err / population V E

/-- A polynomial-size family of two-piece markets and the quantitative
implication for all approximate solutions, including coarse allocation reports. -/
theorem reduction (G : Graph V E) :
    Legal G ∧ 0 < precision V E ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ precision V E →
    ∀ z p, Approx G ε z p →
      Threshold G (decode z) ∧
      ∀ y : V → ℝ, (∀ v, |y v - z (X v)| ≤ 1/100) →
        Threshold G (fun v => max 0 (min (y v) 1)) := by
  obtain ⟨he, ha⟩ := accuracy G
  refine ⟨legal G, he, ?_⟩
  intro ε hn hu z p h
  have hp : 0 ≤ population V E := Nat.cast_nonneg _
  exact h.decode_threshold ⟨hn, (mul_le_mul_of_nonneg_left hu hp).trans ha.2⟩

/-- The upper-bound map constructs a solution to exactly this market.
Nonemptiness follows from the graph's two distinct vertices. -/
theorem residual_to_threshold [Nonempty V] (G : Graph V E) :
    let M := G.market
    let ε := precision V E
    let η := M.tolerance ε
    0 < η / M.factor ∧
    (∀ s, M.Domain s → M.Domain (M.step s)) ∧
    ∀ s, M.Residual s (η / M.factor) →
      Approx G ε (M.allocation s η) s.p ∧ Threshold G (decode (M.allocation s η)) := by
  obtain ⟨hp, hh, hd⟩ := G.market.approximation _ (accuracy G).1
  refine ⟨hp, hh, ?_⟩
  intro s hs
  have h := Graph.solution_approx (accuracy G).1.le (hd s hs)
  exact ⟨h, (h.decode_threshold (accuracy G).2).1⟩

end ThresholdMarket
end

#print axioms ThresholdMarket.EdgeData.transmit
#print axioms ThresholdMarket.vertex_decode
#print axioms ThresholdMarket.rounded_threshold
#print axioms ThresholdMarket.Bids.signal_low
#print axioms ThresholdMarket.Bids.signal_high
#print axioms ThresholdMarket.Bids.edge
#print axioms ThresholdMarket.Approx.decode_threshold
#print axioms ThresholdMarket.Graph.market
#print axioms ThresholdMarket.Graph.utility_eq
#print axioms ThresholdMarket.Graph.solution_approx
#print axioms ThresholdMarket.covered_tails
#print axioms ThresholdMarket.reduction
#print axioms ThresholdMarket.residual_to_threshold
