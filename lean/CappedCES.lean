import CesSpending
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import CesRecovery

/-! A row of marginal conditions. The row shift scales marginal values uniformly. -/
noncomputable section
namespace CappedCES

variable {J : Type} [Fintype J]

def score (s t a : ℝ) : ℝ := (if s = 0 then 1 else s) * Real.log a + t

def charge (p x : J → ℝ) : ℝ := ∑ j, p j * x j

/-- A demand comparison never increases a project priced at a positive cap multiplier. -/
structure Choice (B : ℝ) (p x m y : J → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ y j
  cost : charge p y ≤ B
  at_cap : ∀ j, m j ≠ 0 → y j ≤ x j

/-- Data for one participant extracted from the spending certificate. -/
structure Buyer (s t B T l : ℝ) (a x p m : J → ℝ) : Prop where
  s_range : 0 ≤ s ∧ s ≤ 1
  budget_pos : 0 < B
  total_pos : 0 < T
  a_nn : ∀ j, 0 ≤ a j
  likes : ∃ j, a j ≠ 0
  x_nn : ∀ j, 0 ≤ x j
  x_le : ∀ j, x j ≤ T
  p_nn : ∀ j, 0 ≤ p j
  p_le : ∀ j, p j ≤ 1
  unsupported : ∀ j, a j = 0 → p j = 0
  l_nn : 0 ≤ l
  m_nn : ∀ j, 0 ≤ m j
  unfunded : ∀ j, x j = 0 → m j = 0
  affordable : charge p x ≤ B
  exhaust : l * (B - charge p x) = 0
  normalized : ∀ j, a j ≠ 0 → (1 - s) * Real.log T < score s t (a j)
  p_pos : ∀ j, a j ≠ 0 → 0 < s → 0 < p j
  x_pos : ∀ j, a j ≠ 0 → s < 1 → 0 < x j
  log_le : ∀ j, a j ≠ 0 →
    score s t (a j) ≤ l + m j + s * Real.log (p j) + (1 - s) * Real.log (x j)
  log_eq : ∀ j, 0 < p j * x j →
    score s t (a j) = l + m j + s * Real.log (p j) + (1 - s) * Real.log (x j)

variable {s t B T l : ℝ} {a x p m y : J → ℝ}

theorem Buyer.binds (h : Buyer s t B T l a x p m) {j : J}
    (ha : a j ≠ 0) (hm : m j = 0) : charge p x = B := by
  have hpl : s * Real.log (p j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h.s_range.1 (Real.log_nonpos (h.p_nn j) (h.p_le j))
  have hxl : (1 - s) * Real.log (x j) ≤ (1 - s) * Real.log T := by
    rcases h.s_range.2.eq_or_lt with hs | hs
    · simp [hs]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (h.x_pos j ha hs) (h.x_le j))
      (sub_nonneg.mpr h.s_range.2)
  have hl : 0 < l := by
    linarith only [h.log_le j ha, h.normalized j ha, hpl, hxl, hm]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h.exhaust).resolve_left hl.ne')).symm

end CappedCES
end

/-! Market data, a finite cap for the *spending* variables, and normalization. -/
noncomputable section
namespace CappedCES

variable {I J : Type} [Fintype I] [Fintype J]

/-- A missing exponent denotes fixed proportions. A missing cap is unbounded. -/
structure Market (I J : Type) [Fintype I] [Fintype J] where
  agent : Nonempty I
  budget : I → ℝ
  positive : ∀ i, 0 < budget i
  cap : J → Option ℝ
  cap_pos : ∀ j t, cap j = some t → 0 < t
  coef : I → J → ℝ
  nonneg : ∀ i j, 0 ≤ coef i j
  row : ∀ i, ∃ j, coef i j ≠ 0
  column : ∀ j, ∃ i, coef i j ≠ 0
  exponent : I → Option ℝ
  power : ∀ i r, exponent i = some r → r ≤ 1

namespace Market

variable (M : Market I J)

def money : ℝ := ∑ i, M.budget i

def scale (i : I) : ℝ :=
  match M.exponent i with
  | some r => 1 / (2 - r)
  | none => 0

def limit (j : J) : ℝ :=
  match M.cap j with
  | some t => min t (2 * M.money)
  | none => 2 * M.money

def box (x : J → ℝ) : Prop := (∀ j, 0 ≤ x j) ∧ ∀ j t, M.cap j = some t → x j ≤ t

/-- A convenient row shift. It makes each supported log score large enough
to guarantee budget exhaustion whenever some liked project has room. -/
def shift (i : I) : ℝ :=
  1 + ∑ j, max 0 ((1 - M.scale i) * Real.log M.money - score (M.scale i) 0 (M.coef i j))

def data (t : I → ℝ) (i : I) (j : J) : ℝ := score (M.scale i) (t i) (M.coef i j)

def normalized (t : I → ℝ) : Prop :=
  ∀ i j, M.coef i j ≠ 0 → (1 - M.scale i) * Real.log M.money < M.data t i j

theorem money_pos : 0 < M.money := by
  let : Nonempty I := M.agent
  exact Finset.sum_pos (fun i _ => M.positive i) Finset.univ_nonempty

theorem scale_eq {i : I} {r : ℝ} (he : M.exponent i = some r) :
    0 < M.scale i ∧ M.scale i ≤ 1 ∧ M.scale i * (2 - r) = 1 := by
  have hr := M.power i r he
  have hd : 0 < 2 - r := by linarith
  simp only [scale, he]
  exact ⟨div_pos one_pos hd, (div_le_iff₀ hd).mpr (by linarith), div_mul_cancel₀ _ hd.ne'⟩

theorem bounds : weights M.scale := by
  intro i
  cases h : M.exponent i with
  | none => simp [scale, h]
  | some r => exact ⟨(M.scale_eq h).1.le, (M.scale_eq h).2.1⟩

theorem limit_pos (j : J) : 0 < M.limit j := by
  have h : 0 < 2 * M.money := mul_pos zero_lt_two M.money_pos
  unfold limit
  split
  next t he => exact lt_min (M.cap_pos j t he) h
  · exact h

theorem data_bound (i : I) (j : J) :
    (1 - M.scale i) * Real.log M.money < M.data M.shift i j := by
  let z (k : J) := (1 - M.scale i) * Real.log M.money - score (M.scale i) 0 (M.coef i k)
  have h : z j ≤ ∑ k, max 0 (z k) :=
    (le_max_right _ _).trans (Finset.single_le_sum (f := fun k => max 0 (z k))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ j))
  unfold data shift score
  dsimp [z, score] at h
  linarith only [h]

theorem shifted : M.normalized M.shift := fun i j _ => M.data_bound i j

variable {M} {t : I → ℝ} {b p : I → J → ℝ} {l : I → ℝ} {m : J → ℝ}

theorem total_le (hb : b ∈ feasible M.coef M.budget M.limit) (j : J) :
    total b j ≤ M.money :=
  (Finset.single_le_sum (f := total b) (fun k _ => total_nonneg hb.1 k)
    (Finset.mem_univ j)).trans (cost_bound hb)

theorem in_box (hb : b ∈ feasible M.coef M.budget M.limit) : M.box (total b) := by
  refine ⟨total_nonneg hb.1, fun j t ht => ?_⟩
  have hj := hb.2.2 j
  simp only [limit, ht] at hj
  exact hj.trans (min_le_left _ _)

theorem buyer (ht : M.normalized t) (h : Certificate M.scale M.coef (M.data t) M.budget M.limit b p l m) (i : I) :
    Buyer (M.scale i) (t i) (M.budget i) M.money (l i) (M.coef i) (total b) (p i) m := by
  have he : charge (p i) (total b) = CappedCES.row b i := Finset.sum_congr rfl fun j _ => h.paid i j
  refine ⟨M.bounds i, M.positive i, M.money_pos, M.nonneg i, M.row i,
    total_nonneg h.mem.1, total_le h.mem, h.p_mem.1 i, ?_, h.p_mem.2 i,
    h.row_nonneg i, h.col_nonneg, ?_, he.le.trans (h.mem.2.1 i), by rw [he, h.row_eq],
    ht i, h.p_pos i, h.x_pos i, h.log_le i, ?_⟩
  · intro j
    exact (Finset.single_le_sum (f := fun k => p k j) (fun k _ => h.p_mem.1 k j)
      (Finset.mem_univ i)).trans (h.price_sum j)
  · intro j hj
    have hm := h.col_eq j
    rw [hj, sub_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_right (M.limit_pos j).ne'
  · intro j hp
    rw [h.paid] at hp
    exact h.log_eq i j hp

theorem choice (h : Certificate M.scale M.coef (M.data t) M.budget M.limit b p l m)
    (i : I) {y : J → ℝ} (hy : M.box y) (hc : charge (p i) y ≤ M.budget i) :
    Choice (M.budget i) (p i) (total b) m y := by
  refine ⟨hy.1, hc, ?_⟩
  intro j hm
  have he := sub_eq_zero.mp ((mul_eq_zero.mp (h.col_eq j)).resolve_left hm)
  have ht : M.limit j < 2 * M.money := he.trans_lt ((total_le h.mem j).trans_lt (by
    linarith [M.money_pos]))
  rw [← he]
  cases hz : M.cap j with
  | none => simp [limit, hz] at ht
  | some t =>
    simp only [limit, hz] at ht ⊢
    have hle : t ≤ 2 * M.money := by
      by_contra! hlt
      rw [min_eq_right hlt.le] at ht
      exact ht.false
    rw [min_eq_left hle]
    exact hy.2 j t hz

end Market
end CappedCES
end

noncomputable section
namespace CappedCES

variable {J : Type} [Fintype J]

def present (a x : J → ℝ) : Prop := ∀ j, a j ≠ 0 → 0 < x j

def ces (r : ℝ) (a x : J → ℝ) : ℝ := by
  classical
  exact if r = 0 then ∏ j, x j ^ a j
    else if r < 0 ∧ ¬ present a x then 0
    else (∑ j, a j * x j ^ r) ^ (1 / r)

def termCES (r x : ℝ) := if r = 0 then Real.log x else x ^ r / r

private theorem ces_zero {a x : J → ℝ} (hx : present a x) :
    ces 0 a x = Real.exp (∑ j, a j * termCES 0 (x j)) := by
  classical
  rw [ces, ite_eq_left rfl, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : a j = 0
  · simp [hj]
  · rw [Real.rpow_def_of_pos (hx j hj), termCES, ite_eq_left rfl, mul_comm]

theorem ces_le {r : ℝ} {a x y : J → ℝ} (ha : ∀ j, 0 ≤ a j) (ha' : ∃ j, a j ≠ 0)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) (hx' : r ≤ 0 → present a x)
    (h : (r ≤ 0 → present a y) →
      (∑ j, a j * termCES r (y j)) ≤ ∑ j, a j * termCES r (x j)) :
    ces r a y ≤ ces r a x := by
  classical
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hpx := hx' hr.le
    obtain ⟨j, hj⟩ := ha'
    have xpos : 0 < ∑ i, a i * x i ^ r :=
      Finset.sum_pos' (fun i _ => mul_nonneg (ha i) (Real.rpow_nonneg (hx i) r))
        ⟨j, Finset.mem_univ _, mul_pos ((ha j).lt_of_ne' hj) (Real.rpow_pos_of_pos (hpx j hj) r)⟩
    have hn : ¬ (r < 0 ∧ ¬ present a x) := fun h => h.2 hpx
    simp only [ces, ite_eq_right hr.ne, ite_eq_right hn]
    by_cases hpy : present a y
    · rw [ite_eq_right (fun h => h.2 hpy)]
      have hsum := h (fun _ => hpy)
      simp only [termCES, ite_eq_right hr.ne, ← mul_div_assoc, ← Finset.sum_div] at hsum
      exact Real.rpow_le_rpow_of_nonpos xpos ((div_le_div_right_of_neg hr).mp hsum)
        (by rw [one_div]; exact inv_nonpos'.mpr hr.le)
    · rw [ite_eq_left ⟨hr, hpy⟩]
      exact Real.rpow_nonneg xpos.le _
  · rw [ces_zero (hx' le_rfl)]
    by_cases hpy : present a y
    · rw [ces_zero hpy]
      exact Real.exp_le_exp.mpr (h (fun _ => hpy))
    · obtain ⟨j, hj⟩ := not_forall.mp hpy
      obtain ⟨hne, hzero⟩ := not_imp.mp hj
      have hyj := (not_lt.mp hzero).antisymm (hy j)
      rw [ces, ite_eq_left rfl, Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [hyj, Real.zero_rpow hne])]
      exact (Real.exp_pos _).le
  · have hsum := h (fun hr' => (hr.not_ge hr').elim)
    simp only [termCES, ite_eq_right hr.ne', ← mul_div_assoc, ← Finset.sum_div] at hsum
    simp only [ces, hr.ne', hr.not_gt, false_and, ↓reduceIte]
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (Real.rpow_nonneg (hy j) r))
      ((div_le_div_iff_of_pos_right hr).mp hsum) (one_div_pos.mpr hr).le

end CappedCES
end

namespace CappedCES

noncomputable section

def part (r x : ℝ) := if r = 0 then Real.log x else x ^ r / r

private theorem part_at_one {r z : ℝ} (hr : r ≤ 1) (hz : 0 ≤ z)
    (hz' : r ≤ 0 → 0 < z) : part r z - part r 1 ≤ z - 1 := by
  unfold part
  split
  · next h =>
      rw [Real.log_one, sub_zero]
      exact Real.log_le_sub_one_of_pos (hz' h.le)
  · next h =>
      rw [Real.one_rpow, ← sub_div]
      rcases lt_or_gt_of_ne h with hn | hp
      · have hpos := hz' hn.le
        rw [div_le_iff_of_neg hn, le_sub_iff_add_le, Real.rpow_def_of_pos hpos]
        exact (add_le_add_left (mul_le_mul_of_nonpos_right
          (Real.log_le_sub_one_of_pos hpos) hn.le) 1).trans (Real.add_one_le_exp _)
      · have hs : -1 ≤ z - 1 := by linarith
        have hb := rpow_one_add_le_one_add_mul_self hs hp.le hr
        rw [add_sub_cancel, add_comm, mul_comm] at hb
        rwa [div_le_iff₀ hp, sub_le_iff_le_add]

theorem part_tangent {r x y : ℝ} (hr : r ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : r < 1 → 0 < x) (hy' : r ≤ 0 → 0 < y) :
    part r y - part r x ≤ x ^ (r - 1) * (y - x) := by
  rcases lt_or_eq_of_le hr with hlt | rfl
  · have hx0 := hx' hlt
    have hpow := Real.rpow_pos_of_pos hx0 r
    calc
      part r y - part r x = x ^ r * (part r (y / x) - part r 1) := by
        unfold part
        split
        · next h =>
            rw [Real.log_div (hy' h.le).ne' hx0.ne', Real.log_one, sub_zero, h,
              Real.rpow_zero, one_mul]
        · rw [Real.one_rpow, Real.div_rpow hy hx, mul_sub, ← mul_div_assoc,
            mul_div_cancel₀ _ hpow.ne', ← mul_div_assoc, mul_one]
      _ ≤ x ^ r * (y / x - 1) := mul_le_mul_of_nonneg_left
        (part_at_one hr (div_nonneg hy hx) (fun h => div_pos (hy' h) hx0)) hpow.le
      _ = x ^ (r - 1) * (y - x) := by
        rw [Real.rpow_sub_one hx0.ne', div_mul_eq_mul_div, mul_div_assoc, sub_div,
          div_self hx0.ne']
  · simp [part]

theorem part_mono {r x y : ℝ} (hr : r ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : r ≤ 0 → 0 < x) (hy' : r ≤ 0 → 0 < y) (hle : y ≤ x) :
    part r y ≤ part r x := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · have hpos : r < 1 → 0 < x := fun _ =>
      (le_or_gt r 0).elim hx' (fun _ => hy.trans_lt hlt)
    exact sub_nonpos.mp ((part_tangent hr hx hy hpos hy').trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx _) (sub_nonpos.mpr hle)))
  · exact le_rfl

end

end CappedCES

noncomputable section
namespace CappedCES

variable {J : Type} [Fintype J] {s t B T l r : ℝ} {a x p m y : J → ℝ}

private theorem below_one (hs : 0 < s) (he : s * (2 - r) = 1) (hr : r < 1) :
    s < 1 := by
  nlinarith only [he, mul_pos hs (sub_pos.mpr hr)]

/-- After a common rescaling, marginal utility values a feasible change
at most at its price, including when the current quantity is zero. -/
theorem Buyer.finite_marginal (h : Buyer s t B T l a x p m) (hs : 0 < s)
    (hr : r ≤ 1) (he : s * (2 - r) = 1) (hy : Choice B p x m y) (j : J) :
    Real.exp ((t - l) / s) * a j * x j ^ (r - 1) * (y j - x j) ≤ p j * (y j - x j) := by
  by_cases ha : a j = 0
  · simp [ha, h.unsupported j ha]
  have hp := h.p_pos j ha hs
  let w := (t - l) / s + Real.log (a j) + Real.log (x j) * (r - 1)
  have hpow : x j ^ (r - 1) = Real.exp (Real.log (x j) * (r - 1)) := by
    rcases hr.eq_or_lt with h1 | h1
    · simp [h1]
    exact Real.rpow_def_of_pos (h.x_pos j ha (below_one hs he h1)) _
  have hw : Real.exp ((t - l) / s) * a j * x j ^ (r - 1) = Real.exp w := by
    unfold w
    rw [hpow, Real.exp_add, Real.exp_add, Real.exp_log ((h.a_nn j).lt_of_ne' ha)]
  have hid : s * w - s * Real.log (p j) =
      score s t (a j) - (l + s * Real.log (p j) + (1 - s) * Real.log (x j)) := by
    unfold w score
    rw [ite_eq_right hs.ne', mul_add, mul_add, mul_div_cancel₀ _ hs.ne']
    linear_combination -Real.log (x j) * he
  rw [hw, ← Real.exp_log hp]
  rcases (h.x_nn j).eq_or_lt with hx | hx
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hx.symm.trans_le (hy.nonneg j)))
    apply Real.exp_le_exp.mpr
    apply le_of_mul_le_mul_left _ hs
    linarith only [hid, h.log_le j ha, h.unfunded j hx.symm]
  have heq := h.log_eq j (mul_pos hp hx)
  by_cases hm : m j = 0
  · have hw' : w = Real.log (p j) := by
      apply mul_left_cancel₀ hs.ne'
      linarith only [hid, heq, hm]
    rw [hw']
  apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr (hy.at_cap j hm))
  apply Real.exp_le_exp.mpr
  apply le_of_mul_le_mul_left _ hs
  linarith only [hid, heq, h.m_nn j]

theorem Buyer.finite_demand (h : Buyer s t B T l a x p m) (hs : 0 < s)
    (hr : r ≤ 1) (he : s * (2 - r) = 1) (hy : Choice B p x m y) :
    ces r a y ≤ ces r a x := by
  have hx : r ≤ 0 → present a x := fun hr0 j ha =>
    h.x_pos j ha (below_one hs he (hr0.trans_lt zero_lt_one))
  refine ces_le h.a_nn h.likes h.x_nn hy.nonneg hx ?_
  intro hy'
  by_cases hall : ∀ j, a j ≠ 0 → m j ≠ 0
  · refine Finset.sum_le_sum fun j _ => ?_
    by_cases ha : a j = 0
    · simp [ha]
    exact mul_le_mul_of_nonneg_left
      (part_mono hr (h.x_nn j) (hy.nonneg j) (fun h0 => hx h0 j ha)
        (fun h0 => hy' h0 j ha) (hy.at_cap j (hall j ha))) (h.a_nn j)
  obtain ⟨i, hi⟩ := not_forall.mp hall
  obtain ⟨hai, hmi⟩ := not_imp.mp hi
  have hb := h.binds hai (not_ne_iff.mp hmi)
  let k := Real.exp ((t - l) / s)
  have hk : 0 < k := Real.exp_pos _
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  apply le_of_mul_le_mul_left _ hk
  rw [mul_zero, Finset.mul_sum]
  calc
    _ ≤ ∑ j, p j * (y j - x j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases ha : a j = 0
      · simp [ha, h.unsupported j ha]
      have ht := part_tangent hr (h.x_nn j) (hy.nonneg j)
        (fun h1 => h.x_pos j ha (below_one hs he h1)) (fun h0 => hy' h0 j ha)
      rw [← mul_sub, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_left ht (mul_nonneg hk.le (h.a_nn j))).trans ?_
      rw [← mul_assoc]
      exact h.finite_marginal hs hr he hy j
    _ = charge p y - charge p x := by simp only [charge, mul_sub, Finset.sum_sub_distrib]
    _ ≤ 0 := sub_nonpos.mpr (hy.cost.trans_eq hb.symm)

end CappedCES
end

/-! Demand for perfect complements. -/
noncomputable section
namespace CappedCES

variable {J : Type} [Fintype J]

private def liked (a : J → ℝ) : Finset J :=
  Finset.univ.filter fun j => a j ≠ 0

/-- Minimum fulfillment ratio among liked projects, or zero if there are none. -/
def leontief (a x : J → ℝ) : ℝ := by
  classical
  exact if ha : (liked a).Nonempty then (liked a).inf' ha (fun j => x j / a j) else 0

private theorem leontief_le {a y : J → ℝ} {j : J} (ha : a j ≠ 0) :
    leontief a y ≤ y j / a j := by
  have hj : j ∈ liked a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  rw [leontief, dite_eq_left (show (liked a).Nonempty from ⟨j, hj⟩)]
  exact Finset.inf'_le _ hj

theorem Buyer.leontief_demand {t B T l : ℝ} {a x p m y : J → ℝ}
    (h : Buyer 0 t B T l a x p m) (hy : Choice B p x m y) :
    leontief a y ≤ leontief a x := by
  classical
  obtain ⟨i, hi⟩ := h.likes
  have ha : (liked a).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' ha (fun j => x j / a j)
  have hak : a k ≠ 0 := (Finset.mem_filter.mp hk).2
  have hak' : 0 < a k := lt_of_le_of_ne (h.a_nn k) hak.symm
  have value : leontief a x = x k / a k := by
    rw [leontief, dite_eq_left ha, hmin]
  rw [value]
  by_cases hm : m k ≠ 0
  · exact (leontief_le hak).trans (div_le_div_of_nonneg_right (hy.at_cap k hm) (h.a_nn k))
  have hmk := not_ne_iff.mp hm
  have tight := h.binds hak hmk
  have hxk := h.x_pos k hak zero_lt_one
  have lower := h.log_le k hak
  simp [score, hmk] at lower
  by_contra! improve
  -- A strict improvement must raise every positively priced coordinate.
  have raise : ∀ j, 0 < p j → x j < y j := by
    intro j hp
    have haj : a j ≠ 0 := fun hz => hp.ne' (h.unsupported j hz)
    have haj' : 0 < a j := lt_of_le_of_ne (h.a_nn j) haj.symm
    have hxj := h.x_pos j haj zero_lt_one
    have eq := h.log_eq j (mul_pos hp hxj)
    simp [score] at eq
    have bound : x j / a j ≤ x k / a k := by
      apply (Real.log_le_log_iff (div_pos hxj haj') (div_pos hxk hak')).mp
      rw [Real.log_div hxj.ne' haj, Real.log_div hxk.ne' hak]
      linarith only [lower, eq, h.m_nn j]
    exact (div_lt_div_iff_of_pos_right haj').mp
      (bound.trans_lt (improve.trans_le (leontief_le haj)))
  have paid : ∃ j, 0 < p j := by
    by_contra! hp
    have hn : charge p x ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hp j) (h.x_nn j)
    exact h.budget_pos.not_ge (tight ▸ hn)
  obtain ⟨j, hp⟩ := paid
  have more : charge p x < charge p y := by
    apply Finset.sum_lt_sum
    · intro i _
      rcases (h.p_nn i).eq_or_lt with hz | hpos
      · simp [← hz]
      exact (mul_lt_mul_of_pos_left (raise i hpos) hpos).le
    exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (raise j hp) hp⟩
  exact more.not_ge (hy.cost.trans_eq tight.symm)

end CappedCES
end

/-! The program and its interpretation for the original public goods. -/
noncomputable section
namespace CappedCES
namespace Market

variable {I J : Type} [Fintype I] [Fintype J]

def utility (M : Market I J) (i : I) (x : J → ℝ) : ℝ :=
  match M.exponent i with
  | some r => ces r (M.coef i) x
  | none => leontief (M.coef i) x

/-- Only the common allocation is subject to the overall budget.
A participant's alternatives use the original caps and personal prices. -/
structure Equilibrium (M : Market I J) (x : J → ℝ) (p : I → J → ℝ) : Prop where
  permitted : M.box x
  resources : (∑ j, x j) ≤ M.money
  nonneg : ∀ i j, 0 ≤ p i j
  unsupported : ∀ i j, M.coef i j = 0 → p i j = 0
  affordable : ∀ i, charge (p i) x ≤ M.budget i
  demanded : ∀ i y, M.box y → charge (p i) y ≤ M.budget i → M.utility i y ≤ M.utility i x
  prices : ∀ j, (∑ i, p i j) ≤ 1
  funded : ∀ j, 0 < x j → (∑ i, p i j) = 1

theorem equilibrium {M : Market I J} {t : I → ℝ} {b p : I → J → ℝ}
    {l : I → ℝ} {m : J → ℝ} (ht : M.normalized t)
    (h : Certificate M.scale M.coef (M.data t) M.budget M.limit b p l m) :
    M.Equilibrium (total b) p := by
  refine ⟨in_box h.mem, cost_bound h.mem, h.p_mem.1, h.p_mem.2,
    fun i => (buyer ht h i).affordable, ?_, h.price_sum, ?_⟩
  · intro i y hy hc
    have hb := buyer ht h i
    have hchoice := choice h i hy hc
    cases he : M.exponent i with
    | none =>
      have he' : M.scale i = 0 := by simp [scale, he]
      rw [he'] at hb
      simpa only [utility, he] using hb.leontief_demand hchoice
    | some r =>
      obtain ⟨hs, _, hr⟩ := M.scale_eq he
      simpa only [utility, he] using hb.finite_demand hs (M.power i r he) hr hchoice
  · intro j hx
    apply mul_right_cancel₀ hx.ne'
    rw [Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun i _ => h.paid i j

/-- On the finite domain of the objective, admissibility is convex and
the objective satisfies the two-point convexity inequality. -/
def IsConvexProgram (M : Market I J) (t : I → ℝ) : Prop :=
  ∀ (b q b' q' : I → J → ℝ) (l l' : I → ℝ) (m m' : J → ℝ) (u v : ℝ),
    Allowed M.scale M.coef (M.data t) M.budget M.limit b q l m →
    Allowed M.scale M.coef (M.data t) M.budget M.limit b' q' l' m' →
    0 ≤ u → 0 ≤ v → u + v = 1 →
    Allowed M.scale M.coef (M.data t) M.budget M.limit
      (u • b + v • b') (u • q + v • q') (u • l + v • l') (u • m + v • m') ∧
    objective M.scale (M.data t) M.budget M.limit
      (u • b + v • b') (u • q + v • q') (u • l + v • l') (u • m + v • m') ≤
      u * objective M.scale (M.data t) M.budget M.limit b q l m +
        v * objective M.scale (M.data t) M.budget M.limit b' q' l' m'

theorem convex_program (M : Market I J) (t : I → ℝ) (ht : M.normalized t) :
    M.IsConvexProgram t ∧
    (∃ b q l m, Minimizes M.scale M.coef (M.data t) M.budget M.limit b q l m) ∧
    ∀ b q l m, Minimizes M.scale M.coef (M.data t) M.budget M.limit b q l m →
      objective M.scale (M.data t) M.budget M.limit b q l m = 0 ∧
      M.Equilibrium (total b) (priceOf b q) := by
  obtain ⟨hex, hmin⟩ := program M.bounds M.coef (M.data t) M.budget M.limit
    M.positive M.limit_pos
  refine ⟨?_, hex, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ h h' hu hv huv
    exact ⟨h.mix h' M.bounds hu hv huv, h.objective_mix h' M.bounds hu hv huv⟩
  · intro b q l m h
    obtain ⟨hz, hh⟩ := hmin b q l m h
    exact ⟨hz, equilibrium ht hh⟩

/-- An explicit shift works for every market, without assumptions on the
magnitudes of the supported coefficients or on total capacity. -/
theorem answer (M : Market I J) :
    M.IsConvexProgram M.shift ∧
    (∃ b q l m, Minimizes M.scale M.coef (M.data M.shift) M.budget M.limit b q l m) ∧
    ∀ b q l m, Minimizes M.scale M.coef (M.data M.shift) M.budget M.limit b q l m →
      objective M.scale (M.data M.shift) M.budget M.limit b q l m = 0 ∧
      M.Equilibrium (total b) (priceOf b q) :=
  M.convex_program M.shift M.shifted

end Market
end CappedCES
end

#print axioms CappedCES.Buyer.binds
#print axioms CappedCES.Market.money_pos
#print axioms CappedCES.Market.scale_eq
#print axioms CappedCES.Market.bounds
#print axioms CappedCES.Market.limit_pos
#print axioms CappedCES.Market.data_bound
#print axioms CappedCES.Market.shifted
#print axioms CappedCES.Market.total_le
#print axioms CappedCES.Market.in_box
#print axioms CappedCES.Market.buyer
#print axioms CappedCES.Market.choice
#print axioms CappedCES.ces_le
#print axioms CappedCES.part_tangent
#print axioms CappedCES.part_mono
#print axioms CappedCES.Buyer.finite_marginal
#print axioms CappedCES.Buyer.finite_demand
#print axioms CappedCES.Buyer.leontief_demand
#print axioms CappedCES.Market.equilibrium
#print axioms CappedCES.Market.convex_program
#print axioms CappedCES.Market.answer
