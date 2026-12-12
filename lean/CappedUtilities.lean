import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The capped public-goods program of Kroer and Peters, §5.1, Program (16).
A zero valuation is represented by an entry fixed at zero. Real.log 0 = 0,
so the entropy summand takes its continuous value at a zero contribution. -/
noncomputable section
namespace CapProgram

variable {I J : Type} [Fintype I] [Fintype J]

def spend (b : I → J → ℝ) (i : I) := ∑ j, b i j
def fund (b : I → J → ℝ) (j : J) := ∑ i, b i j

def utility (v b : I → J → ℝ) (i : I) := ∑ j, v i j * fund b j

def payoff (v a x : ℝ) := a * (Real.log v - Real.log (a / x))
def objective (v b : I → J → ℝ) := ∑ j, ∑ i, payoff (v i j) (b i j) (fund b j)

structure Data (v : I → J → ℝ) (B : I → ℝ) (C : J → ℝ) : Prop where
  scaled : ∀ i j, v i j = 0 ∨ 1 < v i j
  budget : ∀ i, 0 < B i
  cap : ∀ j, 0 < C j

structure Feasible (v : I → J → ℝ) (B : I → ℝ) (C : J → ℝ) (b : I → J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ b i j
  support : ∀ i j, v i j = 0 → b i j = 0
  rows : ∀ i, spend b i ≤ B i
  cols : ∀ j, fund b j ≤ C j

structure Optimal (v : I → J → ℝ) (B : I → ℝ) (C : J → ℝ) (b : I → J → ℝ) : Prop
    extends Feasible v B C b where
  best : ∀ a, Feasible v B C a → objective v a ≤ objective v b

def midpoint (b c : I → J → ℝ) (i : I) (j : J) := (b i j + c i j) / 2

variable {v b c : I → J → ℝ} {B : I → ℝ} {C : J → ℝ}

omit [Fintype J] in
theorem fund_mid (b c : I → J → ℝ) (j : J) :
    fund (midpoint b c) j = (fund b j + fund c j) / 2 := by
  simp only [fund, midpoint, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]

omit [Fintype I] in
theorem spend_mid (b c : I → J → ℝ) (i : I) :
    spend (midpoint b c) i = (spend b i + spend c i) / 2 := by
  simp only [spend, midpoint, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]

theorem Feasible.mid (hb : Feasible v B C b) (hc : Feasible v B C c) :
    Feasible v B C (midpoint b c) where
  nonneg i j := div_nonneg (add_nonneg (hb.nonneg i j) (hc.nonneg i j)) (by norm_num)
  support i j h := by simp [midpoint, hb.support i j h, hc.support i j h]
  rows i := by rw [spend_mid]; linarith [hb.rows i, hc.rows i]
  cols j := by rw [fund_mid]; linarith [hb.cols j, hc.cols j]

theorem Feasible.entry_le (hb : Feasible v B C b) (i : I) (j : J) : b i j ≤ fund b j :=
  Finset.single_le_sum (f := fun k => b k j) (fun k _ => hb.nonneg k j) (Finset.mem_univ i)

theorem Feasible.fund_nonneg (hb : Feasible v B C b) (j : J) : 0 ≤ fund b j :=
  Finset.sum_nonneg (fun i _ => hb.nonneg i j)
end CapProgram
end

/-! ## Equality in the midpoint inequality -/

noncomputable section
namespace CapProgram

private def gap (a x p : ℝ) :=
  a * (Real.log (a / x) - Real.log p) - (a - x * p)

/-- The logarithm inequality with its equality case, including a zero entry. -/
private lemma gap_bound {a x p : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hp : 0 ≤ p)
    (hs : 0 < a → 0 < p) :
    0 ≤ gap a x p ∧ (gap a x p = 0 → a = x * p) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    have hxp := mul_nonneg hax hp
    unfold gap
    constructor
    · linarith
    · intro he
      linarith
  have hx := h.trans_le hax
  have hq := div_pos h hx
  have ht := div_pos (hs h) hq
  by_cases he : p / (a / x) = 1
  · have hep := (div_eq_one_iff_eq hq.ne').mp he
    have hae : a = x * p := by rw [hep, mul_div_cancel₀ _ hx.ne']
    refine ⟨?_, fun _ => hae⟩
    unfold gap
    rw [← hae, hep, sub_self, mul_zero, sub_self, sub_self]
  have hlt := mul_lt_mul_of_pos_right (Real.log_lt_sub_one_of_pos ht he) h
  rw [Real.log_div (hs h).ne' hq.ne', div_div_eq_mul_div, sub_mul (p * x / a) 1 a, div_mul_cancel₀ _ h.ne'] at hlt
  have hpos : 0 < gap a x p := by
    unfold gap
    linarith only [hlt]
  exact ⟨hpos.le, fun hz => (hpos.ne' hz).elim⟩

/-- At a midpoint, the two linear corrections in the logarithm bounds
cancel entry by entry. This also works when the entire column is zero. -/
private lemma payoff_bound {a b x y d z : ℝ} (v : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hax : a ≤ x) (hby : b ≤ y)
    (hd : d = (a + b) / 2) (hz : z = (x + y) / 2) :
    let e := 2 * payoff v d z - payoff v a x - payoff v b y
    0 ≤ e ∧ (e = 0 → a * z = d * x) := by
  dsimp only
  have hd0 : 0 ≤ d := by linarith
  have hdz : d ≤ z := by linarith
  have hp := div_nonneg hd0 (hd0.trans hdz)
  have hrec : d / z * z = d := by
    by_cases h : z = 0
    · have hd' : d = 0 := by linarith
      simp [hd']
    exact div_mul_cancel₀ _ h
  have hsa : 0 < a → 0 < d / z := fun h => div_pos (by linarith) (by linarith)
  have hsb : 0 < b → 0 < d / z := fun h => div_pos (by linarith) (by linarith)
  have ga := gap_bound ha hax hp hsa
  have gb := gap_bound hb hby hp hsb
  have hcancel : (a - x * (d / z)) + (b - y * (d / z)) = 0 := by
    calc
      _ = (a + b) - (d / z) * (x + y) := by ring
      _ = 2 * d - 2 * (d / z * z) := by rw [hd, hz]; ring
      _ = 0 := by rw [hrec, sub_self]
  have hid : 2 * payoff v d z - payoff v a x - payoff v b y =
      gap a x (d / z) + gap b y (d / z) := by
    calc
      _ = gap a x (d / z) + gap b y (d / z) + ((a - x * (d / z)) + (b - y * (d / z))) := by
        unfold payoff gap
        rw [hd]
        ring
      _ = _ := by rw [hcancel, add_zero]
  rw [hid]
  refine ⟨add_nonneg ga.1 gb.1, fun he => ?_⟩
  have hea := ga.2 (by linarith only [ga.1, gb.1, he])
  rw [hea, mul_assoc, hrec, mul_comm]

variable {I J : Type} [Fintype I] [Fintype J]
variable {v b c : I → J → ℝ} {B : I → ℝ} {C : J → ℝ}

theorem optimal_mid (hb : Optimal v B C b) (hc : Optimal v B C c) :
    Optimal v B C (midpoint b c) ∧
    ∀ i j, b i j * fund (midpoint b c) j = midpoint b c i j * fund b j := by
  let m := midpoint b c
  let e := fun j i => 2 * payoff (v i j) (m i j) (fund m j) -
    payoff (v i j) (b i j) (fund b j) - payoff (v i j) (c i j) (fund c j)
  have hentry (j : J) (i : I) :
      0 ≤ e j i ∧ (e j i = 0 → b i j * fund m j = m i j * fund b j) :=
    payoff_bound (v i j) (hb.nonneg i j) (hc.nonneg i j) (hb.toFeasible.entry_le i j)
      (hc.toFeasible.entry_le i j) rfl (fund_mid b c j)
  have hcol (j : J) : 0 ≤ ∑ i, e j i := Finset.sum_nonneg fun i _ => (hentry j i).1
  have hsum : 0 ≤ ∑ j, ∑ i, e j i := Finset.sum_nonneg fun j _ => hcol j
  have hid : (∑ j, ∑ i, e j i) = 2 * objective v m - objective v b - objective v c := by
    simp only [e, objective, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hm : Feasible v B C m := hb.toFeasible.mid hc.toFeasible
  have hbm := hb.best m hm
  have hcm := hc.best m hm
  have heq : (∑ j, ∑ i, e j i) = 0 := by linarith only [hid, hsum, hbm, hcm]
  constructor
  · refine ⟨hm, fun a ha => (hb.best a ha).trans ?_⟩
    change objective v b ≤ objective v m
    linarith only [hid, heq, hcm]
  · intro i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hcol k)).mp heq j (Finset.mem_univ j)
    apply (hentry j i).2
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (hentry j k).1)).mp hj i (Finset.mem_univ i)

end CapProgram
end

/-! ## A finite lower bound for a change in one contribution -/

noncomputable section
namespace CapProgram

variable {I : Type} [Fintype I]

def col (v a : I → ℝ) := ∑ i, payoff (v i) (a i) (∑ h, a h)

private theorem entropy_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (y - x) * (1 + Real.log x) ≤ y * Real.log y - x * Real.log x := by
  rcases hy.eq_or_lt with h | h
  · subst y
    linarith
  have hd := Real.log_le_sub_one_of_pos (div_pos hx h)
  rw [Real.log_div hx.ne' h.ne'] at hd
  have hm := mul_le_mul_of_nonneg_right hd h.le
  simp only [sub_mul, div_mul_cancel₀ _ h.ne', one_mul] at hm
  linarith

private theorem col_split (v a : I → ℝ) (hx : 0 < ∑ k, a k) :
    col v a = (∑ k, a k * (Real.log (v k) - Real.log (a k))) +
      (∑ k, a k) * Real.log (∑ k, a k) := by
  rw [col, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases ha : a k = 0
  · simp [payoff, ha]
  rw [payoff, Real.log_div ha hx.ne']
  ring

variable [DecidableEq I]

private theorem entry_change (f : I → ℝ → ℝ) (a : I → ℝ) (i : I) (b : ℝ) :
    (∑ k, f k (Function.update a i b k)) - (∑ k, f k (a k)) = f i b - f i (a i) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Function.update_of_ne hki]
  · simp

theorem col_gain (v a : I → ℝ) (i : I) (t : ℝ) (ha : ∀ k, 0 ≤ a k)
    (hv : 0 < v i) (hx : 0 < ∑ k, a k) (hat : 0 < a i + t)
    (hxt : 0 < (∑ k, a k) + t) :
    t * (Real.log (v i * (∑ k, a k)) - Real.log (a i + t)) ≤
      col v (Function.update a i (a i + t)) - col v a := by
  have hsum : (∑ k, Function.update a i (a i + t) k) = (∑ k, a k) + t := by
    have h := entry_change (fun _ b => b) a i (a i + t)
    linarith
  have hnew : 0 < ∑ k, Function.update a i (a i + t) k := hsum.symm ▸ hxt
  rw [col_split _ _ hnew, col_split _ _ hx, hsum, Real.log_mul hv.ne' hx.ne']
  have hentry := entry_change (fun k b => b * (Real.log (v k) - Real.log b)) a i (a i + t)
  linarith only [hentry, entropy_tangent hx hxt.le, entropy_tangent hat (ha i)]

end CapProgram
end

/-! ## Budget exhaustion and transfers between items -/

noncomputable section
namespace CapProgram

variable {I J : Type} [Fintype I] [Fintype J] {v b : I → J → ℝ} {B : I → ℝ} {C : J → ℝ}

section
variable [DecidableEq I] [DecidableEq J]

private def shift (b : I → J → ℝ) (i : I) (j : J) (t : ℝ) (r : I) (l : J) :=
  if l = j then Function.update (fun a => b a j) i (b i j + t) r else b r l

omit [Fintype I] [Fintype J] in
private theorem shift_other {j l : J} (hl : l ≠ j) (b : I → J → ℝ) (i : I) (t : ℝ)
    (r : I) : shift b i j t r l = b r l := by
  simp [shift, hl]

omit [Fintype J] in
private theorem fund_shift (b : I → J → ℝ) (i : I) (j : J) (t : ℝ) :
    fund (shift b i j t) j = fund b j + t := by
  rw [← sub_eq_iff_eq_add', fund, fund, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [shift]
  · intro r _ hr
    simp [shift, Function.update_of_ne hr]
  · simp

omit [Fintype I] in
private theorem spend_shift (b : I → J → ℝ) (i : I) (j : J) (t : ℝ) :
    spend (shift b i j t) i = spend b i + t := by
  rw [← sub_eq_iff_eq_add', spend, spend, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [shift]
  · intro l _ hl
    simp [shift_other hl]
  · simp

private theorem Feasible.shift_entry (h : Feasible v B C b) (i : I) (j : J) (t : ℝ)
    (hv : 0 < v i j) (ha : 0 ≤ b i j + t) (hr : spend b i + t ≤ B i)
    (hc : fund b j + t ≤ C j) : Feasible v B C (shift b i j t) where
  nonneg r l := by
    by_cases hl : l = j
    · subst l
      by_cases he : r = i
      · subst r
        simpa [shift] using ha
      simpa [shift, Function.update_of_ne he] using h.nonneg r j
    simpa [shift_other hl] using h.nonneg r l
  support r l hz := by
    by_cases hl : l = j
    · subst l
      have he : r ≠ i := by rintro rfl; exact hv.ne' hz
      simpa [shift, Function.update_of_ne he] using h.support r j hz
    simpa [shift_other hl] using h.support r l hz
  rows r := by
    by_cases he : r = i
    · subst r
      rwa [spend_shift]
    have heq : shift b i j t r = b r := by
      funext l
      by_cases hl : l = j
      · subst l
        simp [shift, Function.update_of_ne he]
      exact shift_other hl b i t r
    simpa only [spend, heq] using h.rows r
  cols l := by
    by_cases hl : l = j
    · subst l
      rwa [fund_shift]
    simpa only [fund, shift_other hl] using h.cols l

private theorem gain_shift (h : Feasible v B C b) (i : I) (j : J) (t : ℝ)
    (hv : 0 < v i j) (hx : 0 < fund b j) (hat : 0 < b i j + t) :
    t * (Real.log (v i j * fund b j) - Real.log (b i j + t)) ≤
      objective v (shift b i j t) - objective v b := by
  have hxt : 0 < fund b j + t := lt_of_lt_of_le hat (add_le_add_left (h.entry_le i j) t)
  rw [objective, objective, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simpa only [col, fund, shift, ite_true] using
      col_gain (fun r => v r j) (fun r => b r j) i t (fun r => h.nonneg r j) hv hx hat hxt
  · intro l _ hl
    simp only [fund, shift_other hl, sub_self]
  · simp

end

theorem Optimal.exhaust (h : Optimal v B C b) (hd : Data v B C) (i : I) (j : J)
    (hv : 0 < v i j) (hx : 0 < fund b j) (hs : fund b j < C j) : spend b i = B i := by
  classical
  refine (h.rows i).eq_or_lt.resolve_right fun hr => ?_
  have hgap : b i j < v i j * fund b j :=
    (h.entry_le i j).trans_lt (lt_mul_of_one_lt_left hx ((hd.scaled i j).resolve_left hv.ne'))
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (sub_pos.mpr hr)
    (lt_min (sub_pos.mpr hs) (sub_pos.mpr hgap)))
  rw [lt_min_iff, lt_min_iff] at ht'
  obtain ⟨hrow, hcap, hvalue⟩ := ht'
  have ha := add_pos_of_nonneg_of_pos (h.nonneg i j) ht
  have hf := h.toFeasible.shift_entry i j t hv ha.le (by linarith) (by linarith)
  have hlog := Real.log_lt_log ha (show b i j + t < v i j * fund b j by linarith)
  exact (h.best _ hf).not_gt (sub_pos.mp
    ((mul_pos ht (sub_pos.mpr hlog)).trans_le (gain_shift h.toFeasible i j t hv hx ha)))

theorem Optimal.transfer (h : Optimal v B C b) (hd : Data v B C) (i : I) (j k : J)
    (hv : 0 < v i j) (hx : 0 < fund b j) (hs : fund b j < C j) (hk : 0 < b i k) :
    v i j * fund b j * b i k ≤ v i k * fund b k * b i j := by
  classical
  by_cases hjk : j = k
  · subst k
    exact le_rfl
  by_contra! rev
  have hvk : 0 < v i k :=
    lt_trans zero_lt_one ((hd.scaled i k).resolve_left fun hz => hk.ne' (h.support i k hz))
  have hxk := hk.trans_le (h.entry_le i k)
  have hj := mul_pos hv hx
  have hk' := mul_pos hvk hxk
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (sub_pos.mpr hs)
    (lt_min hk (div_pos (sub_pos.mpr rev) (add_pos hj hk'))))
  rw [lt_min_iff, lt_min_iff] at ht'
  obtain ⟨hcap, hsmall, hratio⟩ := ht'
  have hpos := add_pos_of_nonneg_of_pos (h.nonneg i j) ht
  have hrem : 0 < b i k + -t := by linarith
  have hlog := Real.log_lt_log (mul_pos hk' hpos)
    (show v i k * fund b k * (b i j + t) < v i j * fund b j * (b i k + -t) by
      linarith only [(lt_div_iff₀ (add_pos hj hk')).mp hratio])
  rw [Real.log_mul hk'.ne' hpos.ne', Real.log_mul hj.ne' hrem.ne'] at hlog
  have hcut := h.toFeasible.shift_entry i k (-t) hvk hrem.le
    (by linarith [h.rows i]) (by linarith [h.cols k])
  have heq : fund (shift b i k (-t)) j = fund b j := by simp only [fund, shift_other hjk]
  have hnew := hcut.shift_entry i j t hv (by rw [shift_other hjk]; exact hpos.le)
    (by rw [spend_shift]; linarith [h.rows i]) (by rw [heq]; linarith)
  have hsub := gain_shift h.toFeasible i k (-t) hvk hxk hrem
  have hadd := gain_shift hcut i j t hv (by rwa [heq]) (by rwa [shift_other hjk])
  rw [heq, shift_other hjk] at hadd
  linarith only [h.best _ hnew, hsub, hadd, mul_lt_mul_of_pos_left hlog ht]

end CapProgram
end

/-! Individual utilities in all optimal solutions of the capped program. -/

noncomputable section
namespace CapProgram

variable {I J : Type} [Fintype I] [Fintype J]
variable {v b c : I → J → ℝ} {B : I → ℝ} {C : J → ℝ}

/-- An item with two different funding levels lies strictly between both
funding bounds at the midpoint. -/
theorem changed_interior (hb : Feasible v B C b) (hc : Feasible v B C c) (j : J)
    (h : fund b j ≠ fund c j) :
    0 < fund (midpoint b c) j ∧ fund (midpoint b c) j < C j := by
  rw [fund_mid]
  rcases lt_or_gt_of_ne h with hlt | hgt <;>
    constructor <;> linarith [hb.fund_nonneg j, hc.fund_nonneg j, hb.cols j, hc.cols j]

/-- A voter valuing a positive, uncapped item pays towards that item. -/
theorem Optimal.pays (hb : Optimal v B C b) (hd : Data v B C) (i : I) (j : J)
    (hv : 0 < v i j) (hx : 0 < fund b j) (hs : fund b j < C j) : 0 < b i j := by
  refine (hb.nonneg i j).lt_of_ne fun he => ?_
  have hzero (k : J) : b i k = 0 := by
    refine (hb.nonneg i k).eq_or_lt.elim Eq.symm fun hk => ?_
    have ht := hb.transfer hd i j k hv hx hs hk
    rw [← he, mul_zero] at ht
    exact ((mul_pos (mul_pos hv hx) hk).not_ge ht).elim
  have hr := hb.exhaust hd i j hv hx hs
  simp only [spend, hzero, Finset.sum_const_zero] at hr
  exact (hd.budget i).ne hr

/-- The difference between two optimal contributions is proportional to
the difference between the two total funding levels, including at zero. -/
theorem cross (hb : Optimal v B C b) (hc : Optimal v B C c) (i : I) (j : J) :
    (b i j - c i j) * fund (midpoint b c) j =
      (fund b j - fund c j) * midpoint b c i j := by
  have h := (optimal_mid hc hb).2 i j
  have hm : midpoint c b = midpoint b c := by
    funext r l
    exact congrArg (· / 2) (add_comm (c r l) (b r l))
  rw [hm] at h
  rw [sub_mul, (optimal_mid hb hc).2 i j, h, ← mul_sub, mul_comm]

theorem unchanged (hb : Optimal v B C b) (hc : Optimal v B C c) (i : I) (j : J)
    (he : fund b j = fund c j) : b i j = c i j := by
  have h := cross hb hc i j
  rw [he, sub_self, zero_mul] at h
  rcases mul_eq_zero.mp h with hbc | hm
  · exact sub_eq_zero.mp hbc
  rw [fund_mid] at hm
  linarith [hb.nonneg i j, hc.nonneg i j, hb.entry_le i j, hc.entry_le i j]

/-- Fix a changed item j valued by i. Its value per unit of contribution
is a common conversion factor from payment differences to utility differences. -/
theorem conversion (hd : Data v B C) (hb : Optimal v B C b) (hc : Optimal v B C c)
    (i : I) (j : J) (hv : 0 < v i j) (hj : fund b j ≠ fund c j) (k : J) :
    (v i k * fund b k - v i k * fund c k) * midpoint b c i j =
      (b i k - c i k) * (v i j * fund (midpoint b c) j) := by
  by_cases he : fund b k = fund c k
  · rw [he, unchanged hb hc i k he, sub_self, sub_self, zero_mul, zero_mul]
  rcases hd.scaled i k with hz | hp
  · simp only [hz, hb.support i k hz, hc.support i k hz, zero_mul, sub_self]
  have hvk : 0 < v i k := lt_trans zero_lt_one hp
  have hm := (optimal_mid hb hc).1
  obtain ⟨hx, hs⟩ := changed_interior hb.toFeasible hc.toFeasible j hj
  obtain ⟨hy, ht⟩ := changed_interior hb.toFeasible hc.toFeasible k he
  have hr := le_antisymm
    (hm.transfer hd i k j hvk hy ht (hm.pays hd i j hv hx hs))
    (hm.transfer hd i j k hv hx hs (hm.pays hd i k hvk hy ht))
  apply mul_right_cancel₀ hy.ne'
  calc
    _ = (fund b k - fund c k) * (v i k * fund (midpoint b c) k * midpoint b c i j) := by ring
    _ = ((fund b k - fund c k) * midpoint b c i k) * (v i j * fund (midpoint b c) j) := by
      rw [hr]
      ring
    _ = _ := by rw [← cross hb hc i k]; ring

/-- For fixed scaled valuations and budgets, each voter's utility is
independent of the optimizer of Program (16). -/
theorem utility_unique (hd : Data v B C) (hb : Optimal v B C b) (hc : Optimal v B C c)
    (i : I) : utility v b i = utility v c i := by
  by_cases he : ∃ j, 0 < v i j ∧ fund b j ≠ fund c j
  · obtain ⟨j, hv, hj⟩ := he
    have hm := (optimal_mid hb hc).1
    obtain ⟨hx, hs⟩ := changed_interior hb.toFeasible hc.toFeasible j hj
    have hr := hm.exhaust hd i j hv hx hs
    rw [spend_mid] at hr
    have hsp : spend b i = spend c i := by linarith [hb.rows i, hc.rows i]
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun k _ => conversion hd hb hc i j hv hj k)
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib] at h
    change (utility v b i - utility v c i) * _ = (spend b i - spend c i) * _ at h
    rw [hsp, sub_self, zero_mul] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (hm.pays hd i j hv hx hs).ne')
  apply Finset.sum_congr rfl
  intro j _
  rcases hd.scaled i j with hz | hp
  · simp [hz]
  have hf : fund b j = fund c j := by
    by_contra hne
    exact he ⟨j, lt_trans zero_lt_one hp, hne⟩
  rw [hf]

end CapProgram
end

/-! Program (16) with both finite and infinite funding caps. -/

noncomputable section
namespace CapProgram

variable {I J : Type} [Fintype I] [Fintype J]

/-- An absent ceiling means the item has no funding constraint. -/
structure Admissible (v : I → J → ℝ) (B : I → ℝ) (C : J → Option ℝ)
    (b : I → J → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ b i j
  support : ∀ i j, v i j = 0 → b i j = 0
  rows : ∀ i, spend b i ≤ B i
  cols : ∀ j r, C j = some r → fund b j ≤ r

def Solves (v : I → J → ℝ) (B : I → ℝ) (C : J → Option ℝ) (b : I → J → ℝ) :=
  Admissible v B C b ∧ ∀ a, Admissible v B C a → objective v a ≤ objective v b

/-- A finite replacement for an infinite cap, strictly positive even when
there are no participants. It never binds under the budget constraints. -/
def ceilings (B : I → ℝ) (C : J → Option ℝ) (j : J) :=
  (C j).getD ((∑ i, B i) + 1)

variable {v b c : I → J → ℝ} {B : I → ℝ} {C : J → Option ℝ}

theorem Admissible.fund_le_total (h : Admissible v B C b) (j : J) :
    fund b j ≤ ∑ i, B i := by
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (h.rows i)
  exact Finset.single_le_sum (f := b i) (fun k _ => h.nonneg i k) (Finset.mem_univ j)

theorem admissible_iff : Admissible v B C b ↔ Feasible v B (ceilings B C) b := by
  constructor
  · intro h
    refine ⟨h.nonneg, h.support, h.rows, ?_⟩
    intro j
    unfold ceilings
    cases he : C j with
    | some r => exact h.cols j r he
    | none => exact (h.fund_le_total j).trans (le_add_of_nonneg_right zero_le_one)
  · intro h
    refine ⟨h.nonneg, h.support, h.rows, ?_⟩
    intro j r he
    simpa only [ceilings, he, Option.getD_some] using h.cols j

theorem Solves.optimal (h : Solves v B C b) : Optimal v B (ceilings B C) b :=
  ⟨admissible_iff.mp h.1, fun a ha => h.2 a (admissible_iff.mpr ha)⟩

/-- The utility vector is identical for any two solutions, with an
independent choice of positive finite cap or no cap on each item. -/
theorem unique_utilities (hv : ∀ i j, v i j = 0 ∨ 1 < v i j) (hB : ∀ i, 0 < B i)
    (hC : ∀ j r, C j = some r → 0 < r) (hb : Solves v B C b) (hc : Solves v B C c) :
    utility v b = utility v c := by
  have hd : Data v B (ceilings B C) := by
    refine ⟨hv, hB, ?_⟩
    intro j
    unfold ceilings
    cases he : C j with
    | some r => exact hC j r he
    | none => exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hB i).le) zero_lt_one
  exact funext (utility_unique hd hb.optimal hc.optimal)

end CapProgram
end

#print axioms CapProgram.fund_mid
#print axioms CapProgram.spend_mid
#print axioms CapProgram.Feasible.mid
#print axioms CapProgram.Feasible.entry_le
#print axioms CapProgram.Feasible.fund_nonneg
#print axioms CapProgram.optimal_mid
#print axioms CapProgram.col_gain
#print axioms CapProgram.Optimal.exhaust
#print axioms CapProgram.Optimal.transfer
#print axioms CapProgram.changed_interior
#print axioms CapProgram.Optimal.pays
#print axioms CapProgram.cross
#print axioms CapProgram.unchanged
#print axioms CapProgram.conversion
#print axioms CapProgram.utility_unique
#print axioms CapProgram.Admissible.fund_le_total
#print axioms CapProgram.admissible_iff
#print axioms CapProgram.Solves.optimal
#print axioms CapProgram.unique_utilities
