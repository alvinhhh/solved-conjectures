import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace XuBerger
open Set

/-- Three successive quantiles, each with the same mass. -/
structure Row where
  low : ℝ
  mid : ℝ
  high : ℝ

variable {n : ℕ}

/-- The quantile list reads left to right within a row and then top to bottom. -/
def Ordered (X : Fin n → Row) : Prop :=
  (∀ i, (X i).low ≤ (X i).mid ∧ (X i).mid ≤ (X i).high) ∧
  ∀ i j, i < j → (X i).high ≤ (X j).low

def score (X : Fin n → Row) (f : ℝ → ℝ) : ℝ :=
  ∑ i, (f (X i).low + f (X i).mid + f (X i).high)

def Below (X Y : Fin n → Row) : Prop :=
  ∀ f : ℝ → ℝ, ConvexOn ℝ univ f → score X f ≤ score Y f

def repeatRow (z : Fin n → ℝ) (i : Fin n) : Row := ⟨z i, z i, z i⟩

def error (r : ℝ) (x : Row) (z : ℝ) : ℝ :=
  |x.low - z| ^ r + |x.mid - z| ^ r + |x.high - z| ^ r

/-- The sum is 3n times the r-th power of the quantile distance. -/
def Best (r : ℝ) (X : Fin n → Row) (z : Fin n → ℝ) : Prop :=
  Monotone z ∧ ∀ y : Fin n → ℝ, Monotone y →
    ∑ i, error r (X i) (z i) ≤ ∑ i, error r (X i) (y i)

def wings (n : ℕ) (a b c : ℝ) (i : Fin (n+2)) : Row :=
  if i = 0 then ⟨-c, -b, -a⟩
  else if i = Fin.last (n+1) then ⟨a,b,c⟩ else ⟨0,0,0⟩

def pair (n : ℕ) (x : ℝ) (i : Fin (n+2)) : ℝ :=
  if i = 0 then -x else if i = Fin.last (n+1) then x else 0

theorem ordered_wings (n : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) :
    Ordered (wings n a b c) := by
  constructor
  · intro i
    unfold wings
    split_ifs <;> simp [hb, hc]
  · intro i j hij
    have hj : j ≠ 0 := by
      intro hj
      rw [hj] at hij
      exact (not_lt_of_ge (Fin.zero_le i)) hij
    have hi : i ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]; omega
    simp only [wings, ite_eq_right hi, ite_eq_right hj]
    split_ifs <;> dsimp <;> linarith

theorem repeat_pair (n : ℕ) (x : ℝ) : repeatRow (pair n x) = wings n x x x := by
  funext i
  unfold repeatRow pair wings
  split_ifs <;> rfl

theorem pair_mono (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : Monotone (pair n x) := by
  intro i j hij
  rcases hij.eq_or_lt with he | hl
  · rw [he]
  · have h := (ordered_wings n hx le_rfl le_rfl).2 i j hl
    rw [← repeat_pair] at h
    exact h

theorem score_wings (n : ℕ) (a b c : ℝ) (f : ℝ → ℝ) :
    score (wings n a b c) f =
    f (-c) + f (-b) + f (-a) + (f a + f b + f c) + n * (3 * f 0) := by
  let g : Fin (n+2) → ℝ := fun i =>
    (if i = 0 then f (-c) + f (-b) + f (-a) - 3 * f 0 else 0) +
    (if i = Fin.last (n+1) then f a + f b + f c - 3 * f 0 else 0) +
    3 * f 0
  have h : score (wings n a b c) f = ∑ i, g i := by
    apply Finset.sum_congr rfl
    intro i _
    have hz : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by simp
    unfold wings g
    by_cases hi : i = 0
    · subst i
      simp [hz]
    · simp only [ite_eq_right hi]
      split_ifs <;> dsimp <;> ring
  rw [h]
  simp [g, Finset.sum_add_distrib]
  ring


/-- Tangent line of `|z| ^ r` at a positive point, from Bernoulli's inequality. -/
private lemma tangent {r a : ℝ} (hr : 1 < r) (ha : 0 < a) (z : ℝ) :
    a ^ r + r * a ^ (r - 1) * (z - a) ≤ |z| ^ r := by
  have hs : -1 ≤ |z| / a - 1 := by
    have : 0 ≤ |z| / a := by positivity
    linarith
  have hB := one_add_mul_self_le_rpow_one_add hs hr.le
  have h1 : 1 + (|z| / a - 1) = |z| / a := by ring
  have hpos : 0 < a ^ r := Real.rpow_pos_of_pos ha r
  rw [h1, Real.div_rpow (abs_nonneg z) ha.le, le_div_iff₀ hpos] at hB
  have hK : a ^ r = a ^ (r - 1) * a := by
    rw [Real.rpow_sub_one ha.ne']
    field_simp
  have hKpos : 0 < a ^ (r - 1) := Real.rpow_pos_of_pos ha _
  have h2 : (1 + r * (|z| / a - 1)) * a ^ r = a ^ r + r * a ^ (r - 1) * (|z| - a) := by
    rw [hK]
    field_simp
  have h3 : r * a ^ (r - 1) * (z - a) ≤ r * a ^ (r - 1) * (|z| - a) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self z])
      (mul_nonneg (by linarith) hKpos.le)
  linarith

/-- A positive splitting of `1` with prescribed ratio, weighted by `2`. -/
private lemma split {r : ℝ} (hr : 1 < r) :
    ∃ t : ℝ, 0 < t ∧ (2 < r → t < 2) ∧ (r < 2 → 2 < t) ∧
      (t / (1 + t)) ^ (r - 1) = 2 * (1 / (1 + t)) ^ (r - 1) := by
  have hp : 0 < r - 1 := by linarith
  have ht : (0 : ℝ) < 2 ^ (r - 1)⁻¹ := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨2 ^ (r - 1)⁻¹, ht, fun h => ?_, fun h => ?_, ?_⟩
  · have h1 : (r - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
  · have h1 : 1 < (r - 1)⁻¹ := (one_lt_inv₀ hp).2 (by linarith)
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
  · rw [Real.div_rpow ht.le (by linarith), Real.div_rpow zero_le_one (by linarith),
      Real.rpow_inv_rpow (by norm_num) hp.ne', Real.one_rpow]
    ring

/-- With `x + y = 1` and the first-order condition, `x` minimizes `|z|^r + 2|1-z|^r`. -/
private lemma weighted {r x y : ℝ} (hr : 1 < r) (hx : 0 < x) (hy : 0 < y)
    (hxy : x + y = 1) (h : x ^ (r - 1) = 2 * y ^ (r - 1)) (z : ℝ) :
    x ^ r + 2 * y ^ r ≤ |z| ^ r + 2 * |1 - z| ^ r := by
  have h1 := tangent hr hx z
  have h2 := tangent hr hy (1 - z)
  have h3 : r * x ^ (r - 1) * (z - x) + 2 * (r * y ^ (r - 1) * (1 - z - y)) = 0 := by
    rw [h, show y = 1 - x by linarith]
    ring
  linarith

theorem center {r : ℝ} (hr : 1 < r) (hne : r ≠ 2) :
    ∃ b c : ℝ, (b = 0 ∨ b = 1) ∧ 0 < c ∧ c < (b + 1) / 3 ∧
      ∀ z : ℝ, |c| ^ r + |b - c| ^ r + |1 - c| ^ r ≤ |z| ^ r + |b - z| ^ r + |1 - z| ^ r := by
  obtain ⟨t, ht, hlt, hgt, hfoc⟩ := split hr
  have h1t : 0 < 1 + t := by linarith
  have hx : 0 < t / (1 + t) := by positivity
  have hy : 0 < 1 / (1 + t) := by positivity
  have hxy : t / (1 + t) + 1 / (1 + t) = 1 := by
    field_simp
    ring
  have hw := weighted hr hx hy hxy hfoc
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨0, 1 / (1 + t), Or.inl rfl, hy, ?_, fun z => ?_⟩
    · rw [div_lt_div_iff₀ h1t (by norm_num)]
      linarith [hgt h]
    · have hz := hw (1 - z)
      have e1 : 1 - 1 / (1 + t) = t / (1 + t) := by linarith
      rw [show 1 - (1 - z) = z by ring] at hz
      rw [e1, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_pos hx, abs_of_pos hy]
      linarith
  · refine ⟨1, t / (1 + t), Or.inr rfl, hx, ?_, fun z => ?_⟩
    · rw [div_lt_div_iff₀ h1t (by norm_num)]
      linarith [hlt h]
    · have hz := hw z
      have e1 : 1 - t / (1 + t) = 1 / (1 + t) := by linarith
      rw [e1, abs_of_pos hx, abs_of_pos hy]
      linarith


private theorem jensen_three {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (a b c : ℝ) :
    3 * f ((a + b + c) / 3) ≤ f a + f b + f c := by
  have h := hf.2 (mem_univ a) (mem_univ b)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have h' := hf.2 (mem_univ (1/2 * a + 1/2 * b)) (mem_univ c)
    (show (0 : ℝ) ≤ 2/3 by norm_num) (show (0 : ℝ) ≤ 1/3 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h h'
  rw [show (a + b + c)/3 = 2/3 * (1/2 * a + 1/2 * b) + 1/3 * c by ring]
  linarith

theorem mean_below (n : ℕ) (b : ℝ) :
    Below (wings n ((b+1)/3) ((b+1)/3) ((b+1)/3)) (wings n 0 b 1) := by
  intro f hf
  rw [score_wings, score_wings]
  have hl := jensen_three hf (-1) (-b) (-0)
  have hr := jensen_three hf 0 b 1
  rw [show (-1 + -b + -0) / 3 = -((b+1)/3) by ring] at hl
  rw [zero_add] at hr
  linarith

private theorem shrink {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {c m : ℝ} (hc : 0 < c) (hcm : c < m) : f (-c) + f c ≤ f (-m) + f m := by
  have hm := hc.trans hcm
  let p := c/m
  have hp : 0 ≤ p := (div_pos hc hm).le
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr ((div_le_one hm).mpr hcm.le)
  have h1 := hf.2 (mem_univ (-m)) (mem_univ 0) hp hq (by ring)
  have h2 := hf.2 (mem_univ m) (mem_univ 0) hp hq (by ring)
  have h3 := hf.2 (mem_univ (-m)) (mem_univ m)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, add_zero] at h1 h2 h3
  rw [show 1/2 * -m + 1/2 * m = 0 by ring] at h3
  have he : p * m = c := div_mul_cancel₀ _ hm.ne'
  rw [mul_neg, he] at h1
  rw [he] at h2
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 hq]

theorem inward (n : ℕ) {c m : ℝ} (hc : 0 < c) (hcm : c < m) :
    Below (repeatRow (pair n c)) (repeatRow (pair n m)) ∧
    ¬ Below (repeatRow (pair n m)) (repeatRow (pair n c)) := by
  rw [repeat_pair, repeat_pair]
  constructor
  · intro f hf
    rw [score_wings, score_wings]
    linarith only [shrink hf hc hcm]
  · intro h
    have ha : ConvexOn ℝ (univ : Set ℝ) (fun x : ℝ => |x|) := by
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb _
      simp only [smul_eq_mul]
      exact (abs_add_le (a*x) (b*y)).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have he := h _ ha
    rw [score_wings, score_wings] at he
    simp only [abs_neg, abs_of_pos hc, abs_of_pos (hc.trans hcm)] at he
    linarith only [he, hcm]


private lemma constant_opt {r : ℝ} (hr : 1 < r) (x z : ℝ) :
    error r ⟨x,x,x⟩ x ≤ error r ⟨x,x,x⟩ z := by
  have hr' : r ≠ 0 := by linarith
  simp only [error, sub_self, abs_zero, Real.zero_rpow hr', add_zero]
  positivity

private theorem reflected {r b c : ℝ} (h : ∀ z : ℝ,
    |c| ^ r + |b-c| ^ r + |1-c| ^ r ≤ |z| ^ r + |b-z| ^ r + |1-z| ^ r)
    (z : ℝ) :
    error r ⟨-1,-b,-0⟩ (-c) ≤ error r ⟨-1,-b,-0⟩ z := by
  have he := h (-z)
  have H (a x : ℝ) : |-a - x| = |a - -x| := by
    rw [← abs_neg (-a - x), show -(-a - x) = a - -x by ring]
  simp only [error, H, neg_neg, zero_sub, abs_neg]
  simp only [abs_neg] at he
  linarith only [he]

theorem best_wings (n : ℕ) {r b c : ℝ} (hr : 1 < r) (hc : 0 < c)
    (h : ∀ z : ℝ, |c| ^ r + |b-c| ^ r + |1-c| ^ r ≤
        |z| ^ r + |b-z| ^ r + |1-z| ^ r) :
    Best r (wings n 0 b 1) (pair n c) := by
  refine ⟨pair_mono n hc.le, fun y _ => Finset.sum_le_sum fun i _ => ?_⟩
  unfold wings pair
  split_ifs
  · exact reflected h (y i)
  · simpa only [error, zero_sub, abs_neg] using h (y i)
  · exact constant_opt hr 0 (y i)

theorem best_pair (n : ℕ) {r m : ℝ} (hr : 1 < r) (hm : 0 ≤ m) :
    Best r (repeatRow (pair n m)) (pair n m) :=
  ⟨pair_mono n hm, fun y _ => Finset.sum_le_sum fun i _ =>
    constant_opt hr (pair n m i) (y i)⟩

/-- At every target size n+2, a strict reversal in convex order between optimal
equal-weight approximations of sorted empirical laws with 3(n+2) entries. -/
theorem reversal (n : ℕ) {r : ℝ} (hr : 1 < r) (hne : r ≠ 2) :
    ∃ (X Y : Fin (n+2) → Row) (x y : Fin (n+2) → ℝ),
      Ordered X ∧ Ordered Y ∧ Below X Y ∧
      Best r X x ∧ Best r Y y ∧
      Below (repeatRow y) (repeatRow x) ∧ ¬ Below (repeatRow x) (repeatRow y) := by
  obtain ⟨b,c,hb,hc,hlt,h⟩ := center hr hne
  let m := (b+1)/3
  have hm : 0 ≤ m := (hc.trans hlt).le
  have h1 : 0 ≤ b ∧ b ≤ 1 := by rcases hb with rfl | rfl <;> norm_num
  refine ⟨repeatRow (pair n m), wings n 0 b 1, pair n m, pair n c, ?_,
    ordered_wings n le_rfl h1.1 h1.2, ?_, best_pair n hr hm, best_wings n hr hc h,
    inward n hc hlt⟩
  · rw [repeat_pair]
    exact ordered_wings n hm le_rfl le_rfl
  · rw [repeat_pair]
    exact mean_below n b


private theorem strict_distance {r x y : ℝ} (hr : 1 < r) (hne : x ≠ y) (z : ℝ) :
    2 * |z - (x+y)/2| ^ r < |z-x| ^ r + |z-y| ^ r := by
  have hp : 0 < r := one_pos.trans hr
  by_cases h : |z-x| = |z-y|
  · have he : z - x = -(z-y) := (abs_eq_abs.mp h).resolve_left (by intro hv; apply hne; linarith)
    have hpos : 0 < |z-y| := abs_pos.mpr (by intro hv; apply hne; linarith)
    rw [show z - (x+y)/2 = 0 by linarith, abs_zero, Real.zero_rpow hp.ne', h]
    linarith only [Real.rpow_pos_of_pos hpos r]
  · have hh : |z-(x+y)/2| ≤ (1/2)*|z-x|+(1/2)*|z-y| := by
      rw [show z-(x+y)/2 = ((z-x)+(z-y))/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith only [abs_add_le (z-x) (z-y)]
    have hd := Real.rpow_le_rpow (abs_nonneg _) hh hp.le
    have hconv := (strictConvexOn_rpow hr).2
      (show |z-x| ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (abs_nonneg (z-x)))
      (show |z-y| ∈ Ici (0:ℝ) from Set.mem_Ici.mpr (abs_nonneg (z-y))) h
      (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hconv
    linarith only [hd, hconv]

private theorem strict_row {r x y : ℝ} (hr : 1 < r) (hne : x ≠ y) (u : Row) :
    2 * error r u ((x+y)/2) < error r u x + error r u y := by
  unfold error
  linarith only [strict_distance hr hne u.low, strict_distance hr hne u.mid,
    strict_distance hr hne u.high]

/-- There is at most one best sorted tuple, even with repeated quantiles. -/
theorem best_unique {k : ℕ} {r : ℝ} (hr : 1 < r) {U : Fin k → Row}
    {x y : Fin k → ℝ} (hx : Best r U x) (hy : Best r U y) : x = y := by
  let z : Fin k → ℝ := fun i => (x i + y i)/2
  have hz : Monotone z := by
    intro i j hij
    unfold z
    linarith only [hx.1 hij, hy.1 hij]
  by_contra h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
  have hsum : (∑ j, 2 * error r (U j) (z j)) <
      ∑ j, (error r (U j) (x j) + error r (U j) (y j)) := by
    apply Finset.sum_lt_sum
    · intro j _
      by_cases he : x j = y j
      · have hzj : z j = y j := by unfold z; linarith
        rw [hzj, he, two_mul]
      · exact (strict_row hr he (U j)).le
    · exact ⟨i, Finset.mem_univ i, strict_row hr hi (U i)⟩
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  linarith only [hsum, hx.2 z hz, hy.2 z hz]


end XuBerger

#print axioms XuBerger.Row
#print axioms XuBerger.Ordered
#print axioms XuBerger.score
#print axioms XuBerger.Below
#print axioms XuBerger.repeatRow
#print axioms XuBerger.error
#print axioms XuBerger.Best
#print axioms XuBerger.wings
#print axioms XuBerger.pair
#print axioms XuBerger.ordered_wings
#print axioms XuBerger.repeat_pair
#print axioms XuBerger.pair_mono
#print axioms XuBerger.score_wings
#print axioms XuBerger.center
#print axioms XuBerger.mean_below
#print axioms XuBerger.inward
#print axioms XuBerger.best_wings
#print axioms XuBerger.best_pair
#print axioms XuBerger.reversal
#print axioms XuBerger.best_unique
