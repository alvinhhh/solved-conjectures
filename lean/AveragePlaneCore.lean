import AverageModel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace Transport.Average
open Finset

/-- Points of the affine plane, with only finite slopes used below. -/
abbrev PlanePoint (q : ℕ) := ZMod q × ZMod q

/-- A selection of k+1 parallel classes, each containing q lines. -/
abbrev PlaneLine (q k : ℕ) := Fin (k+1) × ZMod q

def planeWeight (q k : ℕ) (d : ℝ) (s : Fin (k+1)) : ℝ :=
  if s = Fin.last k then 1 - (k:ℝ)*d/q else d/q

def planeMatrix (q k : ℕ) (d : ℝ) (l : PlaneLine q k) (p : PlanePoint q) : ℝ :=
  if p.2 = (l.1.val : ZMod q)*p.1 + l.2 then planeWeight q k d l.1 else 0

private theorem incident_intercept {q k : ℕ} [NeZero q] (s : Fin (k+1)) (p : PlanePoint q)
    (b : ZMod q) : p.2 = (s.val : ZMod q)*p.1+b ↔ b = p.2-(s.val : ZMod q)*p.1 := by
  constructor <;> intro h <;> linear_combination -h

theorem planeWeight_sum {q k : ℕ} [NeZero q] (_hq : 0 < q) (d : ℝ) :
    ∑ s : Fin (k+1), planeWeight q k d s = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [planeWeight, Fin.castSucc_ne_last]
  ring

theorem planeWeight_pos {q k : ℕ} [NeZero q] {d : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hk : (k:ℝ)*d < q) (s : Fin (k+1)) : 0 < planeWeight q k d s := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  unfold planeWeight
  split_ifs
  · have := (div_lt_one hqr).mpr hk
    linarith
  · positivity

theorem planeWeight_le {q k : ℕ} [NeZero q] {d : ℝ} (hq : 0 < q)
    (hk : (q:ℝ) ≤ ((k:ℝ)+1)*d) (s : Fin (k+1)) : planeWeight q k d s ≤ d/q := by
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  unfold planeWeight
  split_ifs
  · apply (le_div_iff₀ hqr).mpr
    field_simp
    nlinarith
  · exact le_rfl

theorem planeMatrix_nonneg {q k : ℕ} [NeZero q] {d : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hk : (k:ℝ)*d < q) (l : PlaneLine q k) (p : PlanePoint q) :
    0 ≤ planeMatrix q k d l p := by
  unfold planeMatrix
  split_ifs
  · exact (planeWeight_pos hq hd hk _).le
  · exact le_rfl

theorem planeMatrix_col {q k : ℕ} [NeZero q] (hq : 0 < q) (d : ℝ) (p : PlanePoint q) :
    ∑ l : PlaneLine q k, planeMatrix q k d l p = 1 := by
  classical
  simp only [Fintype.sum_prod_type, planeMatrix, incident_intercept]
  simpa using planeWeight_sum hq d

theorem planeMatrix_row {q k : ℕ} [NeZero q] (_hq : 0 < q) (d : ℝ) (l : PlaneLine q k) :
    ∑ p : PlanePoint q, planeMatrix q k d l p = (q:ℝ)*planeWeight q k d l.1 := by
  classical
  simp [Fintype.sum_prod_type, planeMatrix]

theorem planeMatrix_row_le {q k : ℕ} [NeZero q] {d : ℝ} (hq : 0 < q)
    (hk : (q:ℝ) ≤ ((k:ℝ)+1)*d) (l : PlaneLine q k) :
    ∑ p : PlanePoint q, planeMatrix q k d l p ≤ d := by
  rw [planeMatrix_row hq]
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have := mul_le_mul_of_nonneg_left (planeWeight_le hq hk l.1) hqr.le
  simpa [mul_div_cancel₀ _ hqr.ne'] using this

private theorem plane_slope_injective {q k : ℕ} [NeZero q] (h : k+1 ≤ q)
    {s t : Fin (k+1)} (hst : (s.val : ZMod q) = (t.val : ZMod q)) : s = t := by
  apply Fin.ext
  have hs : s.val < q := lt_of_lt_of_le s.isLt h
  have ht : t.val < q := lt_of_lt_of_le t.isLt h
  have := congrArg ZMod.val hst
  simpa [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht] using this

theorem planeMatrix_free {q k : ℕ} [NeZero q] [Fact q.Prime] (hk : k+1 ≤ q) (d : ℝ) :
    Free (planeMatrix q k d) := by
  intro l l' p p' hll hpp h1 h2 h3 h4
  have inc {l : PlaneLine q k} {p : PlanePoint q}
      (h : 0 < planeMatrix q k d l p) : p.2 = (l.1.val : ZMod q)*p.1+l.2 := by
    by_contra hn
    simp [planeMatrix, hn] at h
  have e1 := inc h1
  have e2 := inc h2
  have e3 := inc h3
  have e4 := inc h4
  have hx : p.1 ≠ p'.1 := by
    intro hx
    apply hpp
    exact Prod.ext hx (by rw [e1, e3, hx])
  have e : ((l.1.val : ZMod q)-(l'.1.val : ZMod q))*(p.1-p'.1) = 0 := by
    linear_combination -e1 + e3 + e4 - e2
  have es : (l.1.val : ZMod q) = (l'.1.val : ZMod q) :=
    sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hx))
  have el := plane_slope_injective hk es
  apply hll
  exact Prod.ext el (by rw [es] at e1; exact add_left_cancel (e1.symm.trans e4))

theorem planeMatrix_degree {q k : ℕ} [NeZero q] {d : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hk : (k:ℝ)*d < q) (p : PlanePoint q) : colDegree (planeMatrix q k d) p = k+1 := by
  classical
  unfold colDegree
  have hi (l : PlaneLine q k) : 0 < planeMatrix q k d l p ↔
      l.2 = p.2-(l.1.val : ZMod q)*p.1 := by
    by_cases hi : l.2 = p.2-(l.1.val : ZMod q)*p.1
    · simp [planeMatrix, hi, planeWeight_pos hq hd hk l.1]
    · simp [planeMatrix, incident_intercept, hi]
  simp_rw [hi]
  simp only [card_filter, Fintype.sum_prod_type, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem planeMatrix_edges {q k : ℕ} [NeZero q] {d : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hk : (k:ℝ)*d < q) : edges (planeMatrix q k d) = (k+1)*q^2 := by
  simp [edges, planeMatrix_degree hq hd hk, Fintype.card_prod, ZMod.card, pow_two, mul_comm]

theorem planeMatrix_slack {q k : ℕ} [NeZero q] {d : ℝ} (hq : 0 < q) :
    (univ.filter fun l : PlaneLine q k => ∑ p, planeMatrix q k d l p < d).card ≤ q := by
  classical
  have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have hs : (univ.filter fun l : PlaneLine q k => ∑ p, planeMatrix q k d l p < d) ⊆
      univ.filter fun l : PlaneLine q k => l.1 = Fin.last k := by
    intro l hl
    have hl' := (mem_filter.mp hl).2
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra he
    rw [planeMatrix_row hq, planeWeight, ite_eq_right he] at hl'
    have heq : (q:ℝ)*(d/q) = d := mul_div_cancel₀ _ hqr
    linarith
  refine (card_le_card hs).trans_eq ?_
  simp only [card_filter, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, ZMod.card,
    smul_eq_mul, mul_one]

end Transport.Average
