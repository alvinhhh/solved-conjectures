import AtomUniform
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace LatticeAtom
open Finset

/-- k times the two CDF values at 2/k and 4/k, less four. -/
def defect (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  total k x (fun t => (if t < 2 then 1 else 0) + (if t < 4 then 1 else 0)) - 4

private def hinge (b t : ℝ) := max (b-t) 0

private lemma hinge_convex (b : ℝ) : ConvexOn ℝ Set.univ (hinge b) := by
  exact ((convexOn_const b (convex_univ (𝕜 := ℝ) (E := ℝ))).sub
    (concaveOn_id convex_univ)).sup (convexOn_const 0 convex_univ)

variable {k : ℕ} {c : ℝ} {x : ℕ → ℝ}

private lemma hinge_sum (hk : 3 ≤ k) (b : ℝ) (hb : b ≤ 6) :
    ∑ i ∈ range k, hinge b (2 * (i:ℝ)) =
      hinge b 0 + hinge b 2 + hinge b 4 := by
  rw [← sum_range_add_sum_Ico (fun i => hinge b (2 * (i:ℝ))) hk]
  have h0 : ∑ i ∈ Ico 3 k, hinge b (2*(i:ℝ)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hh : (3:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    exact max_eq_right (by linarith)
  rw [h0]
  norm_num [sum_range_succ]

private lemma h4 (t : ℕ) :
    2 * ((if t < 2 then 1 else 0 : ℝ) + (if t < 4 then 1 else 0 : ℝ)) =
      hinge 4 t + (if t = 1 then 1 else 0) + (if t = 3 then 1 else 0) := by
  by_cases h : t < 4
  · interval_cases t <;> norm_num [hinge]
  · have hr : (4:ℝ) ≤ t := by exact_mod_cast not_lt.mp h
    simp [hinge, h, max_eq_right (sub_nonpos.mpr hr), show ¬ t < 2 by omega,
      show t ≠ 1 by omega, show t ≠ 3 by omega]

private lemma h5 (t : ℕ) :
    2 * ((if t < 2 then 1 else 0 : ℝ) + (if t < 4 then 1 else 0 : ℝ)) ≤
      hinge 5 t := by
  by_cases h : t < 4
  · interval_cases t <;> norm_num [hinge]
  · simp only [ite_eq_right (show ¬ t < 2 by omega), ite_eq_right h, add_zero, mul_zero]
    exact le_max_right _ _

theorem defect_bound (hk : 3 ≤ k) (hx : Counts k c x) (ho : Ordinary k x) :
    defect k x ≤ min (c-1) (1/2) := by
  let g : ℕ → ℝ := fun t => (if t < 2 then 1 else 0) + (if t < 4 then 1 else 0)
  have hs : 2 * total k x g =
      ∑ t ∈ range (2*k-1), x t * (2 * g t) := by
    unfold total
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  change total k x g - 4 ≤ _
  apply le_min
  · have h := ho _ (hinge_convex 4)
    rw [hinge_sum hk _ (by norm_num)] at h
    have ha : total k x (fun t => hinge 4 t) ≤ 6 := by
      refine h.trans ?_
      norm_num [hinge]
    have h1 : 1 ∈ range (2*k-1) := mem_range.mpr (by omega)
    have h3 : 3 ∈ range (2*k-1) := mem_range.mpr (by omega)
    have he : 2 * total k x g = total k x (fun t => hinge 4 t) + x 1 + x 3 := by
      rw [hs]
      simp only [g, h4]
      simp only [mul_add, mul_ite, mul_one, mul_zero, sum_add_distrib, sum_ite_eq',
        ite_eq_left h1, ite_eq_left h3, total]
    linarith only [he, ha, (hx.1 1).2, (hx.1 3).2]
  · have h := ho _ (hinge_convex 5)
    rw [hinge_sum hk _ (by norm_num)] at h
    have ha : total k x (fun t => hinge 5 t) ≤ 9 := by
      refine h.trans ?_
      norm_num [hinge]
    have hu : 2 * total k x g ≤ total k x (fun t => hinge 5 t) := by
      rw [hs]
      exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h5 t) (hx.1 t).1
    linarith only [hu, ha]

theorem defect_witness (hk : 3 ≤ k) (e : ℝ) : defect k (witness k e) = e := by
  rw [defect, total_witness hk]
  have htail : (∑ i ∈ Ico 3 k,
      ((if 2*i < 2 then 1 else 0 : ℝ) + (if 2*i < 4 then 1 else 0 : ℝ))) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hh := mem_Ico.mp hi
    simp [show ¬ 2*i < 2 by omega, show ¬ 2*i < 4 by omega]
  rw [htail]
  norm_num
  ring

/-- The same maximizer works with and without the folded test from size four on. -/
theorem maximum (hk : 3 ≤ k) (hc : 1 ≤ c) :
    (∀ x : ℕ → ℝ, Counts k c x → Ordinary k x → defect k x ≤ min (c-1) (1/2)) ∧
    ∃ x : ℕ → ℝ, Counts k c x ∧ Ordinary k x ∧ (4 ≤ k → Folded k x) ∧
      defect k x = min (c-1) (1/2) ∧ (1 < c → ¬Realizable k x) := by
  let e := min (c-1) (1/2)
  have he : 0 ≤ e := le_min (by linarith) (by norm_num)
  have hs : e ≤ 1/2 := min_le_right _ _
  have hb : 1+e ≤ c := by
    have : e ≤ c-1 := min_le_left _ _
    linarith
  refine ⟨fun _ => defect_bound hk, witness k e, counts hk he hs hb, ordinary hk he hs,
    fun h => folded h he, defect_witness hk e, fun hc' => impossible hk ?_⟩
  exact lt_min (by linarith) (by norm_num)

end LatticeAtom

#print axioms LatticeAtom.defect
#print axioms LatticeAtom.defect_bound
#print axioms LatticeAtom.defect_witness
#print axioms LatticeAtom.maximum
