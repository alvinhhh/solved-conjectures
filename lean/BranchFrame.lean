import BranchLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BranchOrder

open Set Filter Real
open scoped Topology

open MeasureTheory

/-- In reciprocal coordinates A = 1/α, the stable region above α=1 is
max (1-r) r ≤ A < 1. -/
structure Valid (A r : ℝ) : Prop where
  lower : 1-r ≤ A
  upper : r ≤ A
  small : A < 1

theorem Valid.pos {A r : ℝ} (h : Valid A r) : 0 < r := by linarith [h.lower,h.small]

theorem Valid.rpos {A r : ℝ} (h : Valid A r) : 0 < A := h.pos.trans_le h.upper

theorem Valid.rlt {A r : ℝ} (h : Valid A r) : r < 1 := h.upper.trans_lt h.small

def Segment (u v : ℝ) : Prop := 0 < u ∧ u ≤ v ∧ v < 1 ∨ v ≤ u ∧ u < 0

/-- A family of log-laws with independent increments between same-sign
parameters. For stable branches the base at v is the log of E^(-v)
normalized to mean one, and the increment is normalized Z_(u/v)^u. -/
structure Frame where
  base : ℝ → Measure ℝ
  inc : ℝ → ℝ → Measure ℝ
  law : ∀ v, v < 1 → UnitLaw (base v)
  nonzero : ∀ v, v < 1 → ∀ t, charFun (base v) t ≠ 0
  moments : ∀ v, v < 1 → ∀ p, Moment (base v) p ↔ p*v < 1
  split : ∀ u v, Segment u v →
    UnitLaw (inc u v) ∧ inc u v ∗ base u = base v

def branch (F : Frame) (A r : ℝ) := F.inc r A ∗ F.inc (-r) (-1)

variable (F : Frame) {A r B s u v : ℝ}

theorem seg_pos (h : Valid A r) : Segment r A := .inl ⟨h.pos,h.upper,h.small⟩

theorem seg_neg (h : Valid A r) : Segment (-r) (-1) :=
  .inr ⟨neg_le_neg h.rlt.le,neg_lt_zero.mpr h.pos⟩

theorem seg_lt (h : Segment u v) : u < 1 ∧ v < 1 := by
  rcases h with ⟨_,uv,hv⟩ | ⟨vu,hu⟩
  · exact ⟨uv.trans_lt hv,hv⟩
  · constructor <;> linarith

theorem branch_law (h : Valid A r) : UnitLaw (branch F A r) :=
  unit_conv (F.split _ _ (seg_pos h)).1 (F.split _ _ (seg_neg h)).1

theorem inc_char (h : Segment u v) (t : ℝ) :
    charFun (F.inc u v) t = charFun (F.base v) t / charFun (F.base u) t := by
  let _ := (F.split u v h).1.prob
  let _ := (F.law u (seg_lt h).1).prob
  rw [eq_div_iff (F.nonzero u (seg_lt h).1 t), ← charFun_conv, (F.split u v h).2]

theorem branch_char (h : Valid A r) (t : ℝ) :
    charFun (branch F A r) t =
      charFun (F.base A) t / charFun (F.base r) t *
      (charFun (F.base (-1)) t / charFun (F.base (-r)) t) := by
  let _ := (F.split _ _ (seg_pos h)).1.prob
  let _ := (F.split _ _ (seg_neg h)).1.prob
  rw [branch,charFun_conv,inc_char F (seg_pos h),inc_char F (seg_neg h)]

theorem inc_moment (h : Segment u v) {p : ℝ} (hp : p*u < 1) :
    Moment (F.inc u v) p ↔ p*v < 1 := by
  let _ := (F.split u v h).1.prob
  let _ := (F.law u (seg_lt h).1).prob
  have e := F.moments v (seg_lt h).2 p
  rw [← (F.split u v h).2, moment_conv, F.moments u (seg_lt h).1 p, and_iff_left hp] at e
  exact e

theorem branch_moment (h : Valid A r) {p : ℝ} (hp : 0 < p) (hu : p*r < 1) :
    Moment (branch F A r) p ↔ p*A < 1 := by
  let _ := (F.split _ _ (seg_pos h)).1.prob
  let _ := (F.split _ _ (seg_neg h)).1.prob
  have n : p * (-r) < 1 := by linarith [mul_pos hp h.pos]
  have n' : p * (-1) < 1 := by linarith
  rw [branch,moment_conv,inc_moment F (seg_pos h) hu,inc_moment F (seg_neg h) n,
      and_iff_left n']

end BranchOrder

#print axioms BranchOrder.Valid
#print axioms BranchOrder.Valid.pos
#print axioms BranchOrder.Valid.rpos
#print axioms BranchOrder.Valid.rlt
#print axioms BranchOrder.Segment
#print axioms BranchOrder.Frame
#print axioms BranchOrder.branch
#print axioms BranchOrder.seg_pos
#print axioms BranchOrder.seg_neg
#print axioms BranchOrder.seg_lt
#print axioms BranchOrder.branch_law
#print axioms BranchOrder.inc_char
#print axioms BranchOrder.branch_char
#print axioms BranchOrder.inc_moment
#print axioms BranchOrder.branch_moment
