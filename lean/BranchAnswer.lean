import BranchFrame
import BranchMoment

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BranchOrder

open Set Filter Real
open scoped Topology

open MeasureTheory

variable (F : Frame) {A r B s : ℝ}

/-- Construction off the right edge with both parameters ordered. -/
theorem forward (h : Valid A r) (k : Valid B s) (hrs : r ≤ s) (hBA : B ≤ A) :
    Factor (branch F B s) (branch F A r) := by
  have h₁ : Segment B A := .inl ⟨k.rpos,hBA,h.small⟩
  have h₂ : Segment r s := .inl ⟨h.pos,hrs,k.rlt⟩
  have h₃ : Segment (-r) (-s) := .inr ⟨neg_le_neg hrs,neg_lt_zero.mpr h.pos⟩
  have w₁ := (F.split _ _ h₁).1
  have w₂ := (F.split _ _ h₂).1
  have w₃ := (F.split _ _ h₃).1
  let _ := w₁.prob
  let _ := w₂.prob
  let _ := w₃.prob
  let _ := (branch_law F h).prob
  let _ := (branch_law F k).prob
  refine ⟨_,unit_conv w₁ (unit_conv w₂ w₃),Measure.ext_of_charFun ?_⟩
  funext t
  have hb := F.nonzero B k.small t
  have hr := F.nonzero r h.rlt t
  have hs := F.nonzero s k.rlt t
  have hr' := F.nonzero (-r) (by linarith [h.pos]) t
  have hs' := F.nonzero (-s) (by linarith [k.pos]) t
  rw [charFun_conv,charFun_conv,charFun_conv,branch_char F h,branch_char F k,
    inc_char F h₁,inc_char F h₂,inc_char F h₃]
  field_simp

/-- Construction with the target on the right edge. -/
theorem edge (h : Valid A r) (k : Valid B s) (hrs : r ≤ s) (e : B = s) :
    Factor (branch F B s) (branch F A r) := by
  subst B
  have h₁ := seg_pos h
  have h₂ : Segment (-r) (-s) := .inr ⟨neg_le_neg hrs,neg_lt_zero.mpr h.pos⟩
  have w₁ := (F.split _ _ h₁).1
  have w₂ := (F.split _ _ h₂).1
  let _ := w₁.prob
  let _ := w₂.prob
  let _ := (branch_law F h).prob
  let _ := (branch_law F k).prob
  refine ⟨_,unit_conv w₁ w₂,Measure.ext_of_charFun ?_⟩
  funext t
  have hr := F.nonzero r h.rlt t
  have hs := F.nonzero s k.rlt t
  have hr' := F.nonzero (-r) (by linarith [h.pos]) t
  have hs' := F.nonzero (-s) (by linarith [k.pos]) t
  rw [charFun_conv,charFun_conv,branch_char F h,branch_char F k,inc_char F h₁,inc_char F h₂]
  field_simp

theorem necessary (h : Valid A r) (k : Valid B s) (hc : Cx (branch F B s) (branch F A r)) :
    B ≤ A ∨ B = s := by
  by_contra! bad
  have sb := lt_of_le_of_ne k.upper (Ne.symm bad.2)
  have hB := k.rpos
  have p : 0 < 1/B := one_div_pos.mpr hB
  have lim : ∀ x : ℝ, 1/B * x < 1 ↔ x < B := by
    intro x
    rw [one_div,inv_mul_lt_iff₀ hB,mul_one]
  have hi := (branch_moment F h p ((lim r).mpr (h.upper.trans_lt bad.1))).mpr
    ((lim A).mpr bad.1)
  have ho := cx_moment (branch_law F k) (branch_law F h) hc
    ((lt_div_iff₀ hB).mpr (by rw [one_mul]; exact k.small)) hi
  exact lt_irrefl B ((lim B).mp ((branch_moment F k p ((lim s).mpr sb)).mp ho))

/-- The exact comparison for any two points traversed from left to right. -/
theorem ordered_iff (h : Valid A r) (k : Valid B s) (hrs : r ≤ s) :
    Cx (branch F B s) (branch F A r) ↔ B ≤ A ∨ B = s := by
  refine ⟨necessary F h k, fun hcase => factor_cx (branch_law F k) ?_⟩
  exact hcase.elim (forward F h k hrs) (edge F h k hrs)

/-- Cancellation is done on characteristic functions of log-laws.
The resulting equality of measures allows a critical negative moment test. -/
theorem factor_direction (h : Valid A r) (k : Valid B s)
    (hF : Factor (branch F B s) (branch F A r)) : r ≤ s := by
  obtain ⟨κ,w,he⟩ := hF
  let _ := w.prob
  let _ := (branch_law F h).prob
  let _ := (branch_law F k).prob
  let _ := (F.law A h.small).prob
  let _ := (F.law B k.small).prob
  let _ := (F.law r h.rlt).prob
  let _ := (F.law s k.rlt).prob
  have nr : -r < 1 := by linarith [h.pos]
  have ns : -s < 1 := by linarith [k.pos]
  let _ := (F.law (-r) nr).prob
  let _ := (F.law (-s) ns).prob
  have e : κ ∗ F.base B ∗ F.base r ∗ F.base (-r) =
      F.base A ∗ F.base s ∗ F.base (-s) := by
    apply Measure.ext_of_charFun
    funext t
    have hr := F.nonzero r h.rlt t
    have hs := F.nonzero s k.rlt t
    have hr' := F.nonzero (-r) nr t
    have hs' := F.nonzero (-s) ns t
    have hn := F.nonzero (-1) (by norm_num) t
    have m := congrArg (fun μ : Measure ℝ => charFun μ t) he
    change charFun (branch F B s ∗ κ) t = charFun (branch F A r) t at m
    rw [charFun_conv,branch_char F k,branch_char F h] at m
    simp only [charFun_conv]
    field_simp at m
    linear_combination m
  by_contra! sr
  let p := -1 / r
  have hp : p < 0 := div_neg_of_neg_of_pos (by norm_num) h.pos
  have h₁ : Moment (F.base A) p := (F.moments A h.small p).mpr
    ((mul_neg_of_neg_of_pos hp h.rpos).trans zero_lt_one)
  have h₂ : Moment (F.base s) p := (F.moments s k.rlt p).mpr
    ((mul_neg_of_neg_of_pos hp k.pos).trans zero_lt_one)
  have h₃ : Moment (F.base (-s)) p := by
    apply (F.moments (-s) ns p).mpr
    rw [show p * (-s) = s / r by unfold p; ring, div_lt_one h.pos]
    exact sr
  have hm : Moment (F.base A ∗ F.base s ∗ F.base (-s)) p :=
    (moment_conv _).mpr ⟨h₁,(moment_conv _).mpr ⟨h₂,h₃⟩⟩
  rw [← e] at hm
  have bad := (F.moments (-r) nr p).mp
    ((moment_conv _).mp ((moment_conv _).mp ((moment_conv _).mp hm).2).2).2
  have eq : p * (-r) = 1 := by
    unfold p
    have hn := h.pos.ne'
    field_simp
  exact bad.ne eq

theorem factor_iff (h : Valid A r) (k : Valid B s) :
    Factor (branch F B s) (branch F A r) ↔ r ≤ s ∧ (B ≤ A ∨ B = s) := by
  refine ⟨fun hf => ⟨factor_direction F h k hf,
    necessary F h k (factor_cx (branch_law F k) hf)⟩,?_⟩
  rintro ⟨hrs,e⟩
  exact e.elim (forward F h k hrs) (edge F h k hrs)

end BranchOrder

#print axioms BranchOrder.forward
#print axioms BranchOrder.edge
#print axioms BranchOrder.necessary
#print axioms BranchOrder.ordered_iff
#print axioms BranchOrder.factor_direction
#print axioms BranchOrder.factor_iff
