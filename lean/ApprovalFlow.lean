import ApprovalBalance
import ApprovalChoice

namespace ApprovalBound
noncomputable section
open Finset

variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
    {A : I → Finset C} {μ : Masses I}

namespace Ticket
variable (T : Ticket A μ)

def volume (i : I) : ℝ := μ.val i * (T.L * utility A T.q i)

theorem volume_le (i : I) : μ.val i ≤ T.volume i :=
  le_mul_of_one_le_right (μ.pos i).le (T.cover i)

theorem volume_nonneg (i : I) : 0 ≤ T.volume i :=
  (μ.pos i).le.trans (T.volume_le i)

theorem square_eq (i : I) : μ.val i ^ 2 = T.f i * T.volume i := by
  unfold volume
  rw [sq]
  conv_lhs => rhs; rw [← T.eq_mass i]
  ring

theorem scaled_gain (W : Finset C) {c : C}
    (hg : ∀ d, d ∉ W → 0 < T.q d → gain A μ W d ≤ gain A μ W c) :
    Flow T.L⁻¹ (represented A μ W) (∑ i ∈ absent A W, T.volume i)
      (gain A μ W c) (∑ i ∈ fresh A W c, T.volume i) (∑ i ∈ fresh A W c, T.f i) := by
  refine ⟨gain_nonneg _ _ _ _, gain_rest _ _ _ _,sum_nonneg fun i _ => T.volume_nonneg i,
    sum_nonneg fun i _ => (T.f_pos i).le,?_,?_,?_⟩
  · exact sum_sq_le_sum_mul_sum_of_sq_le_mul (fresh A W c)
      (fun i _ => (T.f_pos i).le) (fun i _ => T.volume_nonneg i)
      (fun i _ => (T.square_eq i).le)
  · rw [inv_mul_eq_div, div_le_iff₀ T.scale_pos, mul_comm]
    exact T.mean_gain W hg
  · rw [represented,sub_sub_cancel]
    exact sum_le_sum fun i _ => T.volume_le i

/-- The only loss charged for a coverage step is one minus the
guaranteed score from the voters first represented on that step. -/
theorem coverage_loss (W : Finset C) (c : C) :
    0 ≤ 1-delta*T.L*(∑ i ∈ fresh A W c, T.f i) :=
  sub_nonneg.mpr ((T.capture W c).trans (T.price c))

theorem cover_budget {W : Finset C} {B : ℝ} (hb : Budget W (score A T.w) B)
    {c : C} (hc : c ∉ W) :
    Budget (insert c W) (score A T.w) (B + (1-delta*T.L*(∑ i ∈ fresh A W c, T.f i))) :=
  hb.extend hc (T.coverage_loss W c) (T.score_nonneg c)
    (fun d _ => sub_le_sub (T.price d) (T.capture W c))

theorem score_budget {W : Finset C} {B : ℝ} (hb : Budget W (score A T.w) B)
    {c : C} (hc : c ∉ W) (h : ∀ d, d ∉ W → score A T.w d ≤ score A T.w c) :
    Budget (insert c W) (score A T.w) B := by
  simpa only [add_zero] using hb.extend hc (le_refl (0 : ℝ)) (T.score_nonneg c)
    (fun d hd => sub_nonpos.mpr (h d hd))

end Ticket
end
end ApprovalBound
