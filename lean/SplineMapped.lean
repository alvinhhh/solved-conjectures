import SplineAffine
import Mathlib.Topology.Order.IntermediateValue

/-! In a regular cubic geometry, even the alternating interpolant of
uniform norm one can have a negative physical quadrature weight. -/
noncomputable section
set_option autoImplicit false
namespace SplineBounds
open Set

def warp (t : ℝ) : ℝ := (20*t^3+3*t)/23
def cheb (t : ℝ) : ℝ := 3*(2*t-1) - 4*(2*t-1)^3
def mappedS : ℝ → ℝ := lift warp cheb
def mappedW : Four := ![-1/138,24/138,88/138,27/138]

theorem warp_deriv (t : ℝ) : HasDerivAt warp (3/23+60/23*t^2) t := by
  have h := (((hasDerivAt_pow 3 t).const_mul 20).add
    ((hasDerivAt_id' t).const_mul 3)).div_const 23
  convert h using 1
  all_goals first | rfl | (norm_num; ring)

theorem warp_geometry : Geometry warp := by
  have h0 : warp 0 = 0 := by norm_num [warp]
  have h1 : warp 1 = 1 := by norm_num [warp]
  refine ⟨⟨0,3/23,0,20/23,fun t _ => by unfold poly warp; ring⟩,h0,h1,?_,?_,?_⟩
  · intro a ha b _ hab
    unfold warp
    have hle : a^3 ≤ b^3 := pow_le_pow_left₀ ha.1 hab.le _
    linarith
  · have hc : ContinuousOn warp I := fun t _ => (warp_deriv t).continuousAt.continuousWithinAt
    have h := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc
    rw [h0,h1] at h
    exact h
  intro t _
  exact ⟨_,by positivity,warp_deriv t⟩

theorem mapped_exact : Exact warp (nodes warp (1/4)) mappedW := by
  intro f hf
  obtain ⟨a,b,c,d,h⟩ := hf
  change ∀ t ∈ I, f (warp t) = poly a b c d t at h
  obtain ⟨hi,he⟩ := integrate_cubic warp_geometry (r:=3/23) (s:=60/23)
    (fun t _ => warp_deriv t) (f:=f) h
  refine ⟨hi,?_⟩
  rw [he,Fin.sum_univ_four]
  norm_num [mappedW,nodes,reference]
  rw [h 0 (by norm_num [I]),h (1/4) (by norm_num [I]),h (3/4) (by norm_num [I]),
    h 1 (by norm_num [I])]
  unfold poly
  ring

theorem mapped_at {t : ℝ} (ht : t ∈ I) : mappedS (warp t) = cheb t :=
  lift_eq warp_geometry cheb ht

theorem mapped_oscillates : Oscillates warp (nodes warp (1/4)) mappedS := by
  constructor
  · refine ⟨1,-18,48,-32,?_⟩
    intro t ht
    rw [Function.comp_apply, mapped_at ht]
    unfold poly cheb
    ring
  intro i
  have hi : reference (1/4) i ∈ I := by fin_cases i <;> norm_num [I,reference]
  rw [nodes,Function.comp_apply,mapped_at hi]
  fin_cases i <;> norm_num [reference,cheb]

theorem mapped_norm : uniform mappedS = 1 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨warp 0,by norm_num [warp,I],?_⟩
    dsimp only
    rw [mapped_at (by norm_num [I])]
    norm_num [cheb]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht,rfl⟩ := warp_geometry.onto hx
  dsimp only
  rw [mapped_at ht,abs_le]
  have hlo : 0 ≤ 1+(2*t-1) := by linarith [ht.1]
  have hhi : 0 ≤ 1-(2*t-1) := by linarith [ht.2]
  unfold cheb
  constructor
  · linarith only [mul_nonneg hhi (sq_nonneg (2*(2*t-1)+1))]
  · linarith only [mul_nonneg hlo (sq_nonneg (2*(2*t-1)-1))]

theorem mapped_coordinates : nodes warp (1/4) = ![0,17/368,171/368,1] := by
  funext i
  fin_cases i <;> norm_num [nodes,reference,warp]

theorem mapped_instance : Instance warp (nodes warp (1/4)) mappedW mappedS := by
  obtain ⟨h0,h1,hx⟩ := ordered_nodes warp_geometry (a:=1/4) (by norm_num) (by norm_num)
  have hu := unisolvent warp_geometry (a:=1/4) (by norm_num) (by norm_num)
  exact ⟨warp_geometry,h0,h1,hx,hu,mapped_exact,fun _ => exact_unique hu mapped_exact,
    mapped_oscillates⟩

theorem mapped_answer :
    Instance warp (nodes warp (1/4)) mappedW mappedS ∧ uniform mappedS = 1 ∧
    mappedW 0 = -1/138 ∧ normOne mappedW = 70/69 ∧ ¬ UpperBound warp := by
  have hv : normOne mappedW = 70/69 := by norm_num [normOne,mappedW,Fin.sum_univ_four]
  refine ⟨mapped_instance,mapped_norm,rfl,hv,?_⟩
  intro h
  have he := h _ _ _ mapped_instance
  rw [total_one,hv,mapped_norm] at he
  norm_num at he

#print axioms warp_deriv
#print axioms warp_geometry
#print axioms mapped_exact
#print axioms mapped_at
#print axioms mapped_oscillates
#print axioms mapped_norm
#print axioms mapped_coordinates
#print axioms mapped_instance
#print axioms mapped_answer
end SplineBounds
