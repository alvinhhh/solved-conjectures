import SplineInterpolation
import SplineIntegral
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Four boundary-including points on a single cubic element with the
identity geometry map and constant physical density. -/
noncomputable section
set_option autoImplicit false
namespace SplineBounds
open Set

def ordinaryW : Four := ![-1/10,3/5,3/5,-1/10]
def ordinaryS (t : ℝ) : ℝ := (7*(2*t-1) - 9*(2*t-1)^3)/2

theorem identity_geometry : Geometry id where
  cubic := ⟨0,1,0,0, fun t _ => by simp [poly]⟩
  zero := rfl
  one := rfl
  mono := fun _ _ _ _ h => h
  onto := fun _ ht => ⟨_,ht,rfl⟩
  regular := fun t _ => ⟨1,one_pos,hasDerivAt_id t⟩

theorem total_one : total = 1 := by norm_num [total,intervalIntegral.integral_const]

theorem ordinary_exact : Exact id (nodes id (1/6)) ordinaryW := by
  intro f hf
  obtain ⟨a,b,c,d,h⟩ := hf
  change ∀ t ∈ I, f t = poly a b c d t at h
  obtain ⟨hi,he⟩ := integrate_cubic identity_geometry (r:=1) (s:=0)
    (fun t _ => by simpa using hasDerivAt_id (t:ℝ)) (f:=f) h
  refine ⟨hi,?_⟩
  rw [he, Fin.sum_univ_four]
  norm_num [nodes,reference,ordinaryW]
  rw [h 0 (by norm_num [I]),h (1/6) (by norm_num [I]),h (5/6) (by norm_num [I]),
    h 1 (by norm_num [I])]
  unfold poly
  ring

theorem ordinary_oscillates : Oscillates id (nodes id (1/6)) ordinaryS := by
  constructor
  · refine ⟨1,-20,54,-36,?_⟩
    intro t _
    simp only [Function.comp_apply,id_eq,ordinaryS,poly]
    ring
  intro i
  fin_cases i <;> norm_num [ordinaryS,nodes,reference]

private theorem envelope {y r : ℝ} (hy : -1 ≤ y)
    (hr : 27*r^2 = 7) (hlo : 1/2 ≤ r) : (7*y-9*y^3)/2 ≤ 7*r/3 := by
  have he : 7*r/3 - (7*y-9*y^3)/2 = (9/2)*(y-r)^2*(y+2*r) := by
    linear_combination (y/2-r/3) * hr
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)

theorem ordinary_norm : uniform ordinaryS = 7 * Real.sqrt 21 / 27 := by
  let r := Real.sqrt 21 / 9
  have hr : 27*r^2 = 7 := by
    dsimp [r]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
  have hp : 0 ≤ r := by dsimp [r]; positivity
  have hlo : 1/2 ≤ r := by nlinarith
  have hhi : r ≤ 1 := by nlinarith
  have hmax : 7 * Real.sqrt 21 / 27 = 7*r/3 := by dsimp [r]; ring
  rw [hmax]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨(r+1)/2, ⟨by linarith,by linarith⟩, ?_⟩
    dsimp only [ordinaryS]
    rw [show 2*((r+1)/2)-1 = r by ring,
      show (7*r-9*r^3)/2 = 7*r/3 by linear_combination (-r/6) * hr,
      abs_of_nonneg (by positivity)]
  rintro _ ⟨x,hx,rfl⟩
  have h0 := hx.1
  have h1 := hx.2
  dsimp only [ordinaryS]
  apply abs_le.mpr
  refine ⟨?_,envelope (by linarith) hr hlo⟩
  have hn := envelope (y:=-(2*x-1)) (by linarith) hr hlo
  linarith only [hn]

theorem ordinary_variation : normOne ordinaryW = 7/5 := by
  norm_num [normOne,Fin.sum_univ_four,ordinaryW]

theorem ordinary_instance : Instance id (nodes id (1/6)) ordinaryW ordinaryS := by
  obtain ⟨h0,h1,hx⟩ := ordered_nodes identity_geometry (a:=1/6) (by norm_num) (by norm_num)
  have hu := unisolvent identity_geometry (a:=1/6) (by norm_num) (by norm_num)
  exact ⟨identity_geometry,h0,h1,hx,hu,ordinary_exact,fun _ => exact_unique hu ordinary_exact,
    ordinary_oscillates⟩

theorem ordinary_violation : uniform ordinaryS * total < normOne ordinaryW := by
  rw [ordinary_norm,ordinary_variation,total_one]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]

theorem identity_counterexample : ¬ UpperBound id :=
  fun h => ordinary_violation.not_ge (h _ _ _ ordinary_instance)

#print axioms identity_geometry
#print axioms total_one
#print axioms ordinary_exact
#print axioms ordinary_oscillates
#print axioms ordinary_norm
#print axioms ordinary_variation
#print axioms ordinary_instance
#print axioms ordinary_violation
#print axioms identity_counterexample

end SplineBounds
