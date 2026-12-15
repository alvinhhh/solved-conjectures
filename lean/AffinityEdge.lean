import AffinityTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

namespace ChannelGrid
noncomputable section

def prob (o : ℝ) := o / (1+o)

/-- A single interpolation coefficient works on all parallel edges. -/
def Midpoint (k b x : ℝ) : Prop :=
  prob (k*x) = prob x + b * (prob (k^2*x) - prob x)

theorem coefficient {k b x : ℝ} (hk : 0 < k) (hx : 0 < x) (h : k ≠ 1)
    (e : Midpoint k b x) :
    b * ((1+k)*(1+k*x)) = 1+k^2*x := by
  unfold Midpoint prob at e
  field_simp at e
  have nz := sub_ne_zero.mpr h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (k-1) * (b*((1+k)*(1+k*x))-(1+k^2*x)) = 0 by
    linarith only [e])).resolve_left nz

theorem same_start {k b x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (h : k ≠ 1)
    (ex : Midpoint k b x) (ey : Midpoint k b y) : x = y := by
  have a := coefficient hk hx h ex
  have c := coefficient hk hy h ey
  have r : k*(k-1)*(x-y) = 0 := by
    linear_combination (1+k*x)*c - (1+k*y)*a
  exact sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left
    (mul_ne_zero hk.ne' (sub_ne_zero.mpr h)))

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The common odds ratio and midpoint equation extracted from the
two normalized inner products on each edge. -/
structure Edges (o : (I → Bool) → ℝ) (k b : I → ℝ) : Prop where
  positive : ∀ x, 0 < o x
  scale : ∀ i, 0 < k i
  ratio : ∀ i x, o (Function.update x i true) = k i ^ 2 * o (Function.update x i false)
  affine : ∀ i x, Midpoint (k i) (b i) (o (Function.update x i false))

omit [Fintype I] in
theorem active_axis {o : (I → Bool) → ℝ} {k b : I → ℝ} (e : Edges o k b)
    {i : I} (h : k i ≠ 1) (x y : I → Bool) (eq : x i = y i) : o x = o y := by
  have lo := same_start (e.scale i) (e.positive _) (e.positive _) h (e.affine i x) (e.affine i y)
  have hi : o (Function.update x i true) = o (Function.update y i true) := by
    rw [e.ratio,e.ratio,lo]
  have z : o (Function.update x i (x i)) = o (Function.update y i (y i)) := by
    rw [eq]
    cases y i
    · exact lo
    · exact hi
  simpa using z

theorem inactive_axes {o : (I → Bool) → ℝ} {k b : I → ℝ} (e : Edges o k b)
    (h : ∀ i, k i = 1) (x y : I → Bool) : o x = o y := by
  have bridge (i : I) (z : I → Bool) (a : Bool) : o (Function.update z i a) = o z := by
    have same := e.ratio i z
    rw [h,one_pow,one_mul] at same
    have hh : o (Function.update z i a) = o (Function.update z i (z i)) := by
      cases a <;> cases z i <;> first | rfl | exact same | exact same.symm
    simpa using hh
  suffices ∀ s : Finset I, o (fun i => if i ∈ s then y i else x i) = o x by
    simpa using (this Finset.univ).symm
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    refine Eq.trans ?_ ((bridge a _ (y a)).trans ih)
    congr 1
    funext j
    by_cases hj : j = a
    · subst j
      simp
    · simp [hj]

end
end ChannelGrid

#print axioms ChannelGrid.prob
#print axioms ChannelGrid.Midpoint
#print axioms ChannelGrid.coefficient
#print axioms ChannelGrid.same_start
#print axioms ChannelGrid.Edges
#print axioms ChannelGrid.active_axis
#print axioms ChannelGrid.inactive_axes
