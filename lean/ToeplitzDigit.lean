import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace ToeplitzBits

/-- A signed base with binary-separated even powers. -/
theorem cubic : ∃ r : ℝ, 1 + r ^ 2 + r ^ 3 = 0 ∧ 2 < r ^ 2 := by
  let f := fun r : ℝ => 1 + r ^ 2 + r ^ 3
  have h : ContinuousOn f (Set.Icc (-2) (-29 / 20)) := by
    unfold f
    fun_prop
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -29 / 20)
    h (show (0 : ℝ) ∈ Set.Icc (f (-2)) (f (-29 / 20)) by norm_num [f])
  exact ⟨r, e, by nlinarith [hr.2]⟩

def digit (x : Bool) : ℝ := if x then 1 else 0

def value {m : ℕ} (B : ℝ) (x : Fin m → Bool) : ℝ :=
  ∑ b : Fin m, digit (x b) * B ^ b.val

private theorem next {m : ℕ} (B : ℝ) (x : Fin (m+1) → Bool) :
    value B x = value B (fun b : Fin m => x b.castSucc) + digit (x (Fin.last m)) * B ^ m := by
  unfold value
  rw [Fin.sum_univ_castSucc]
  rfl

theorem value_bound {m : ℕ} {B : ℝ} (hB : 2 < B) (x : Fin m → Bool) :
    0 ≤ value B x ∧ value B x < B ^ m := by
  induction m with
  | zero => simp [value]
  | succ m ih =>
    obtain ⟨h₀,h₁⟩ := ih (fun b => x b.castSucc)
    have hp : 0 < B ^ m := pow_pos (by linarith) _
    rw [next, pow_succ]
    unfold digit
    split <;> constructor <;> nlinarith

theorem value_inj {m : ℕ} {B : ℝ} (hB : 2 < B) : Function.Injective (@value m B) := by
  induction m with
  | zero => exact fun x y _ => funext fun i => Fin.elim0 i
  | succ m ih =>
    intro x y h
    rw [next, next B y] at h
    have he : x (Fin.last m) = y (Fin.last m) := by
      obtain ⟨hx,hx'⟩ := value_bound hB (fun i : Fin m => x i.castSucc)
      obtain ⟨hy,hy'⟩ := value_bound hB (fun i : Fin m => y i.castSucc)
      unfold digit at h
      cases ex : x (Fin.last m) <;> cases ey : y (Fin.last m) <;>
        first | rfl | (simp [ex,ey] at h; linarith)
    rw [he] at h
    have h' := ih (add_right_cancel h)
    exact funext (Fin.lastCases he (fun i => congrFun h' i))

end ToeplitzBits

#print axioms ToeplitzBits.cubic
#print axioms ToeplitzBits.digit
#print axioms ToeplitzBits.value
#print axioms ToeplitzBits.value_bound
#print axioms ToeplitzBits.value_inj
