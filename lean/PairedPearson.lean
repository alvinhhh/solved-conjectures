import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A strict reversal for Conjecture 3 of Huang, Dou, Kuriki and Lin (2013).
A random variable on a finite type uses the uniform probability on its indices.
The two sampled indices are independent. The third index selects their common rank.
-/
noncomputable section
namespace PairedRank
variable {ι : Type*} [Fintype ι]

def avg (x : ι → ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i, f (x i)) / (Fintype.card ι : ℝ)

def variance (x : ι → ℕ) : ℝ :=
  avg x (fun a => (a : ℝ)^2) - (avg x Nat.cast)^2

def cross (x y : ι → ℕ) : ℝ :=
  (↑(∑ i, x i * y i) : ℝ) / (Fintype.card ι : ℝ)

def rho (x y : ι → ℕ) : ℝ :=
  (cross x y - avg x Nat.cast * avg y Nat.cast) /
    Real.sqrt (variance x * variance y)

def matched (x : ι → ℕ) (s : ι × ι × Fin 2) : ℕ :=
  if s.2.2 = 0 then min (x s.1) (x s.2.1) else max (x s.1) (x s.2.1)

private theorem two_ranks (f : ℕ → ℝ) (x y : ℕ) :
    (∑ k : Fin 2, f (if k = 0 then min x y else max x y)) = f x + f y := by
  rcases le_total x y with h|h
  · simp [Fin.sum_univ_succ, min_eq_left h, max_eq_right h]
  · simp [Fin.sum_univ_succ, min_eq_right h, max_eq_left h, add_comm]

theorem matched_avg (x : Fin 4 → ℕ) (f : ℕ → ℝ) :
    avg (matched x) f = avg x f := by
  unfold avg matched
  simp only [Fintype.sum_prod_type, two_ranks]
  norm_num [Fin.sum_univ_succ]
  ring

theorem matched_variance (x : Fin 4 → ℕ) :
    variance (matched x) = variance x := by simp only [variance, matched_avg]

def base (i : Fin 4) : ℕ := match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 4

def left (i : Fin 4) : ℕ := match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | _ => 0

def right (i : Fin 4) : ℕ := match i.val with
  | 0 => 3
  | 1 => 4
  | 2 => 0
  | _ => 2

theorem equal_marginals (f : ℕ → ℝ) : avg left f = avg right f := by
  simp [avg, Fin.sum_univ_succ, left, right]
  ring

theorem moments :
    avg base Nat.cast = 7/4 ∧ avg left Nat.cast = 9/4 ∧ avg right Nat.cast = 9/4 ∧
    variance base = 35/16 ∧ variance left = 35/16 ∧ variance right = 35/16 ∧
    cross base left = 11/4 ∧ cross base right = 12/4 ∧
    cross (matched base) (matched left) = 138/32 ∧
    cross (matched base) (matched right) = 136/32 := by
  have hl : (∑ i, matched base i * matched left i) = 138 := by decide
  have hr : (∑ i, matched base i * matched right i) = 136 := by decide
  norm_num [variance, avg, cross, hl, hr, Fin.sum_univ_succ, base, left, right]

theorem correlations :
    rho base left = -19/35 ∧ rho base right = -15/35 ∧
    rho (matched base) (matched left) = 6/35 ∧
    rho (matched base) (matched right) = 5/35 := by
  obtain ⟨mx, ml, mr, vx, vl, vr, cl, cr, dl, dr⟩ := moments
  have sq : Real.sqrt ((35/16)*(35/16)) = 35/16 :=
    Real.sqrt_mul_self (by norm_num)
  simp only [rho, matched_avg, matched_variance, mx, ml, mr, vx, vl, vr, cl, cr, dl, dr, sq]
  norm_num

theorem strict_reversal :
    ∃ x y z : Fin 4 → ℕ, (∀ f : ℕ → ℝ, avg y f = avg z f) ∧
    0 < variance x ∧ 0 < variance y ∧ 0 < variance z ∧
    rho x y < rho x z ∧ rho (matched x) (matched z) < rho (matched x) (matched y) := by
  obtain ⟨_, _, _, vx, vl, vr, _⟩ := moments
  obtain ⟨l, r, ml, mr⟩ := correlations
  refine ⟨base, left, right, equal_marginals, ?_⟩
  norm_num [vx, vl, vr, l, r, ml, mr]

#print axioms avg
#print axioms variance
#print axioms cross
#print axioms rho
#print axioms matched
#print axioms matched_avg
#print axioms matched_variance
#print axioms base
#print axioms left
#print axioms right
#print axioms equal_marginals
#print axioms moments
#print axioms correlations
#print axioms strict_reversal
end PairedRank
