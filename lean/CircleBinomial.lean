import CircleMedian
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace CircularCost
open Finset

def mass (n k i : ℕ) : ℝ :=
  (n.choose i : ℝ) * ((k : ℝ)/n)^i * (1-(k : ℝ)/n)^(n-i)

/-- Binomial positive-part expectation, indexed by the excess over k. -/
def excess (n k : ℕ) : ℝ := ∑ j ∈ range (n+1-k), (j : ℝ) * mass n k (k+j)

private theorem adjacent {n k i : ℕ} (hi : i ≤ n) :
    (i+1 : ℝ) * (1-(k : ℝ)/n) * mass n k (i+1) =
      ((n:ℝ)-i) * ((k:ℝ)/n) * mass n k i := by
  by_cases e : i = n
  · subst i
    simp [mass]
  have ch : (n.choose (i+1) : ℝ) * (i+1 : ℝ) =
      (n.choose i : ℝ) * ((n:ℝ)-i) := by
    have eq := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi] using eq
  unfold mass
  rw [show n-i = n-(i+1)+1 by omega, pow_succ, pow_succ]
  linear_combination ((k:ℝ)/n)^i * ((k:ℝ)/n) * (1-(k:ℝ)/n)^(n-(i+1)) * (1-(k:ℝ)/n) * ch

theorem excess_eq {n k : ℕ} (hn : 0 < n) (hk : k < n) :
    excess n k = (k:ℝ) * (1-(k:ℝ)/n) * mass n k k := by
  let f := fun j : ℕ => ((k+j:ℕ):ℝ) * (1-(k:ℝ)/n) * mass n k (k+j)
  have pos : (n:ℝ) ≠ 0 := by positivity
  have endval : f (n+1-k) = 0 := by
    simp [f,mass,show k+(n+1-k)=n+1 by omega]
  have tel : ∑ j ∈ range (n+1-k), (f j - f (j+1)) = f 0 := by
    rw [show (fun j => f j - f (j+1)) = fun j => -(f (j+1) - f j) by funext j; ring]
    rw [sum_neg_distrib,sum_range_sub,endval,zero_sub,neg_neg]
  change excess n k = f 0
  refine Eq.trans ?_ tel
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  dsimp only [f]
  rw [← Nat.add_assoc, Nat.cast_add (k+j) 1, Nat.cast_one,
      adjacent (show k+j ≤ n by omega),Nat.cast_add]
  field_simp
  ring

theorem mean_gap {n k : ℕ} (hp : 0 < k) (hk : k < n) :
    excess n k / k + excess n k / ((n:ℝ)-k) = mass n k k := by
  have kn : (k:ℝ) < n := by exact_mod_cast hk
  have np : (0:ℝ) < n := lt_trans (by exact_mod_cast hp : (0:ℝ) < k) kn
  have nz : (n:ℝ) - k ≠ 0 := ne_of_gt (sub_pos.mpr kn)
  rw [excess_eq (hp.trans hk) hk]
  field_simp
  ring

end CircularCost

#print axioms CircularCost.mass
#print axioms CircularCost.excess
#print axioms CircularCost.excess_eq
#print axioms CircularCost.mean_gap
