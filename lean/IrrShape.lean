import IrrTrades
import IrrLosses
import Mathlib.Data.Fintype.BigOperators

/-! The unchanged cliques and the three exceptional degree classes. -/
namespace Irr

open Finset IrrLosses

abbrev Bands (m : ℕ) := Option (Option (Option (Fin m)))

variable {m t D : ℕ}

def sizes (p : Plan (m+2) t D) : Bands m → ℕ
  | none => p.u
  | some none => p.v
  | some (some none) => p.w
  | some (some (some j)) => m - j.val

def levels : Bands m → ℤ
  | none => m
  | some none => (m : ℤ)+1
  | some (some none) => (m : ℤ)+2
  | some (some (some j)) => (m : ℤ)-1-j.val

theorem levels_injective (m : ℕ) : Function.Injective (@levels m) := by
  rintro (_|(_|(_|i))) (_|(_|(_|j))) he <;> simp only [levels] at he <;>
    first | rfl | omega | simp only [Option.some.injEq]; exact Fin.ext (by omega)

theorem sizes_sum (p : Plan (m+2) t D) :
    ∑ i, sizes p i = (m+2+1).choose 2 + t := by
  have low : (∑ j : Fin m, (m-j.val)) = (m+1).choose 2 := by
    apply Int.ofNat_inj.mp
    rw [Fin.sum_univ_eq_sum_range (fun j => m-j), Nat.cast_sum, ← sum_two]
    exact sum_congr rfl fun j hj => Int.ofNat_sub (mem_range.mp hj).le
  simp only [Bands, Fintype.sum_option, sizes, low]
  rw [Nat.choose_succ_succ' (m+2) 1, Nat.choose_succ_succ' (m+1) 1,
    Nat.choose_one_right, Nat.choose_one_right]
  norm_num only [show (1:ℕ)+1 = 2 from rfl]
  have := p.card
  omega

theorem levels_sum (p : Plan (m+2) t D) :
    (∑ i, (sizes p i : ℤ) * levels i) = finalSum (m+2) t D := by
  have low : (∑ j : Fin m, ((m-j.val : ℕ) : ℤ) * ((m : ℤ)-1-j.val)) =
       2 * ((m+1).choose 3 : ℤ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => ((m-j : ℕ) : ℤ) * ((m : ℤ)-1-j)),
      ← sum_three]
    refine sum_congr rfl fun j hj => ?_
    rw [Int.ofNat_sub (mem_range.mp hj).le, mul_comm]
  simp only [Bands, Fintype.sum_option, sizes, levels, low]
  have h := p.total
  unfold step base at h
  rw [Nat.choose_succ_succ' (m+2) 2, Nat.choose_succ_succ' (m+1) 2] at h
  have c := twice_choose_two (m+1)
  have d := twice_choose_two m
  push_cast at h c
  linarith

theorem class_totals (p : Plan (m+2) t D) (i : Bands m) :
    (sizes p i : ℤ) * ((sizes p i : ℤ)-1) +
        (if i = none then (p.x : ℤ) + p.y else
         if i = some none then (p.x : ℤ) + p.z else
         if i = some (some none) then (p.y : ℤ) + p.z else 0) =
      (sizes p i : ℤ) * levels i := by
  rcases i with (_|(_|(_|i)))
  · simpa [sizes, levels] using p.first
  · have e : ((m+2 : ℕ) : ℤ) - 1 = (m : ℤ)+1 := by omega
    simpa only [sizes, levels, e, ite_false, ite_true, reduceCtorEq] using p.second
  · simpa [sizes, levels] using p.third
  · simp only [sizes, levels, reduceCtorEq, Option.some.injEq, ite_false, add_zero,
      Int.ofNat_sub i.isLt.le]
    ring

end Irr

#print axioms Irr.Bands
#print axioms Irr.sizes
#print axioms Irr.levels
#print axioms Irr.levels_injective
#print axioms Irr.sizes_sum
#print axioms Irr.levels_sum
#print axioms Irr.class_totals
