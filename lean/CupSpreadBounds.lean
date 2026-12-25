import CupSpreadCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CupSpread

theorem active_total_bound (l e o s : ℕ) (he : 1 ≤ e) (hl : 1 ≤ l)
    (ho : e - 1 ≤ o) (hs : (l-1)*e+o ≤ s) : l*e-1 ≤ s := by
  have hl' : l-1+1=l := Nat.sub_add_cancel hl
  have he' : e-1+1=e := Nat.sub_add_cancel he
  have hprod : (l-1)*e+e=l*e := by
    calc
      (l-1)*e+e = (l-1)*e+1*e := by simp
      _ = (l-1+1)*e := by rw [Nat.add_mul]
      _ = l*e := by rw [hl']
  omega

theorem helper_pair_bound (l e u v s : ℕ) (hl : 3 ≤ l) (he : 2 ≤ e)
    (hs : l*e-1 ≤ s) (hcover : s ≤ 1+u+v+(l-3)*(e-1)) :
    3*e-2 ≤ u+v := by
  have hl' : l-3+3=l := Nat.sub_add_cancel hl
  have he' : e-1+1=e := Nat.sub_add_cancel (by omega : 1 ≤ e)
  have hle : 1 ≤ l*e := by nlinarith
  have hs' : l*e-1+1=l*e := Nat.sub_add_cancel hle
  have hm : (l-3)*(e-1)+(l-3)=(l-3)*e := by
    calc
      (l-3)*(e-1)+(l-3) = (l-3)*(e-1)+(l-3)*1 := by simp
      _ = (l-3)*(e-1+1) := by rw [Nat.mul_add]
      _ = (l-3)*e := by rw [he']
  have ht : (l-3)*e+3*e=l*e := by rw [← Nat.add_mul,hl']
  omega

theorem doubling_loop_legal (e u v : ℕ) (he : 2 ≤ e)
    (hu : u < e) (hs : 3*e-2 ≤ u+v) : u < v ∧ 2*u ≤ 2*e-2 := by
  omega

theorem absorption_reserve_after_loop (e u v : ℕ) (he : 2 ≤ e)
    (hulo : e ≤ u) (huhi : u ≤ 2*e-2) (hs : 3*e-2 ≤ u+v) :
    u-e < u ∧ u-e-1 < v := by
  omega

theorem absorption_reserve_without_loop (e u v : ℕ) (he : 0 < e)
    (hulo : e ≤ u) (hv : u ≤ v) : u-e < u ∧ u-e-1 < v := by
  omega

theorem cup_donor_contradiction (n k u : ℕ) (hk : 3 ≤ k) (hu : 3 ≤ u)
    (hN : 2*u+2*(k-2) ≤ n) : ¬ n < u+2*(k-1) := by
  omega

theorem constant_case_excluded (n k u : ℕ) (hk : 3 ≤ k) (hu : 1 ≤ u)
    (hN : 2*u+2*(k-2) ≤ n) : k < n := by
  omega

/-- Counts of the upper and lower even targets around one odd target value. -/
theorem adjacent_target_counts (n k p o : ℤ)
    (hlo : -(k-p) ≤ n-k*o) (hhi : n-k*o ≤ k-p)
    (hpar : (n-k*o+k-p)%2=0) :
    ∃ A B : ℤ, 0 ≤ A ∧ 0 ≤ B ∧ A+B=k-p ∧
      p*o+A*(o+1)+B*(o-1)=n := by
  let A : ℤ := (n-k*o+k-p)/2
  let B : ℤ := k-p-A
  have hA : 2*A=n-k*o+k-p := by dsimp [A]; omega
  have hAn : 0 ≤ A := by omega
  have hBn : 0 ≤ B := by dsimp [B]; omega
  have hsum : A+B=k-p := by dsimp [B]; omega
  have hdiff : A-B=n-k*o := by dsimp [B]; omega
  refine ⟨A,B,hAn,hBn,hsum,?_⟩
  calc
    p*o+A*(o+1)+B*(o-1) = (p+(A+B))*o+(A-B) := by ring
    _ = n := by rw [hsum,hdiff]; ring

/-- A strict nearest-odd distance and parity leave room for one or two odd entries. -/
theorem strict_distance_to_target_bounds (delta k p : ℤ)
    (hp : p=1 ∨ p=2) (hlo : -k < delta) (hhi : delta < k)
    (hpar : (delta+k-p)%2=0) : -(k-p) ≤ delta ∧ delta ≤ k-p := by
  rcases hp with rfl | rfl <;> omega

theorem even_integer_target_sum (k q : ℤ) :
    (q-1)+(q+1)+(k-2)*q=k*q := by ring

theorem even_integer_cup_bound (k q : ℕ) (hk : 3 ≤ k) (hq : 6 ≤ q) :
    2*(q-1)+2*(k-2) ≤ k*q := by
  have hk' : k-2+2=k := Nat.sub_add_cancel (by omega : 2 ≤ k)
  have hq' : q-1+1=q := Nat.sub_add_cancel (by omega : 1 ≤ q)
  nlinarith

end CupSpread

#print axioms CupSpread.active_total_bound
#print axioms CupSpread.helper_pair_bound
#print axioms CupSpread.doubling_loop_legal
#print axioms CupSpread.absorption_reserve_after_loop
#print axioms CupSpread.absorption_reserve_without_loop
#print axioms CupSpread.cup_donor_contradiction
#print axioms CupSpread.constant_case_excluded
#print axioms CupSpread.adjacent_target_counts
#print axioms CupSpread.strict_distance_to_target_bounds
#print axioms CupSpread.even_integer_target_sum
#print axioms CupSpread.even_integer_cup_bound
