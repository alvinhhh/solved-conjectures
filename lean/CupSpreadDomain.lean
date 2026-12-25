import CupSpreadCore
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CupSpread
open scoped BigOperators

def Total {k : ℕ} (a : State k) : ℕ := ∑ i, a i

def OriginalMove {k : ℕ} (a b : State k) : Prop :=
  ∃ i j, i≠j ∧ 0<a i ∧ a i≤a j ∧
    b=fun t => if t=i then 2*a i else if t=j then a j-a i else a t

inductive OriginalReach {k : ℕ} : State k → State k → Prop
  | refl (a : State k) : OriginalReach a a
  | tail {a b c : State k} : OriginalReach a b → OriginalMove b c → OriginalReach a c

theorem total_at_least_fields {k : ℕ} {a : State k} (ha : Positive a) : k≤Total a := by
  have h := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin k => 1)
    (g := a) (fun i _ => ha i)
  simpa [Total] using h

theorem total_pair_decompose {k : ℕ} (a : State k) {i j : Fin k} (hij : i≠j) :
    Total a=a i+a j+∑ t ∈ (Finset.univ.erase i).erase j,a t := by
  have hj : j∈Finset.univ.erase i := by simp [Ne.symm hij]
  have h₁ := Finset.sum_erase_add (s := Finset.univ) a (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add (s := Finset.univ.erase i) a hj
  dsimp only [Total]
  omega

theorem original_move_total {k : ℕ} {a b : State k} (h : OriginalMove a b) :
    Total b=Total a := by
  rcases h with ⟨i,j,hij,hpos,hle,rfl⟩
  let b : State k := fun t => if t=i then 2*a i else if t=j then a j-a i else a t
  have hbi : b i=2*a i := by simp [b]
  have hbj : b j=a j-a i := by simp [b,Ne.symm hij]
  have hrest : (∑ t ∈ (Finset.univ.erase i).erase j,b t)=
      ∑ t ∈ (Finset.univ.erase i).erase j,a t := by
    apply Finset.sum_congr rfl
    intro t ht
    have hti : t≠i := by simpa using (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have htj : t≠j := (Finset.mem_erase.mp ht).1
    simp [b,hti,htj]
  change Total b=Total a
  rw [total_pair_decompose b hij,total_pair_decompose a hij,hrest,hbi,hbj]
  omega

theorem original_reach_total {k : ℕ} {a b : State k} (h : OriginalReach a b) :
    Total b=Total a := by
  induction h with
  | refl => rfl
  | tail _ hm ih => exact (original_move_total hm).trans ih

theorem move_is_original {k : ℕ} {a b : State k} (ha : Positive a) (h : Move a b) :
    OriginalMove a b := by
  rcases h with ⟨i,j,hij,hlt,hb⟩
  exact ⟨i,j,hij,ha i,Nat.le_of_lt hlt,hb⟩

theorem reach_is_original {k : ℕ} {a b : State k} (ha : Positive a) (h : Reach a b) :
    OriginalReach a b := by
  induction h with
  | refl => exact OriginalReach.refl _
  | tail hr hm ih => exact OriginalReach.tail ih (move_is_original (reach_positive ha hr) hm)

theorem zero_excludes_spread_one {k : ℕ} {a : State k} (hN : k≤Total a)
    (z : Fin k) (hz : a z=0) (hs : SpreadBound a 1) : False := by
  have hcap : ∀ i, a i≤1 := by
    intro i
    have := hs i z
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ.erase z) (f := a)
    (g := fun _ : Fin k => 1) (fun i _ => hcap i)
  have hsum' : (∑ i ∈ Finset.univ.erase z,a i)≤k-1 := by simpa using hsum
  have heq := Finset.sum_erase_add (s := Finset.univ) a (Finset.mem_univ z)
  have htotal : Total a≤k-1 := by
    calc
      Total a = (∑ i ∈ Finset.univ.erase z,a i)+a z := heq.symm
      _ = (∑ i ∈ Finset.univ.erase z,a i) := by rw [hz,Nat.add_zero]
      _ ≤ k-1 := hsum'
  have hk : 0<k := Nat.zero_lt_of_lt z.isLt
  omega

/-- An original-rule reachable state of spread at most one is still positive. -/
theorem original_small_spread_positive {k : ℕ} {a b : State k} (ha : Positive a)
    (hr : OriginalReach a b) (hs : SpreadBound b 1) : Positive b := by
  intro z
  by_contra hn
  have hz : b z=0 := by omega
  have hN : k≤Total b := by rw [original_reach_total hr]; exact total_at_least_fields ha
  exact zero_excludes_spread_one hN z hz hs

end CupSpread

#print axioms CupSpread.Total
#print axioms CupSpread.OriginalMove
#print axioms CupSpread.OriginalReach
#print axioms CupSpread.total_at_least_fields
#print axioms CupSpread.total_pair_decompose
#print axioms CupSpread.original_move_total
#print axioms CupSpread.original_reach_total
#print axioms CupSpread.move_is_original
#print axioms CupSpread.reach_is_original
#print axioms CupSpread.zero_excludes_spread_one
#print axioms CupSpread.original_small_spread_positive
