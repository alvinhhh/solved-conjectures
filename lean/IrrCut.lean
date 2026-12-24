import IrrModel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Counting the edges between the high vertices and the low degree classes. -/
noncomputable section
open scoped Classical
open Finset
namespace Irr

namespace CutAux

variable {V : Type}

theorem arc_nonneg (G : SimpleGraph V) (x y : V) : 0 ≤ arc G x y := by
  unfold arc
  split_ifs <;> norm_num

theorem arc_le_one (G : SimpleGraph V) (x y : V) : arc G x y ≤ 1 := by
  unfold arc
  split_ifs <;> norm_num

theorem arc_self (G : SimpleGraph V) (x : V) : arc G x x = 0 := by
  simp [arc]

theorem arc_comm (G : SimpleGraph V) (x y : V) : arc G x y = arc G y x := by
  by_cases h : G.Adj x y
  · simp [arc, h, h.symm]
  · have h' : ¬ G.Adj y x := fun k => h k.symm
    simp [arc, h, h']

/-- A vertex of `S` has at most `|S| - 1` neighbours in `S`. -/
theorem inside_le (G : SimpleGraph V) (S : Finset V) {x : V} (hx : x ∈ S) :
    ∑ y ∈ S, arc G x y ≤ (S.card : ℤ) - 1 := by
  have h1 : ∑ y ∈ S.erase x, arc G x y ≤ ∑ _y ∈ S.erase x, (1 : ℤ) :=
    sum_le_sum fun y _ => arc_le_one G x y
  have h2 := add_sum_erase S (fun y => arc G x y) hx
  have h3 := card_erase_add_one hx
  have h4 : ((S.erase x).card : ℤ) + 1 = S.card := by exact_mod_cast h3
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  simp only [arc_self, zero_add] at h2
  linarith

/-- In a clique the bound is attained. -/
theorem inside_eq (G : SimpleGraph V) (S : Finset V)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) {x : V} (hx : x ∈ S) :
    ∑ y ∈ S, arc G x y = (S.card : ℤ) - 1 := by
  have h1 : ∑ y ∈ S.erase x, arc G x y = ∑ _y ∈ S.erase x, (1 : ℤ) := by
    refine sum_congr rfl fun y hy => ?_
    have hy' := mem_erase.mp hy
    simp [arc, hS x hx y hy'.2 (Ne.symm hy'.1)]
  have h2 := add_sum_erase S (fun y => arc G x y) hx
  have h3 := card_erase_add_one hx
  have h4 : ((S.erase x).card : ℤ) + 1 = S.card := by exact_mod_cast h3
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  simp only [arc_self, zero_add] at h2
  linarith

variable [Fintype V]

theorem valence_nonneg (G : SimpleGraph V) (x : V) : 0 ≤ valence G x :=
  sum_nonneg fun y _ => arc_nonneg G x y

theorem mem_block (G : SimpleGraph V) (l j : ℕ) (x : V) :
    x ∈ block G l j ↔ valence G x + (j : ℤ) + 1 = l := by
  simp [block]

theorem mem_high (G : SimpleGraph V) (l : ℕ) (x : V) :
    x ∈ high G l ↔ (l : ℤ) ≤ valence G x := by
  simp [high]

theorem low_eq (G : SimpleGraph V) (l : ℕ) :
    (univ.filter fun x => ¬ (l : ℤ) ≤ valence G x) = (range l).biUnion (block G l) := by
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range, mem_block]
  constructor
  · intro h
    have h0 := valence_nonneg G x
    refine ⟨((l : ℤ) - 1 - valence G x).toNat, ?_, ?_⟩ <;> omega
  · rintro ⟨j, _, h⟩
    omega

theorem split_sum (G : SimpleGraph V) (l : ℕ) (f : V → ℤ) :
    ∑ x, f x = ∑ x ∈ high G l, f x + ∑ j ∈ range l, ∑ x ∈ block G l j, f x := by
  rw [← sum_filter_add_sum_filter_not univ (fun x => (l : ℤ) ≤ valence G x) f, low_eq,
    sum_biUnion]
  · rfl
  · intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj => hij ?_
    rw [mem_block] at hi hj
    omega

theorem block_clique (G : SimpleGraph V) (ha : Admissible G) (l j : ℕ) :
    ∀ x ∈ block G l j, ∀ y ∈ block G l j, x ≠ y → G.Adj x y := by
  intro x hx y hy hxy
  rw [mem_block] at hx hy
  exact ha x y hxy (by omega)

/-- Neighbours of a low vertex outside its own class. -/
theorem to_high_le (G : SimpleGraph V) (ha : Admissible G) (l j : ℕ) (hj : j < l)
    {y : V} (hy : y ∈ block G l j) :
    ∑ x ∈ high G l, arc G y x ≤ (l : ℤ) - j - (block G l j).card := by
  have h1 := split_sum G l (fun x => arc G y x)
  have h2 : ∑ x ∈ block G l j, arc G y x ≤
      ∑ i ∈ range l, ∑ x ∈ block G l i, arc G y x :=
    single_le_sum (f := fun i => ∑ x ∈ block G l i, arc G y x)
      (fun i _ => sum_nonneg fun x _ => arc_nonneg G y x) (mem_range.mpr hj)
  have h3 := inside_eq G _ (block_clique G ha l j) hy
  have h4 := (mem_block G l j y).mp hy
  unfold valence at h4
  linarith

theorem block_card_le (G : SimpleGraph V) (ha : Admissible G) (l j : ℕ) (hj : j < l) :
    (block G l j).card ≤ l - j := by
  rcases (block G l j).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · simp [h]
  · have h1 := to_high_le G ha l j hj hy
    have h2 : 0 ≤ ∑ x ∈ high G l, arc G y x := sum_nonneg fun x _ => arc_nonneg G y x
    omega

end CutAux

open CutAux

theorem cut {V : Type} [Fintype V] (G : SimpleGraph V) (ha : Admissible G) (l : ℕ) :
    ∃ (s : ℕ → ℕ) (X : ℕ) (v : ℤ), 0 ≤ v ∧ (∀ j < l, s j ≤ l-j) ∧
      Fintype.card V = X + ∑ j ∈ range l, s j ∧
      (∑ x, valence G x) = l * (X : ℤ) + v + ∑ j ∈ range l, ((l : ℤ)-1-j) * (s j : ℤ) ∧
      (X : ℤ) * ((l : ℤ)+1-X) + v ≤ ∑ j ∈ range l, ((l : ℤ)-j-s j) * (s j : ℤ) := by
  refine ⟨fun j => (block G l j).card, (high G l).card,
    ∑ x ∈ high G l, valence G x - l * ((high G l).card : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∑ _x ∈ high G l, (l : ℤ) ≤ ∑ x ∈ high G l, valence G x :=
      sum_le_sum fun x hx => (mem_high G l x).mp hx
    simp only [sum_const, nsmul_eq_mul] at h
    linarith
  · exact fun j hj => block_card_le G ha l j hj
  · have h := split_sum G l (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h
    exact_mod_cast h
  · have h : ∑ j ∈ range l, ∑ x ∈ block G l j, valence G x =
        ∑ j ∈ range l, ((l : ℤ)-1-j) * ((block G l j).card : ℤ) := by
      refine sum_congr rfl fun j _ => ?_
      have e : ∀ x ∈ block G l j, valence G x = (l : ℤ)-1-j := fun x hx => by
        have := (mem_block G l j x).mp hx
        linarith
      rw [sum_congr rfl e]
      simp only [sum_const, nsmul_eq_mul]
      ring
    beta_reduce
    rw [split_sum G l (valence G), h]
    ring
  · have h1 : ∑ x ∈ high G l, valence G x =
        ∑ x ∈ high G l, ∑ y ∈ high G l, arc G x y +
          ∑ j ∈ range l, ∑ y ∈ block G l j, ∑ x ∈ high G l, arc G y x := by
      have e : ∀ x ∈ high G l, valence G x = ∑ y ∈ high G l, arc G x y +
          ∑ j ∈ range l, ∑ y ∈ block G l j, arc G x y :=
        fun x _ => split_sum G l (fun y => arc G x y)
      rw [sum_congr rfl e, sum_add_distrib, sum_comm (s := high G l) (t := range l)]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => arc_comm G x y
    have h2 : ∑ x ∈ high G l, ∑ y ∈ high G l, arc G x y ≤
        ∑ _x ∈ high G l, (((high G l).card : ℤ) - 1) :=
      sum_le_sum fun x hx => inside_le G _ hx
    have h3 : ∑ j ∈ range l, ∑ y ∈ block G l j, ∑ x ∈ high G l, arc G y x ≤
        ∑ j ∈ range l, ((l : ℤ)-j-(block G l j).card) * ((block G l j).card : ℤ) := by
      refine sum_le_sum fun j hj => ?_
      have h := sum_le_sum fun y hy => to_high_le G ha l j (mem_range.mp hj) (y := y) hy
      simp only [sum_const, nsmul_eq_mul] at h
      linarith
    simp only [sum_const, nsmul_eq_mul] at h2
    beta_reduce
    linarith

end Irr

#print axioms Irr.CutAux.arc_nonneg
#print axioms Irr.CutAux.arc_le_one
#print axioms Irr.CutAux.arc_self
#print axioms Irr.CutAux.arc_comm
#print axioms Irr.CutAux.inside_le
#print axioms Irr.CutAux.inside_eq
#print axioms Irr.CutAux.valence_nonneg
#print axioms Irr.CutAux.mem_block
#print axioms Irr.CutAux.mem_high
#print axioms Irr.CutAux.low_eq
#print axioms Irr.CutAux.split_sum
#print axioms Irr.CutAux.block_clique
#print axioms Irr.CutAux.to_high_le
#print axioms Irr.CutAux.block_card_le
#print axioms Irr.cut
