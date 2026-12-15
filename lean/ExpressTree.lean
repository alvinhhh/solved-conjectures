import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ExpressPath
open Finset

/-- A path from x to y costing at most n edges, using either the
predecessor or the specified other pointer at each positive index. -/
inductive Route (jump : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop where
  | stay (x : ℕ) : Route jump x x 0
  | pred (x : ℕ) : Route jump (x+1) x 1
  | skip {x y : ℕ} (earlier : y < x) (eq : jump x = y) : Route jump x y 1
  | join {x y z n m : ℕ} : Route jump x y n → Route jump y z m → Route jump x z (n+m)
  | relax {x y n m : ℕ} : Route jump x y n → n ≤ m → Route jump x y m

variable {jump : ℕ → ℕ}

theorem descent {x y : ℕ} (h : y ≤ x) : Route jump x y (x-y) := by
  induction x, h using Nat.le_induction with
  | base => simpa using Route.stay (jump := jump) y
  | succ x h ih => exact ((Route.pred x).join ih).relax (by omega)

/-- At a one bit, the last label in the preceding half of this prefix. -/
def Left (c : ℕ → ℕ) (i y v : ℕ) : Prop :=
  v < y ∧ c y / 2^i % 2 = 1 ∧ c v / 2^i + 1 = c y / 2^i ∧
    ∀ k, k < y → c k / 2^i + 1 = c y / 2^i → k ≤ v

def node (B y t : ℕ) : ℕ := (y+1)*B - 1 + t

def Tree (jump c : ℕ → ℕ) (B copies : ℕ) : Prop :=
  ∀ y < copies, ∀ i < B, ∀ v, Left c i y v →
    jump (node B y (i+1)) = node B v i

private theorem find_left {c : ℕ → ℕ} {y t i : ℕ} (hc : StrictMono c) (ht : t ≤ y)
    (he : c t / 2^(i+1) = c y / 2^(i+1))
    (hne : c t / 2^i ≠ c y / 2^i) :
    ∃ v, Left c i y v ∧ t ≤ v ∧ c t / 2^i = c v / 2^i := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at he
  have le := Nat.div_le_div_right (c := 2^i) (hc.monotone ht)
  have lt : t < y := lt_of_le_of_ne ht (by rintro rfl; contradiction)
  let s := (range y).filter fun k => c k / 2^i + 1 = c y / 2^i
  have hmem : t ∈ s := mem_filter.mpr ⟨mem_range.mpr lt,by omega⟩
  have hs : s.Nonempty := ⟨t,hmem⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (s.max'_mem hs)
  refine ⟨s.max' hs,⟨mem_range.mp h₁, by omega, h₂, ?_⟩,s.le_max' t hmem, by omega⟩
  exact fun k hk ek => s.le_max' _ (mem_filter.mpr ⟨mem_range.mpr hk,ek⟩)

theorem tree_route {c : ℕ → ℕ} {B copies : ℕ} (hc : StrictMono c)
    (tree : Tree jump c B copies) (k : ℕ) (hk : k ≤ B) (t y : ℕ)
    (hy : y < copies) (ht : t ≤ y) (he : c t / 2^k = c y / 2^k) :
    Route jump (node B y k) (node B t 0) k := by
  induction k generalizing y with
  | zero =>
    simp at he
    rw [hc.injective he]
    exact .stay _
  | succ k ih =>
    by_cases eq : c t / 2^k = c y / 2^k
    · have one : Route jump (node B y (k+1)) (node B y k) 1 := by
        rw [show node B y (k+1) = node B y k + 1 by unfold node; omega]
        exact .pred _
      exact (one.join (ih (by omega) y hy ht eq)).relax (by omega)
    obtain ⟨v,hv,lt,e⟩ := find_left hc ht he eq
    have ne : node B v k < node B y (k+1) := by
      have : (v+1)*B ≤ (y+1)*B := Nat.mul_le_mul_right B (Nat.succ_le_succ hv.1.le)
      unfold node
      omega
    have one := Route.skip ne (tree y hy k hk v hv)
    exact (one.join (ih (by omega) v (hv.1.trans hy) lt e)).relax (by omega)

/-- For a fixed level, two references crossing a cut use the same
old target. The cut need not be on a block boundary. -/
theorem one_live {c : ℕ → ℕ} (hc : StrictMono c) {i x y v w : ℕ}
    (h : Left c i x v) (k : Left c i y w) (hvy : v < y) (hwx : w < x) :
    v = w := by
  have l := Nat.div_le_div_right (c := 2^i) (hc.monotone hvy.le)
  have r := Nat.div_le_div_right (c := 2^i) (hc.monotone hwx.le)
  obtain ⟨_,x₁,x₂,x₃⟩ := h
  obtain ⟨_,y₁,y₂,y₃⟩ := k
  exact le_antisymm (y₃ v hvy (by omega)) (x₃ w hwx (by omega))

end ExpressPath

#print axioms ExpressPath.Route
#print axioms ExpressPath.descent
#print axioms ExpressPath.Left
#print axioms ExpressPath.node
#print axioms ExpressPath.Tree
#print axioms ExpressPath.tree_route
#print axioms ExpressPath.one_live
