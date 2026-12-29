import TripleData

set_option autoImplicit false
set_option warningAsError true

namespace TripleGame
open BobGame
open PoolSavings (hsum oddCount)

/-- Lower bound on the number of inner moves required by a prefix. -/
def charge (a r : ℕ) : ℕ := (r + 1 - a + 1) / 2

def prefixCost (a : ℕ) (L : List ℕ) (j : ℕ) : ℕ :=
  2 * (a + L.length) - 2*j - 3 + charge a (L.take j).sum

def parityCost (a : ℕ) (M : Parts) : ℕ :=
  a + M.card + hsum M - PoolSavings.delta a (oddCount M)

def prefixCount (L : List ℕ) : ℕ :=
  if 2 ≤ L.length then tall ↑L - 1 + 1 else 0

/-- The list L contains the nonsingleton parts in decreasing order.
No prefix term is used when L is a single triple. -/
def formula (a : ℕ) (L : List ℕ) : ℕ :=
  ((List.range (prefixCount L)).map (prefixCost a L)).foldr min (parityCost a ↑L)

theorem le_fold (z y : ℕ) (f : ℕ → ℕ) (l : List ℕ) :
    z ≤ (l.map f).foldr min y ↔ z ≤ y ∧ ∀ j ∈ l, z ≤ f j := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.foldr_cons, le_min_iff, ih, List.forall_mem_cons]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

theorem le_formula (a : ℕ) (L : List ℕ) (z : ℕ) :
    z ≤ formula a L ↔ z ≤ parityCost a ↑L ∧
      ∀ j < prefixCount L, z ≤ prefixCost a L j := by
  simp only [formula, le_fold, List.mem_range]

theorem prefix_range (L : List ℕ) (j : ℕ) :
    j < prefixCount L ↔ 2 ≤ L.length ∧ (j = 0 ∨ j < tall ↑L) := by
  unfold prefixCount
  split <;> omega

theorem index_room {L : List ℕ} {j : ℕ} (tr : 3 ∈ L) (hj : j < prefixCount L) :
    j + 2 ≤ L.length := by
  have d := tall_triple (Multiset.mem_coe.mpr tr)
  change tall ↑L < L.length at d
  rw [prefix_range] at hj
  omega

/-- A prefix cannot collect more than j levels of height t
plus all the excess above t in the entire list. -/
theorem cut_bound (t j : ℕ) (L : List ℕ) :
    (L.take j).sum ≤ spill t ↑L + t*j := by
  induction L generalizing j with
  | nil => simp
  | cons r L ih =>
    cases j with
    | zero => simp
    | succ j =>
      specialize ih j
      rw [List.take_succ_cons, List.sum_cons, ← Multiset.cons_coe, spill_cons, Nat.mul_succ]
      omega

theorem tall_take (L : List ℕ) (j : ℕ) (ord : L.Pairwise (· ≥ ·))
    (hj : j = 0 ∨ j < tall ↑L) : ∀ r ∈ L.take j, 4 ≤ r := by
  induction L generalizing j with
  | nil => simp
  | cons u L ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.pairwise_cons] at ord
      rw [← Multiset.cons_coe, tall_cons] at hj
      have hu : 4 ≤ u := by
        by_contra hn
        have h0 : tall ↑L = 0 := by
          unfold tall
          rw [Multiset.countP_eq_zero]
          intro r hr
          have := ord.1 r (Multiset.mem_coe.mp hr)
          omega
        rw [ite_eq_right hn] at hj
        omega
      rw [ite_eq_left hu] at hj
      rw [List.take_succ_cons, List.forall_mem_cons]
      exact ⟨hu, ih j ord.2 (by omega)⟩

end TripleGame
