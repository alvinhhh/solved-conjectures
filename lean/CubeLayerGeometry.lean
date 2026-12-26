import Mathlib.Data.Fintype.Card

/-! Binary cube geometry and the local hypotheses for the layer argument. -/

namespace CubeLayer

open Finset

abbrev Vertex (n : ℕ) := Fin n → Bool

/-- The layer fixing bit `i` at `b` has parity type if its entry is `none`.
A coordinate layer records the free coordinate on which marking depends. -/
abbrev Targets (n : ℕ) := Fin n → Bool → Option (Fin n)

abbrev Marks (n : ℕ) := Vertex n → Finset (Fin n)

variable {n : ℕ}

def flip (x : Vertex n) (a : Fin n) : Vertex n :=
  fun i => if i = a then !(x i) else x i

theorem flip_self (x : Vertex n) (a : Fin n) : flip x a a = !(x a) := by
  simp [flip]

theorem flip_other (x : Vertex n) {a i : Fin n} (h : i ≠ a) : flip x a i = x i := by
  simp [flip, h]

theorem flip_twice (x : Vertex n) (a : Fin n) : flip (flip x a) a = x := by
  funext i
  by_cases h : i = a <;> simp [flip, h]

def ones (x : Vertex n) : Finset (Fin n) := univ.filter fun i => x i = true

def parity (x : Vertex n) : ℕ := (ones x).card % 2

theorem ones_flip_true (x : Vertex n) {a : Fin n} (h : x a = true) :
    ones (flip x a) = (ones x).erase a := by
  ext j
  by_cases e : j = a <;> simp [ones, flip, e, h]

theorem parity_flip_true (x : Vertex n) {a : Fin n} (h : x a = true) :
    parity (flip x a) ≠ parity x := by
  have ha : a ∈ ones x := by simp [ones, h]
  have hc := card_erase_add_one ha
  unfold parity
  rw [ones_flip_true x h]
  omega

theorem parity_flip (x : Vertex n) (a : Fin n) : parity (flip x a) ≠ parity x := by
  cases h : x a with
  | true => exact parity_flip_true x h
  | false =>
    have ht : flip x a a = true := by simp [flip_self, h]
    have hp := parity_flip_true (flip x a) ht
    rw [flip_twice] at hp
    exact Ne.symm hp

theorem parity_two_flips (x : Vertex n) (a b : Fin n) :
    parity (flip (flip x a) b) = parity x := by
  have h₁ := parity_flip x a
  have h₂ := parity_flip (flip x a) b
  unfold parity at *
  omega

/-- Antipode in the layer indexed by `i`. -/
def antipode (x : Vertex n) (i : Fin n) : Vertex n :=
  fun a => if a = i then x a else !(x a)

/-- Antipode in the face fixing `i` and `j`. -/
def mate (x : Vertex n) (i j : Fin n) : Vertex n :=
  fun a => if a = i ∨ a = j then x a else !(x a)

theorem mate_swap (x : Vertex n) (i j : Fin n) : mate x i j = mate x j i := by
  funext a
  simp only [mate, or_comm]

def hamming (x y : Vertex n) : ℕ := (univ.filter fun i => x i ≠ y i).card

theorem hamming_mate (x : Vertex n) {i j : Fin n} (h : i ≠ j) :
    hamming x (mate x i j) = n - 2 := by
  have eq : (univ.filter fun a => x a ≠ mate x i j a) = univ \ {i, j} := by
    ext a
    by_cases hi : a = i <;> by_cases hj : a = j <;> simp [mate, hi, hj]
  unfold hamming
  rw [eq, card_sdiff_of_subset (subset_univ _), card_pair h, card_univ, Fintype.card_fin]

theorem hamming_antipode (x : Vertex n) (i : Fin n) :
    hamming x (antipode x i) = n - 1 := by
  have eq : (univ.filter fun a => x a ≠ antipode x i a) = univ.erase i := by
    ext a
    by_cases hi : a = i <;> simp [antipode, hi]
  unfold hamming
  rw [eq, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

theorem hamming_antipodes (x : Vertex n) {i j : Fin n} (h : i ≠ j) :
    hamming (antipode x i) (antipode x j) = 2 := by
  have eq : (univ.filter fun a => antipode x i a ≠ antipode x j a) = {i, j} := by
    ext a
    rw [mem_filter, mem_insert, mem_singleton]
    by_cases hi : a = i
    · subst a
      simp [antipode, h]
    by_cases hj : a = j
    · subst a
      simp [antipode, h.symm]
    simp [antipode, hi, hj]
  unfold hamming
  rw [eq, card_pair h]

theorem hamming_mates (x : Vertex n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    hamming (mate x i j) (mate x i k) = 2 := by
  have eq : (univ.filter fun a => mate x i j a ≠ mate x i k a) = {j, k} := by
    ext a
    rw [mem_filter, mem_insert, mem_singleton]
    by_cases hj : a = j
    · subst a
      simp [mate, hij.symm, hjk]
    by_cases hk : a = k
    · subst a
      simp [mate, hik.symm, hjk.symm]
    simp [mate, hj, hk]
  unfold hamming
  rw [eq, card_pair hjk]

theorem hamming_self (x : Vertex n) : hamming x x = 0 := by
  simp [hamming]

/-- In a coordinate layer only edges fixing the target may be exceptional. -/
def ordinary (t : Option (Fin n)) (s : Finset (Fin n)) : Finset (Fin n) :=
  match t with
  | none => s
  | some k => s.erase k

theorem mem_ordinary (t : Option (Fin n)) (s : Finset (Fin n)) (j : Fin n) :
    j ∈ ordinary t s ↔ j ∈ s ∧ t ≠ some j := by
  cases t with
  | none => simp [ordinary]
  | some k => simp [ordinary, and_comm, ne_comm]

theorem ordinary_small_iff (k : Fin n) (s : Finset (Fin n)) :
    (ordinary (some k) s).card ≤ 1 ↔ s.card ≤ 2 ∧ (s.card = 2 → k ∈ s) := by
  change (s.erase k).card ≤ 1 ↔ _
  by_cases hk : k ∈ s
  · have hc := card_erase_add_one hk
    simp only [hk, implies_true, and_true]
    omega
  rw [erase_eq_of_notMem hk]
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  rintro ⟨h, h₂⟩
  have hne : s.card ≠ 2 := fun e => hk (h₂ e)
  omega

def Full (M : Marks n) (x : Vertex n) : Prop := ∀ i, i ∈ M x

/-- The two possible predicates for membership in each layer. -/
def Shape (M : Marks n) (T : Targets n) : Prop :=
  (∀ i b, T i b = none → ∃ p : ℕ, p < 2 ∧ ∀ x : Vertex n, x i = b →
    (i ∈ M x ↔ parity x = p)) ∧
  (∀ i b k, T i b = some k → k ≠ i ∧ ∃ v : Bool, ∀ x : Vertex n, x i = b →
    (i ∈ M x ↔ x k = v))

/-- The mark count (*) in a layer missing its mark. -/
def MarkBound (M : Marks n) (T : Targets n) : Prop :=
  ∀ x i, i ∉ M x → (ordinary (T i (x i)) (M x)).card ≤ 1

/-- A fifth coordinate can be chosen even if the exclusions repeat. -/
theorem outside_four (hn : 5 ≤ n) (i j k l : Fin n) :
    ∃ a : Fin n, a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l := by
  have h₁ := card_insert_le i ({j, k, l} : Finset (Fin n))
  have h₂ := card_insert_le j ({k, l} : Finset (Fin n))
  have h₃ := card_insert_le k ({l} : Finset (Fin n))
  have h₄ := card_singleton l
  have h : ({i, j, k, l} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨a, by simpa only [mem_insert, mem_singleton, not_or] using ha⟩

end CubeLayer

#print axioms CubeLayer.Vertex
#print axioms CubeLayer.Targets
#print axioms CubeLayer.Marks
#print axioms CubeLayer.flip
#print axioms CubeLayer.flip_self
#print axioms CubeLayer.flip_other
#print axioms CubeLayer.flip_twice
#print axioms CubeLayer.ones
#print axioms CubeLayer.parity
#print axioms CubeLayer.ones_flip_true
#print axioms CubeLayer.parity_flip_true
#print axioms CubeLayer.parity_flip
#print axioms CubeLayer.parity_two_flips
#print axioms CubeLayer.antipode
#print axioms CubeLayer.mate
#print axioms CubeLayer.mate_swap
#print axioms CubeLayer.hamming
#print axioms CubeLayer.hamming_mate
#print axioms CubeLayer.hamming_antipode
#print axioms CubeLayer.hamming_antipodes
#print axioms CubeLayer.hamming_mates
#print axioms CubeLayer.hamming_self
#print axioms CubeLayer.ordinary
#print axioms CubeLayer.mem_ordinary
#print axioms CubeLayer.ordinary_small_iff
#print axioms CubeLayer.Full
#print axioms CubeLayer.Shape
#print axioms CubeLayer.MarkBound
#print axioms CubeLayer.outside_four
