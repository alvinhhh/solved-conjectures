import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-! Finite edge colourings. Values on the diagonal are never used.
The representatives themselves index the blocks of a partition. -/
namespace SixGallai
open Finset

def B : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => 5 * B n

theorem B_zero : B 0 = 1 := by rw [B]

theorem B_one : B 1 = 2 := by rw [B]

theorem B_step (n : ℕ) : B (n + 2) = 5 * B n := by rw [B]

theorem B_double (n : ℕ) : 2 * B n ≤ B (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [B_zero, B_one]
  | one => rw [B_step, B_zero, B_one]; decide
  | more n h _ =>
    rw [B_step, show n + 2 + 1 = n + 1 + 2 by omega, B_step]
    omega

theorem B_positive (n : ℕ) : 1 ≤ B n := by
  induction n with
  | zero => rw [B_zero]
  | succ n h => have := B_double n; omega

theorem B_eq_one {n : ℕ} (h : B n = 1) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n => have := B_double n; have := B_positive n; omega

theorem B_even (a : ℕ) : B (2 * a) = 5 ^ a := by
  induction a with
  | zero => exact B_zero
  | succ a h => rw [Nat.mul_succ, B_step, h, Nat.pow_succ, Nat.mul_comm]

theorem B_odd (a : ℕ) : B (2 * a + 1) = 2 * 5 ^ a := by
  induction a with
  | zero => exact B_one
  | succ a h =>
    rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 2 by omega, B_step, h, Nat.pow_succ,
      Nat.mul_comm 5, Nat.mul_assoc]

/-- The candidate upper bound for a palette of size `t` with `d` allowed triangle colours. -/
def bound (t d : ℕ) : ℕ := B t + if t % 2 = 0 then 0 else min d (t - 2)

variable {V C : Type*}

/-- Undirected edge colours. -/
def Symm (col : V → V → C) : Prop := ∀ x y, col x y = col y x

/-- Only membership is required, so the palette may have unused colours. -/
def Palette (col : V → V → C) (U : Finset V) (K : Finset C) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → col x y ∈ K

def Triangle (col : V → V → C) (U : Finset V) (c : C) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ col x y = c ∧ col x z = c ∧ col y z = c

def Allowed (col : V → V → C) (U : Finset V) (S : Finset C) : Prop :=
  ∀ c, Triangle col U c → c ∈ S

def NoMono (col : V → V → C) (U : Finset V) : Prop :=
  ∀ c, ¬ Triangle col U c

def Gallai (col : V → V → C) (U : Finset V) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z →
    col x y = col x z ∨ col x y = col y z ∨ col x z = col y z

/-- Two colours may coincide. This includes monochromatic cliques. -/
def Admissible (col : V → V → C) (U : Finset V) : Prop :=
  ∀ T ⊆ U, ∀ L : Finset C, L.card ≤ 2 → Palette col T L → T.card ≤ 5

variable [DecidableEq V] [DecidableEq C]

def incident (col : V → V → C) (U : Finset V) (v : V) : Finset C :=
  (U.erase v).image (col v)

def Cut (col : V → V → C) (U A Z : Finset V) (r : C) : Prop :=
  A.Nonempty ∧ Z.Nonempty ∧ Disjoint A Z ∧ A ∪ Z = U ∧
  ∀ x ∈ A, ∀ y ∈ Z, col x y = r

/-- The ordinary Gallai partition. Only the edges between different blocks are restricted. -/
def Partition (col : V → V → C) (U I : Finset V) (X : V → Finset V) (R : Finset C) : Prop :=
  2 ≤ I.card ∧ R.card ≤ 2 ∧ I.biUnion X = U ∧ (I : Set V).PairwiseDisjoint X ∧
  (∀ i ∈ I, i ∈ X i) ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → col i j ∈ R ∧
    ∀ x ∈ X i, ∀ y ∈ X j, col x y = col i j

def Sees (col : V → V → C) (I : Finset V) (R : Finset C) : Prop :=
  ∀ i ∈ I, ∀ c ∈ R, ∃ j ∈ I, i ≠ j ∧ col i j = c

/-- This is the sole external partition input on induced subgraphs. -/
def Splits (col : V → V → C) (U : Finset V) : Prop :=
  ∀ W ⊆ U, 2 ≤ W.card → ∃ I X R, Partition col W I X R

variable {col : V → V → C} {U W I : Finset V} {X : V → Finset V} {K R : Finset C}

omit [DecidableEq V] [DecidableEq C] in
theorem Palette.restrict (p : Palette col U K) (h : W ⊆ U) : Palette col W K :=
  fun x hx y hy => p x (h hx) y (h hy)

omit [DecidableEq V] [DecidableEq C] in
theorem Triangle.extend {c : C} (t : Triangle col W c) (h : W ⊆ U) : Triangle col U c := by
  obtain ⟨x, hx, y, hy, z, hz, e⟩ := t
  exact ⟨x, h hx, y, h hy, z, h hz, e⟩

omit [DecidableEq V] [DecidableEq C] in
theorem NoMono.restrict (a : NoMono col U) (h : W ⊆ U) : NoMono col W :=
  fun c t => a c (t.extend h)

omit [DecidableEq V] [DecidableEq C] in
theorem Admissible.restrict (a : Admissible col U) (h : W ⊆ U) : Admissible col W :=
  fun T ht => a T (Subset.trans ht h)

omit [DecidableEq V] [DecidableEq C] in
theorem Gallai.restrict (g : Gallai col U) (h : W ⊆ U) : Gallai col W :=
  fun x hx y hy z hz => g x (h hx) y (h hy) z (h hz)

omit [DecidableEq C] in
theorem Splits.restrict (p : Splits col U) (h : W ⊆ U) : Splits col W :=
  fun T ht => p T (Subset.trans ht h)

omit [DecidableEq C] in
theorem Partition.block_subset (p : Partition col U I X R) {i : V} (hi : i ∈ I) : X i ⊆ U := by
  rw [← p.2.2.1]
  exact fun _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩

omit [DecidableEq C] in
theorem Partition.reps (p : Partition col U I X R) : I ⊆ U :=
  fun i hi => p.block_subset hi (p.2.2.2.2.1 i hi)

omit [DecidableEq C] in
theorem Partition.reduced (p : Partition col U I X R) : Palette col I R :=
  fun i hi j hj hn => (p.2.2.2.2.2 i hi j hj hn).1

omit [DecidableEq C] in
theorem Partition.order (p : Partition col U I X R) : U.card = ∑ i ∈ I, (X i).card := by
  rw [← p.2.2.1, card_biUnion p.2.2.2.1]

theorem Palette.incident_subset (p : Palette col U K) {x : V} (hx : x ∈ U) :
    incident col U x ⊆ K := by
  intro c hc
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
  exact p x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm

end SixGallai

#print axioms SixGallai.B
#print axioms SixGallai.B_zero
#print axioms SixGallai.B_one
#print axioms SixGallai.B_step
#print axioms SixGallai.B_double
#print axioms SixGallai.B_positive
#print axioms SixGallai.B_eq_one
#print axioms SixGallai.B_even
#print axioms SixGallai.B_odd
#print axioms SixGallai.bound
#print axioms SixGallai.Symm
#print axioms SixGallai.Palette
#print axioms SixGallai.Triangle
#print axioms SixGallai.Allowed
#print axioms SixGallai.NoMono
#print axioms SixGallai.Gallai
#print axioms SixGallai.Admissible
#print axioms SixGallai.incident
#print axioms SixGallai.Cut
#print axioms SixGallai.Partition
#print axioms SixGallai.Sees
#print axioms SixGallai.Splits
#print axioms SixGallai.Palette.restrict
#print axioms SixGallai.Triangle.extend
#print axioms SixGallai.NoMono.restrict
#print axioms SixGallai.Admissible.restrict
#print axioms SixGallai.Gallai.restrict
#print axioms SixGallai.Splits.restrict
#print axioms SixGallai.Partition.block_subset
#print axioms SixGallai.Partition.reps
#print axioms SixGallai.Partition.reduced
#print axioms SixGallai.Partition.order
#print axioms SixGallai.Palette.incident_subset
