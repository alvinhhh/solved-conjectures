import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Three-slice reduction for the mixed additive triple problem over F₃. -/

open Finset
noncomputable section

namespace TernaryHyperplane

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

/-- Number of points of B lost under translation by v. -/
def shiftLoss (B : Finset V) (v : V) : ℝ :=
  ((B.filter fun x => x + v ∉ B).card : ℝ)

/-- Total loss over the shifts in A. -/
def loss (A B : Finset V) : ℝ := ∑ v ∈ A, shiftLoss B v

theorem shiftLoss_neg (B : Finset V) (v : V) : shiftLoss B (-v) = shiftLoss B v := by
  have h : (B.filter fun x => x + -v ∈ B).card = (B.filter fun x => x + v ∈ B).card := by
    refine card_bij (fun x _ => x + -v) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx, hv⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hv, by simpa using hx⟩
    · exact fun _ _ _ _ h => add_right_cancel h
    · intro y hy
      obtain ⟨hy, hv⟩ := mem_filter.mp hy
      exact ⟨y + v, mem_filter.mpr ⟨hv, by simpa using hy⟩, by simp⟩
  have h₁ := card_filter_add_card_filter_not (s := B) (fun x => x + -v ∈ B)
  have h₂ := card_filter_add_card_filter_not (s := B) (fun x => x + v ∈ B)
  unfold shiftLoss
  exact congrArg Nat.cast (add_left_cancel ((congrArg (· + _) h.symm).trans (h₁.trans h₂.symm)))

variable [Module (ZMod 3) V] (f : V →ₗ[ZMod 3] ZMod 3)

/-- Points with a fixed value under f, still in the ambient space. -/
def fiber (B : Finset V) (i : ZMod 3) : Finset V := B.filter fun x => f x = i

omit [DecidableEq V] in
theorem fiber_card_sum (B : Finset V) : ∑ i, (fiber f B i).card = B.card :=
  (card_eq_sum_card_fiberwise (f := f) (t := univ) (s := B)
    (fun _ _ => mem_univ _)).symm

/-- Survivors from slice i inject into the destination slice. -/
theorem fiber_gap_le_shiftLoss (B : Finset V) (v : V) (i : ZMod 3) :
    ((fiber f B i).card : ℝ) - (fiber f B (i + f v)).card ≤ shiftLoss B v := by
  let S := fiber f B i
  have hs : (S.filter fun x => x + v ∈ B).card ≤ (fiber f B (i + f v)).card := by
    apply card_le_card_of_injOn (· + v)
    · intro x hx
      obtain ⟨hx, hv⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hv, by rw [map_add, (mem_filter.mp hx).2]⟩
    · exact fun _ _ _ _ h => add_right_cancel h
  have hl : (S.filter fun x => x + v ∉ B).card ≤ (B.filter fun x => x + v ∉ B).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hx, hv⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, hv⟩
  have h := Nat.add_le_add hs hl
  rw [card_filter_add_card_filter_not] at h
  unfold shiftLoss
  rw [sub_le_iff_le_add', ← Nat.cast_add]
  exact Nat.cast_le.mpr h

private theorem three_directions :
    ∀ c : ZMod 3, c ≠ 0 → ∀ i j : ZMod 3, i = j ∨ i + c = j ∨ i + -c = j := by
  decide

/-- Over F₃ either v or its negative takes any given slice to any other one. -/
theorem outside_gap (B : Finset V) (v : V) (hv : f v ≠ 0) (i j : ZMod 3) :
    ((fiber f B i).card : ℝ) - (fiber f B j).card ≤ shiftLoss B v := by
  rcases three_directions (f v) hv i j with rfl | rfl | rfl
  · rw [sub_self]
    exact Nat.cast_nonneg _
  · exact fiber_gap_le_shiftLoss f B v i
  · simpa only [map_neg, shiftLoss_neg] using fiber_gap_le_shiftLoss f B (-v) i

variable (hf : f ≠ 0)

/-- Representatives, chosen linearly so that the zero slice uses the identity. -/
def rep (i : ZMod 3) : V := i • (LinearMap.surjective hf 1).choose

omit [DecidableEq V] in
@[simp] theorem map_rep (i : ZMod 3) : f (rep f hf i) = i := by
  simp [rep, (LinearMap.surjective hf 1).choose_spec]

omit [DecidableEq V] in
@[simp] theorem rep_zero : rep f hf 0 = 0 := by simp [rep]

def embed (i : ZMod 3) : f.ker ↪ V where
  toFun x := (x : V) + rep f hf i
  inj' := fun _ _ h => Subtype.ext (add_right_cancel h)

section Slices

variable [Fintype f.ker]

/-- The i-th slice in kernel coordinates. Use index zero for the shifts in A. -/
def slice (B : Finset V) (i : ZMod 3) : Finset f.ker :=
  univ.filter fun x => (x : V) + rep f hf i ∈ B

@[simp] theorem mem_slice (B : Finset V) (i : ZMod 3) (x : f.ker) :
    x ∈ slice f hf B i ↔ (x : V) + rep f hf i ∈ B := by simp [slice]

theorem map_slice (B : Finset V) (i : ZMod 3) :
    (slice f hf B i).map (embed f hf i) = fiber f B i := by
  ext y
  rw [mem_map, fiber, mem_filter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx0 : f x = 0 := x.property
    refine ⟨(mem_slice f hf B i x).mp hx, ?_⟩
    change f ((x : V) + rep f hf i) = i
    rw [map_add, hx0, zero_add, map_rep]
  · rintro ⟨hy, hfy⟩
    let x : f.ker := ⟨y - rep f hf i, LinearMap.mem_ker.mpr (by simp [hfy])⟩
    exact ⟨x, by simpa [x] using hy, sub_add_cancel y (rep f hf i)⟩

theorem slice_card (B : Finset V) (i : ZMod 3) :
    (slice f hf B i).card = (fiber f B i).card := by
  rw [← map_slice f hf, card_map]

theorem slice_card_sum (B : Finset V) : ∑ i, (slice f hf B i).card = B.card := by
  simp only [slice_card, fiber_card_sum]

theorem inside_card_add_outside (A : Finset V) :
    (slice f hf A 0).card + (A.filter fun v => f v ≠ 0).card = A.card := by
  rw [slice_card]
  exact card_filter_add_card_filter_not (fun v => f v = 0)

theorem slice_filter (B : Finset V) (i : ZMod 3) (v : f.ker) :
    slice f hf (B.filter fun x => x + (v : V) ∉ B) i =
      (slice f hf B i).filter fun x => x + v ∉ slice f hf B i := by
  ext x
  simp [add_right_comm (x : V) (rep f hf i) (v : V)]

theorem shiftLoss_inside (B : Finset V) (v : f.ker) :
    shiftLoss B (v : V) = ∑ i, shiftLoss (slice f hf B i) v := by
  unfold shiftLoss
  rw [← slice_card_sum f hf (B.filter fun x => x + (v : V) ∉ B), Nat.cast_sum]
  simp only [slice_filter]

theorem loss_inside (A B : Finset V) :
    loss (fiber f A 0) B = ∑ i, loss (slice f hf A 0) (slice f hf B i) := by
  unfold loss
  rw [← map_slice f hf A 0, sum_map, sum_comm (s := univ)]
  apply sum_congr rfl
  intro v _
  change shiftLoss B ((v : V) + rep f hf 0) = _
  rw [rep_zero, add_zero]
  exact shiftLoss_inside f hf B v

/-- Difference of largest and smallest slice sizes, in unnormalized coordinates. -/
def spread (x y z : ℝ) : ℝ := max (max x y) z - min (min x y) z

private theorem spread_le {g : ZMod 3 → ℝ} {r : ℝ}
    (h : ∀ i j, g i - g j ≤ r) : spread (g 0) (g 1) (g 2) ≤ r := by
  have hi (i : ZMod 3) : g i ≤ r + min (min (g 0) (g 1)) (g 2) := by
    rw [add_min, add_min]
    exact le_min (le_min (sub_le_iff_le_add.mp (h i 0)) (sub_le_iff_le_add.mp (h i 1)))
      (sub_le_iff_le_add.mp (h i 2))
  exact sub_le_iff_le_add.mpr (max_le (max_le (hi 0) (hi 1)) (hi 2))

theorem outside_loss (A B : Finset V) :
    ((A.filter fun v => f v ≠ 0).card : ℝ) *
      spread (slice f hf B 0).card (slice f hf B 1).card (slice f hf B 2).card ≤
      loss (A.filter fun v => f v ≠ 0) B := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro v hv
  apply spread_le (g := fun i => ((slice f hf B i).card : ℝ))
  intro i j
  rw [slice_card, slice_card]
  exact outside_gap f B v (mem_filter.mp hv).2 i j

/-- Three-slice inequality with the shifts and all slices living in the same kernel. -/
theorem loss_reduction (A B : Finset V) :
    (∑ i, loss (slice f hf A 0) (slice f hf B i)) +
      ((A.filter fun v => f v ≠ 0).card : ℝ) *
        spread (slice f hf B 0).card (slice f hf B 1).card (slice f hf B 2).card ≤
    loss A B := by
  rw [← loss_inside]
  exact (add_le_add (le_refl _) (outside_loss f hf A B)).trans_eq
    (sum_filter_add_sum_filter_not A (fun v => f v = 0) (shiftLoss B))

theorem sum_three {M : Type*} [AddCommMonoid M] (g : ZMod 3 → M) :
    ∑ i, g i = g 0 + g 1 + g 2 := by
  rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

variable [Fintype V]

include hf in
theorem card_ker : 3 * Fintype.card f.ker = Fintype.card V := by
  have h := slice_card_sum f hf univ
  simpa [slice, ZMod.card] using h

end Slices

variable [Fintype V]

omit [DecidableEq V] in
include hf in
theorem finrank_ker :
    Module.finrank (ZMod 3) f.ker + 1 = Module.finrank (ZMod 3) V := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hf), finrank_top,
    Module.finrank_self, add_comm] at h
  exact h

omit [DecidableEq V] in
include hf in
theorem finrank_ker_lt :
    Module.finrank (ZMod 3) f.ker < Module.finrank (ZMod 3) V :=
  (Nat.lt_succ_self _).trans_eq (finrank_ker f hf)

/-- Induction interface. The kernel's finite enumeration is local to the statement.
The shift count splits exactly, and the three slice sizes sum to the original size. -/
theorem three_slice_reduction (A B : Finset V) :
    letI : Fintype f.ker := Fintype.ofFinite _
    let A₀ := slice f hf A 0
    let B₀ := slice f hf B 0
    let B₁ := slice f hf B 1
    let B₂ := slice f hf B 2
    let b := (A.filter fun v => f v ≠ 0).card
    3 * Fintype.card f.ker = Fintype.card V ∧
    Module.finrank (ZMod 3) f.ker < Module.finrank (ZMod 3) V ∧
    A₀.card = (fiber f A 0).card ∧ A₀.card + b = A.card ∧
    B₀.card = (fiber f B 0).card ∧ B₁.card = (fiber f B 1).card ∧
    B₂.card = (fiber f B 2).card ∧ B₀.card + B₁.card + B₂.card = B.card ∧
    loss A₀ B₀ + loss A₀ B₁ + loss A₀ B₂ +
      (b : ℝ) * spread B₀.card B₁.card B₂.card ≤ loss A B := by
  let _ : Fintype f.ker := Fintype.ofFinite _
  exact ⟨card_ker f hf, finrank_ker_lt f hf, slice_card f hf A 0,
    inside_card_add_outside f hf A, slice_card f hf B 0, slice_card f hf B 1,
    slice_card f hf B 2, by simpa only [sum_three] using slice_card_sum f hf B,
    by simpa only [sum_three] using loss_reduction f hf A B⟩

#print axioms shiftLoss_neg
#print axioms outside_gap
#print axioms map_slice
#print axioms loss_inside
#print axioms loss_reduction
#print axioms card_ker
#print axioms finrank_ker
#print axioms three_slice_reduction

end TernaryHyperplane
