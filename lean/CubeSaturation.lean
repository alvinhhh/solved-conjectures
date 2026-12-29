import CubeCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CubeLayer

open Finset
open scoped Classical

variable {α C : Type} [Fintype C]

private noncomputable def colorsAt (p : C → α → Prop) (x : α) : Finset C :=
  univ.filter fun c => p c x

private theorem mem_colorsAt {p : C → α → Prop} {x : α} {c : C} :
    c ∈ colorsAt p x ↔ p c x := by
  simp [colorsAt]

private theorem count_filter (s : Finset α) (f : α → Prop) [DecidablePred f] :
    (s.filter f).card = ∑ x ∈ s, if f x then (1 : ℕ) else 0 := by
  rw [← sum_filter]
  simp

/-- Count incidences first by color and then by point. -/
private theorem incidences (s : Finset α) (p : C → α → Prop) [∀ c, DecidablePred (p c)] :
    ∑ c, (s.filter (p c)).card = ∑ x ∈ s, (colorsAt p x).card := by
  simp only [colorsAt, count_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun c _ => ?_
  by_cases h : p c x <;> simp [h]

private theorem capacity (k : ℕ) : (∑ _ : C, k) = k * Fintype.card C := by
  simp [Nat.mul_comm]

/-- When the total capacity equals the size of a cover, every color is full
and every point has just one color. -/
theorem saturate (s : Finset α) (p : C → α → Prop) [∀ c, DecidablePred (p c)]
    (k : ℕ) (hs : s.card = k * Fintype.card C) (hc : ∀ x ∈ s, ∃ c, p c x)
    (hb : ∀ c, (s.filter (p c)).card ≤ k) :
    (∀ c, (s.filter (p c)).card = k) ∧
      (∀ x ∈ s, ∀ c d, p c x → p d x → c = d) := by
  have lower : ∀ x ∈ s, 1 ≤ (colorsAt p x).card := by
    intro x hx
    obtain ⟨c, h⟩ := hc x hx
    exact card_pos.mpr ⟨c, mem_colorsAt.mpr h⟩
  have total : (∑ x ∈ s, (1 : ℕ)) = ∑ _ : C, k := by
    rw [capacity]
    simpa using hs
  have tight : (∑ c, (s.filter (p c)).card) = ∑ _ : C, k := by
    refine le_antisymm (sum_le_sum fun c _ => hb c) ?_
    rw [← total, incidences]
    exact sum_le_sum lower
  constructor
  · intro c
    exact (sum_eq_sum_iff_of_le (fun i _ => hb i)).mp tight c (mem_univ c)
  · intro x hx c d hcx hdx
    rw [incidences] at tight
    have one := (sum_eq_sum_iff_of_le lower).mp (total.trans tight.symm) x hx
    exact card_le_one_iff.mp one.ge (mem_colorsAt.mpr hcx) (mem_colorsAt.mpr hdx)

/-- For disjoint color classes the incidence count is the size of their union. -/
theorem disjoint_size (s : Finset α) (p : C → α → Prop) [∀ c, DecidablePred (p c)]
    [DecidablePred (fun x => ∃ c, p c x)] (k : ℕ)
    (hd : ∀ x ∈ s, ∀ c d, p c x → p d x → c = d)
    (he : ∀ c, (s.filter (p c)).card = k) :
    (s.filter (fun x => ∃ c, p c x)).card = k * Fintype.card C := by
  have full : (∑ c, (s.filter (p c)).card) = ∑ _ : C, k :=
    sum_congr rfl fun c _ => he c
  rw [count_filter, ← capacity, ← full, incidences]
  refine sum_congr rfl fun x hx => ?_
  split
  · rename_i h
    obtain ⟨c, hc⟩ := h
    refine le_antisymm (card_pos.mpr ⟨c, mem_colorsAt.mpr hc⟩) (card_le_one_iff.mpr ?_)
    intro a b ha hb
    exact hd x hx a b (mem_colorsAt.mp ha) (mem_colorsAt.mp hb)
  · rename_i h
    have empty : colorsAt p x = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc =>
      h ⟨c, mem_colorsAt.mp hc⟩
    rw [empty, card_empty]

end CubeLayer
