import FoldDiagram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

namespace FoldGap

private theorem total_eq_range (d : ℕ) (g : ℕ → ℕ) :
    total d g = ∑ i ∈ Finset.range d, g i := by
  induction d with
  | zero => simp [total]
  | succ d ih => rw [total, Finset.sum_range_succ, ih]

theorem total_eq_sum (d : ℕ) (g : ℕ → ℕ) :
    total d g = ∑ i : Fin d, g i.val := by
  rw [total_eq_range, Finset.sum_range]

private def bands (d start : ℕ) (g : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range d).biUnion fun i =>
    ({i} : Finset ℕ) ×ˢ Finset.Ico start (start + g i)

private theorem mem_bands (d start : ℕ) (g : ℕ → ℕ) (i j : ℕ) :
    (i, j) ∈ bands d start g ↔ i < d ∧ start ≤ j ∧ j < start + g i := by
  simp only [bands, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_Ico]
  constructor
  · rintro ⟨k, hk, rfl, hj⟩
    exact ⟨hk, hj⟩
  · exact fun h => ⟨i, h.1, rfl, h.2⟩

private theorem card_bands (d start : ℕ) (g : ℕ → ℕ) :
    (bands d start g).card = total d g := by
  unfold bands
  rw [Finset.card_biUnion, total_eq_range]
  · simp
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨x, y⟩ hi hj
    simp only [Finset.mem_product, Finset.mem_singleton] at hi hj
    exact hij (hi.1.symm.trans hj.1)

/-- The first d rows contain the square and arms. The legs start at row d. -/
theorem card_zone {μ : YoungDiagram} {d : ℕ} {a b : ℕ → ℕ}
    (h : ∀ i j, (i,j) ∈ μ ↔ zone d a b i j) :
    μ.card = d*d + total d a + total d b := by
  let top := bands d 0 (fun i => d + a i)
  let bottom := (bands d d b).image Prod.swap
  have ht (i j : ℕ) : (i, j) ∈ top ↔ i < d ∧ j < d + a i := by
    simp [top, mem_bands]
  have hb (i j : ℕ) : (i, j) ∈ bottom ↔ j < d ∧ d ≤ i ∧ i < d + b j := by
    change (i, j) ∈ (bands d d b).image Prod.swap ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨x, y⟩, hx, he⟩
      change (y, x) = (i, j) at he
      cases he
      exact (mem_bands d d b j i).mp hx
    · exact fun h' => ⟨(j, i), (mem_bands d d b j i).mpr h', rfl⟩
  have cover : μ.cells = top ∪ bottom := by
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, h, zone, Finset.mem_union, ht, hb]
    omega
  have disj : Disjoint top bottom := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨i, j⟩ hi hj
    exact (Nat.not_le_of_lt ((ht i j).mp hi).1) ((hb i j).mp hj).2.1
  have ct : top.card = d*d + total d a := by
    unfold top
    rw [card_bands, total_eq_range, total_eq_range, Finset.sum_add_distrib]
    simp
  have cb : bottom.card = total d b := by
    unfold bottom
    rw [Finset.card_image_of_injective _ Prod.swap_injective, card_bands]
  rw [YoungDiagram.card, cover, Finset.card_union_of_disjoint disj, ct, cb]

end FoldGap
