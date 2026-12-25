import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

namespace RigidVote

variable {r : ℕ}

def row (i : Fin r) : Finset (Fin r × Fin r) :=
  Finset.univ.filter (fun p => p.1 = i)

def col (j : Fin r) : Finset (Fin r × Fin r) :=
  Finset.univ.filter (fun p => p.2 = j)

private abbrev Cell (r : ℕ) := Fin r × Fin r

theorem card_row (i : Fin r) : (row i).card = r := by
  have h : row i = ({i} : Finset (Fin r)) ×ˢ Finset.univ := by
    ext p
    simp only [row, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, true_and, and_true]
  simp [h]

theorem card_col (j : Fin r) : (col j).card = r := by
  have h : col j = Finset.univ ×ˢ ({j} : Finset (Fin r)) := by
    ext p
    simp only [col, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, true_and]
  simp [h]

private def bit (s : Finset (Cell r)) (p : Cell r) : ℤ :=
  if p ∈ s then 1 else 0

/-- Sum over one diagonal of the rectangle minus the sum over the other. -/
private def contrast (x : Cell r → ℤ) (d : Cell r × Cell r) : ℤ :=
  x d.1 + x d.2 - (x (d.1.1, d.2.2) + x (d.2.1, d.1.2))

private lemma contrast_bounds (x : Cell r → ℤ) (hx : ∀ p, 0 ≤ x p ∧ x p ≤ 1)
    (d : Cell r × Cell r) : -2 ≤ contrast x d ∧ contrast x d ≤ 2 := by
  have := hx d.1
  have := hx d.2
  have := hx (d.1.1, d.2.2)
  have := hx (d.2.1, d.1.2)
  unfold contrast
  omega

private def coeff (d : Cell r × Cell r) (p : Cell r) : ℤ :=
  contrast (fun q => if q = p then 1 else 0) d

private lemma sum_coeff (s : Finset (Cell r)) (d : Cell r × Cell r) :
    ∑ p ∈ s, coeff d p = contrast (bit s) d := by
  simp only [coeff, contrast, bit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq]

/-- Each step keeps the old equalities and imposes one new rectangle equality.
The new term has absolute value at most two, so it cannot cancel a nonzero
multiple of five. The same bound keeps each cell weight positive. -/
private lemma encode (hr : 3 ≤ r) (D : Finset (Cell r × Cell r)) :
    ∃ (w : Cell r → ℤ) (T : ℤ), 0 < T ∧ (∀ p, 0 < w p) ∧
      ∀ s : Finset (Cell r), (∑ p ∈ s, w p) = T ↔
        s.card = r ∧ ∀ d ∈ D, contrast (bit s) d = 0 := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, r, by omega, fun _ => by simp, ?_⟩
    intro s
    simp
  | @insert d D _ ih =>
    obtain ⟨w, T, hT, hw, he⟩ := ih
    refine ⟨fun p => 5 * w p + coeff d p, 5 * T, by omega, ?_, ?_⟩
    · intro p
      have hc : -2 ≤ coeff d p :=
        (contrast_bounds (fun q => if q = p then 1 else 0)
          (by intro q; split <;> omega) d).1
      have := hw p
      change 0 < 5 * w p + coeff d p
      omega
    · intro s
      have hc := contrast_bounds (bit s) (by intro p; unfold bit; split <;> omega) d
      have H : 5 * (∑ p ∈ s, w p) + contrast (bit s) d = 5 * T ↔
          (∑ p ∈ s, w p) = T ∧ contrast (bit s) d = 0 := by omega
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_coeff, H, he]
      rw [Finset.forall_mem_insert, and_assoc, @and_comm (contrast (bit s) d = 0)]

/-- A selected cell must lie in a full row or a full column. Otherwise two
missing neighbours give a rectangle with strictly positive contrast. -/
private lemma rigid (hr : 3 ≤ r) (s : Finset (Cell r)) (hs : s.card = r)
    (he : ∀ d, contrast (bit s) d = 0) :
    (∃ i, s = row i) ∨ (∃ j, s = col j) := by
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  by_cases hi : row i ⊆ s
  · exact Or.inl ⟨i, (Finset.eq_of_subset_of_card_le hi (by rw [card_row, hs])).symm⟩
  refine Or.inr ⟨j, (Finset.eq_of_subset_of_card_le ?_ (by rw [card_col, hs])).symm⟩
  obtain ⟨⟨a, k⟩, hak, hk⟩ := Finset.not_subset.mp hi
  have ha : a = i := (Finset.mem_filter.mp hak).2
  subst a
  rintro ⟨b, c⟩ hbc
  have hc : c = j := (Finset.mem_filter.mp hbc).2
  subst c
  by_contra hb
  have h := he ((i, j), (b, k))
  simp only [contrast, bit, ite_eq_left hij, ite_eq_right hk, ite_eq_right hb] at h
  split at h <;> omega

/-- Positive integer weights whose subsets of target weight are exactly
the rows and columns. -/
theorem magic (r : ℕ) (hr : 3 ≤ r) :
    ∃ (w : Fin r × Fin r → ℤ) (T : ℤ), 0 < T ∧ (∀ p, 0 < w p) ∧
      ∀ s : Finset (Fin r × Fin r), (∑ p ∈ s, w p) = T ↔
        (∃ i, s = row i) ∨ (∃ j, s = col j) := by
  obtain ⟨w, T, hT, hw, he⟩ := encode hr Finset.univ
  refine ⟨w, T, hT, hw, ?_⟩
  intro s
  rw [he]
  constructor
  · exact fun h => rigid hr s h.1 (fun d => h.2 d (Finset.mem_univ _))
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨card_row i, fun d _ => ?_⟩
      simp [contrast, bit, row]
    · refine ⟨card_col j, fun d _ => ?_⟩
      simp [contrast, bit, col, add_comm]

end RigidVote

#print axioms RigidVote.row
#print axioms RigidVote.col
#print axioms RigidVote.card_row
#print axioms RigidVote.card_col
#print axioms RigidVote.magic
