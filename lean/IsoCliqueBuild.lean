import IsoCliqueLower

/-!
# Realizing the prescribed clique isolation numbers

Draw the rows of a partition, joining distinct cells precisely when they
share a column. The row of index `i` is a minimum isolating set for cliques
of size `i + 1`. Its size counts the columns reaching that row.
-/

namespace CliqueIsolation

open Finset

private def row (a : ℕ → ℕ) (i : ℕ) : Finset (ℕ × ℕ) :=
  (range (a i)).image fun j => (i, j)

private def cells (k : ℕ) (a : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  (range k).biUnion (row a)

private def adjacent (x y : ℕ × ℕ) : Prop :=
  x ≠ y ∧ x.2 = y.2

variable {k i : ℕ} {a : ℕ → ℕ} {x : ℕ × ℕ}

private theorem mem_row : x ∈ row a i ↔ x.1 = i ∧ x.2 < a i := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact ⟨rfl, mem_range.mp hj⟩
  · rintro ⟨rfl, hj⟩
    exact mem_image.mpr ⟨x.2, mem_range.mpr hj, rfl⟩

private theorem mem_cells : x ∈ cells k a ↔ x.1 < k ∧ x.2 < a x.1 := by
  constructor
  · intro h
    obtain ⟨r, hr, hx⟩ := mem_biUnion.mp h
    obtain ⟨rfl, hj⟩ := mem_row.mp hx
    exact ⟨mem_range.mp hr, hj⟩
  · rintro ⟨hr, hj⟩
    exact mem_biUnion.mpr ⟨x.1, mem_range.mpr hr, mem_row.mpr ⟨rfl, hj⟩⟩

private theorem row_card (a : ℕ → ℕ) (i : ℕ) : (row a i).card = a i := by
  unfold row
  rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), card_range]

private theorem cells_card (k : ℕ) (a : ℕ → ℕ) :
    (cells k a).card = ∑ i ∈ range k, a i := by
  have hdisj : (↑(range k) : Set ℕ).PairwiseDisjoint (row a) := by
    intro r _ s _ hrs
    refine disjoint_left.mpr fun x hr hs => hrs ?_
    exact (mem_row.mp hr).1.symm.trans (mem_row.mp hs).1
  exact (card_biUnion hdisj).trans (sum_congr rfl fun i _ => row_card a i)

/-- A clique of size `i + 1` contains a vertex at row `i` or higher. -/
private theorem high_vertex {C : Finset (ℕ × ℕ)} (hc : C.card = i + 1)
    (hcl : IsClique adjacent C) : ∃ y ∈ C, i ≤ y.1 := by
  by_contra h
  have hle : C.card ≤ (range i).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro y hy
      exact mem_range.mpr (lt_of_not_ge fun hiy => h ⟨y, hy, hiy⟩)
    · intro x hx y hy hxy
      by_contra hne
      exact hne (Prod.ext hxy (hcl x hx y hy hne).2)
  rw [hc, card_range] at hle
  exact Nat.not_succ_le_self i hle

private theorem row_isolates (ha : AntitoneOn a ↑(range k)) (hi : i < k) :
    Isolates adjacent (cells k a) (i + 1) (row a i) := by
  refine ⟨fun _ hx => mem_biUnion.mpr ⟨i, mem_range.mpr hi, hx⟩, fun C hC hc hcl => ?_⟩
  obtain ⟨y, hy, hiy⟩ := high_vertex hc hcl
  obtain ⟨hr, hj⟩ := mem_cells.mp (hC hy)
  have hji : y.2 < a i := hj.trans_le (ha (mem_range.mpr hi) (mem_range.mpr hr) hiy)
  refine ⟨(i, y.2), mem_row.mpr ⟨rfl, hji⟩, y, hy, ?_⟩
  exact or_iff_not_imp_left.mpr fun hne => ⟨hne, rfl⟩

/-- The first `i + 1` cells in each column meeting row `i` form a clique.
Every isolating set must therefore use each such column. -/
private theorem row_lower (ha : AntitoneOn a ↑(range k)) (hi : i < k)
    (D : Finset (ℕ × ℕ)) (hD : Isolates adjacent (cells k a) (i + 1) D) :
    a i ≤ D.card := by
  have hsub : range (a i) ⊆ D.image Prod.snd := by
    intro j hj
    let C := (range (i + 1)).image fun r => (r, j)
    have hC : C ⊆ cells k a := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      have hri : r ≤ i := Nat.le_of_lt_succ (mem_range.mp hr)
      have hrk := hri.trans_lt hi
      have hle := ha (mem_range.mpr hrk) (mem_range.mpr hi) hri
      exact mem_cells.mpr ⟨hrk, (mem_range.mp hj).trans_le hle⟩
    have hc : C.card = i + 1 := by
      unfold C
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), card_range]
    have hcol : ∀ y ∈ C, y.2 = j := by
      intro y hy
      obtain ⟨r, _, rfl⟩ := mem_image.mp hy
      rfl
    have hcl : IsClique adjacent C := fun x hx y hy hne =>
      ⟨hne, (hcol x hx).trans (hcol y hy).symm⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hD.2 C hC hc hcl
    refine mem_image.mpr ⟨x, hx, ?_⟩
    rcases hxy with rfl | hadj
    · exact hcol x hy
    · exact hadj.2.trans (hcol y hy)
  exact (card_range (a i)).symm.le.trans ((card_le_card hsub).trans card_image_le)

/-- The column graph realizes all specified entries and vanishes beyond the list. -/
theorem construct (k : ℕ) (a : ℕ → ℕ) (ha : AntitoneOn a ↑(range k)) :
    ∃ (E : (ℕ × ℕ) → (ℕ × ℕ) → Prop) (V : Finset (ℕ × ℕ)),
      Std.Symm E ∧ Std.Irrefl E ∧ V.card = ∑ i ∈ range k, a i ∧
      (∀ i < k, IsNumber E V (i + 1) (a i)) ∧ (∀ i ≥ k, IsNumber E V (i + 1) 0) := by
  refine ⟨adjacent, cells k a, ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩,
    ⟨fun _ h => h.1 rfl⟩, cells_card k a, fun i hi => ?_, fun i hi => ?_⟩
  · exact ⟨⟨row a i, row_isolates ha hi, row_card a i⟩, row_lower ha hi⟩
  · refine ⟨⟨∅, ⟨empty_subset _, fun C hC hc hcl => ?_⟩, rfl⟩, fun _ _ => Nat.zero_le _⟩
    obtain ⟨y, hy, hiy⟩ := high_vertex hc hcl
    exact (not_lt_of_ge (hi.trans hiy) (mem_cells.mp (hC hy)).1).elim

end CliqueIsolation

#print axioms CliqueIsolation.construct
