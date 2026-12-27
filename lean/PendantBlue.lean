import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Incidence bounds for deleting one column from a red neighbourhood matrix. -/

namespace PendantBlue

variable {R C : Type*} [DecidableEq C]
variable {X : Finset R} {D β : Finset C} {N : R → Finset C} {d ℓ t p : ℕ}

private theorem many_deletions {S : Finset C} (hD : D.card = 2 * d)
    (hS : S ⊆ D) (hdeg : d ≤ S.card) :
    d ≤ (D.filter fun y => d ≤ (S.erase y).card).card := by
  by_cases he : S.card = d
  · have hsub : D \ S ⊆ D.filter fun y => d ≤ (S.erase y).card := by
      intro y hy
      obtain ⟨hyD, hyS⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_filter.mpr ⟨hyD, by rw [Finset.erase_eq_of_notMem hyS, he]⟩
    apply le_trans _ (Finset.card_le_card hsub)
    rw [Finset.card_sdiff_of_subset hS, hD, he]
    omega
  · have hsub : D ⊆ D.filter fun y => d ≤ (S.erase y).card := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨hy, le_trans (by omega) Finset.pred_card_le_card_erase⟩
    exact le_trans (by omega) (Finset.card_le_card hsub)

/-- Some column can be deleted while preserving degree at least d for at least
half the rows. The doubled inequality includes the ceiling for odd row counts. -/
theorem exists_half_eligible (hd : 0 < d) (hD : D.card = 2 * d)
    (hN : ∀ x ∈ X, N x ⊆ D) (hdeg : ∀ x ∈ X, d ≤ (N x).card) :
    ∃ y ∈ D, X.card ≤ 2 * (X.filter fun x => d ≤ ((N x).erase y).card).card := by
  let r := fun (x : R) (y : C) => d ≤ ((N x).erase y).card
  have htotal : X.card * d ≤ ∑ y ∈ D, (X.bipartiteBelow r y).card := by
    rw [← Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    calc
      X.card * d = ∑ _x ∈ X, d := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ x ∈ X, (D.bipartiteAbove r x).card :=
        Finset.sum_le_sum fun x hx => many_deletions hD (hN x hx) (hdeg x hx)
  have havg : (∑ _y ∈ D, X.card) ≤ ∑ y ∈ D, 2 * (X.bipartiteBelow r y).card := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum, hD, Nat.mul_assoc,
      Nat.mul_comm d X.card]
    exact Nat.mul_le_mul_left 2 htotal
  exact Finset.exists_le_of_sum_le (Finset.card_pos.mp (by omega)) havg

private theorem choose_rows {y : C}
    (h : p ≤ (X.filter fun x => d ≤ ((N x).erase y).card).card) :
    ∃ S ⊆ X, S.card = p ∧ ∀ x ∈ S, d ≤ ((N x).erase y).card := by
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq h
  exact ⟨S, fun _ hx => (Finset.mem_filter.mp (hS hx)).1, hcard,
    fun _ hx => (Finset.mem_filter.mp (hS hx)).2⟩

/-- In the blue-cycle case of Step 1, choose exactly ℓ distinct surviving rows. -/
theorem step1_selection (hd : 0 < d) (hD : D.card = 2 * d) (hX : X.card = 2 * ℓ)
    (hN : ∀ x ∈ X, N x ⊆ D) (hdeg : ∀ x ∈ X, d ≤ (N x).card) :
    ∃ y ∈ D, ∃ S ⊆ X, S.card = ℓ ∧ ∀ x ∈ S, d ≤ ((N x).erase y).card := by
  obtain ⟨y, hy, hhalf⟩ := exists_half_eligible hd hD hN hdeg
  exact ⟨y, hy, choose_rows (by omega)⟩

private theorem dense_of_few_eligible {y : C} (hX : X.card = ℓ + 1 + p)
    (hdeg : ∀ x ∈ X, d ≤ (N x).card)
    (hfew : (X.filter fun x => d ≤ ((N x).erase y).card).card < p) :
    ℓ + 2 ≤ (X.filter fun x => y ∈ N x).card := by
  have hsub : X.filter (fun x => y ∉ N x) ⊆
      X.filter (fun x => d ≤ ((N x).erase y).card) := by
    intro x hx
    obtain ⟨hxX, hy⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxX, by rw [Finset.erase_eq_of_notMem hy]; exact hdeg x hxX⟩
  have hsmall := lt_of_le_of_lt (Finset.card_le_card hsub) hfew
  have hsplit := Finset.card_filter_add_card_filter_not (s := X) (fun x => y ∈ N x)
  omega

/-- In the hard case of Step 2, either a common deletion preserves the required
degrees on p distinct rows and the distinguished row with neighbourhood D \ β,
or every column of β has at least ℓ + 2 neighbours among X. -/
theorem step2_selection_or_dense (ht : t < ℓ - 1) (hp : p = ℓ - 1 - t)
    (hd : ℓ ≤ d) (hD : D.card = 2 * d) (hX : X.card = ℓ + 1 + p)
    (hβ : β ⊆ D) (hb : β.card ≤ d - 1)
    (hN : ∀ x ∈ X, N x ⊆ D) (hdeg : ∀ x ∈ X, d ≤ (N x).card) :
    (∃ y ∈ D, d + 1 ≤ ((D \ β).erase y).card ∧
      ∃ S ⊆ X, S.card = p ∧ ∀ x ∈ S, d ≤ ((N x).erase y).card) ∨
    (β.card = d - 1 ∧ ℓ - 1 ≤ β.card ∧
      ∀ y ∈ β, ℓ + 2 ≤ (X.filter fun x => y ∈ N x).card) := by
  have hsize := Finset.card_sdiff_add_card_eq_card hβ
  by_cases h : ∃ y ∈ D, d + 1 ≤ ((D \ β).erase y).card ∧
      p ≤ (X.filter fun x => d ≤ ((N x).erase y).card).card
  · obtain ⟨y, hy, hv, hrows⟩ := h
    exact Or.inl ⟨y, hy, hv, choose_rows hrows⟩
  right
  have heq : β.card = d - 1 := by
    obtain ⟨y, hy, hhalf⟩ := exists_half_eligible (by omega) hD hN hdeg
    have herase := Finset.pred_card_le_card_erase (s := D \ β) (a := y)
    by_contra hne
    exact h ⟨y, hy, by omega, by omega⟩
  refine ⟨heq, by omega, ?_⟩
  intro y hy
  have hv : d + 1 ≤ ((D \ β).erase y).card := by
    have hnot : y ∉ D \ β := fun hmem => (Finset.mem_sdiff.mp hmem).2 hy
    rw [Finset.erase_eq_of_notMem hnot]
    omega
  apply dense_of_few_eligible hX hdeg
  exact lt_of_not_ge fun hrows => h ⟨y, hβ hy, hv, hrows⟩

#print axioms exists_half_eligible
#print axioms step1_selection
#print axioms step2_selection_or_dense

end PendantBlue
