import PaleyRows
import PaleyBands
import Mathlib.Data.Fintype.EquivFin

/-! A realization of the Paley tournament on p labels by (p-1)/2 faces per
die, for every prime p greater than 3 congruent to 3 modulo 4. -/

namespace PaleyDice
open Finset
noncomputable section

variable {p : ℕ} [Fact p.Prime]

private theorem margin_factor {t : ℕ} {h : ℤ} (hp : p % 4 = 3) (ht : t ≤ p/2)
    (hb : moment p = -(p : ℤ) * h) (hs : part p t = h)
    (hsg : (0 < h ∧ part p (p/2-t) < h) ∨ (h < 0 ∧ h < part p (p/2-t)))
    {i j : ZMod p} (hne : i ≠ j) :
    ∃ v : ℤ, margin t i j = v * χ (j-i) ∧ ((0 < h ∧ 0 < v) ∨ (h < 0 ∧ v < 0)) := by
  by_cases hi : i = 0
  · subst i
    refine ⟨h - part p (p/2-t), ?_, by omega⟩
    rw [margin_zero hp ht hne.symm, sub_zero, hs, mul_comm]
  by_cases hj : j = 0
  · subst j
    refine ⟨h - part p (p/2-t), ?_, by omega⟩
    rw [margin_swap ht hne, margin_zero hp ht hi, zero_sub, chi_neg hp, hs]
    ring
  exact ⟨h, margin_nonzero hp ht hb hs hi hj hne, by omega⟩

private theorem oriented_rows (hsz : 3 < p) (hp : p % 4 = 3) :
    ∃ t ≤ p/2, ∃ e : Equiv.Perm (ZMod p),
      ∀ i j : ZMod p, i ≠ j → (0 < margin t (e i) (e j) ↔ IsSquare (j-i)) := by
  obtain ⟨h, t, ht, hb, hs, hsg⟩ := translation hsz hp
  by_cases hh : 0 < h
  · refine ⟨t, ht, Equiv.refl _, ?_⟩
    intro i j hne
    have hd := sub_ne_zero.mpr hne.symm
    obtain ⟨v, hv, hv'⟩ := margin_factor hp ht hb hs hsg hne
    change 0 < margin t i j ↔ IsSquare (j-i)
    rw [hv, ← quadraticChar_one_iff_isSquare hd]
    change 0 < v * χ (j-i) ↔ χ (j-i) = 1
    have hχ : χ (j-i) = 1 ∨ χ (j-i) = -1 := quadraticChar_dichotomy hd
    rcases hχ with hu | hu
    · rw [hu, mul_one]
      omega
    · rw [hu, mul_neg_one]
      omega
  · refine ⟨t, ht, Equiv.neg _, ?_⟩
    intro i j hne
    have hd := sub_ne_zero.mpr hne.symm
    have hn : -i ≠ -j := by
      intro he
      apply hne
      simpa only [neg_neg] using congrArg (fun x : ZMod p => -x) he
    obtain ⟨v, hv, hv'⟩ := margin_factor hp ht hb hs hsg hn
    change 0 < margin t (-i) (-j) ↔ IsSquare (j-i)
    rw [hv, show -j - -i = -(j-i) by ring, chi_neg hp, ← quadraticChar_one_iff_isSquare hd]
    change 0 < v * -χ (j-i) ↔ χ (j-i) = 1
    have hχ : χ (j-i) = 1 ∨ χ (j-i) = -1 := quadraticChar_dichotomy hd
    rcases hχ with hu | hu
    · rw [hu, mul_neg_one]
      omega
    · rw [hu, neg_neg, mul_one]
      omega

/-- All face values from 1 through p times the number of faces are used
exactly once. The probability test counts all ordered pairs of fair rolls. -/
theorem paley_dice (p : ℕ) (hp : p.Prime) (hsize : 3 < p) (hmod : p % 4 = 3) :
    ∃ D : ZMod p → Fin (p / 2) → ℕ,
      Set.BijOn (Function.uncurry D) Set.univ (Set.Icc 1 (p * (p / 2))) ∧
      ∀ i j : ZMod p, i ≠ j →
        (2 * (univ.filter (fun s : Fin (p / 2) × Fin (p / 2) =>
          D j s.2 < D i s.1)).card > (p / 2) ^ 2 ↔ IsSquare (j - i)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t, ht, e, he⟩ := oriented_rows hsize hmod
  let rows : Fin (p/2) ≃ ↥(squares p) := (Finset.equivFinOfCardEq (squares_card hmod)).symm
  let f : Fin (p/2) → ZMod p → ℕ := fun s i => rank t ((rows s).val * e i)
  have hbs (s : Fin (p/2)) (i : ZMod p) : 1 ≤ f s i ∧ f s i ≤ p :=
    rank_bounds ht _
  have hin (s : Fin (p/2)) : Function.Injective (f s) := by
    intro i j hij
    exact e.injective (mul_left_cancel₀ (square_ne (rows s).property) (rank_injective ht hij))
  obtain ⟨D, hD, hwin⟩ := bands p (p/2) (ZMod.card p) f hbs hin
  refine ⟨D, hD, ?_⟩
  intro i j hne
  rw [hwin i j hne, ← he i j hne]
  let g : ZMod p → ℤ := fun r => if rank t (r*e j) < rank t (r*e i) then 1 else -1
  have hsum : (∑ s, g (rows s).val) = ∑ r ∈ squares p, g r :=
    (Equiv.sum_comp rows (fun r => g r.val)).trans (sum_coe_sort (squares p) g)
  exact iff_of_eq (congrArg (fun a : ℤ => 0 < a) hsum)

/-- The residue class asked for in the 2013 construction problem. -/
theorem paley_three_mod_eight (p : ℕ) (hp : p.Prime) (hsize : 3 < p) (hmod : p % 8 = 3) :
    ∃ D : ZMod p → Fin ((p - 1) / 2) → ℕ,
      Set.BijOn (Function.uncurry D) Set.univ (Set.Icc 1 (p * ((p - 1) / 2))) ∧
      ∀ i j : ZMod p, i ≠ j →
        (2 * (univ.filter (fun s : Fin ((p - 1) / 2) × Fin ((p - 1) / 2) =>
          D j s.2 < D i s.1)).card > ((p - 1) / 2) ^ 2 ↔ IsSquare (j - i)) := by
  rw [show (p - 1) / 2 = p / 2 by omega]
  exact paley_dice p hp hsize (by omega)


end
end PaleyDice

#print axioms PaleyDice.paley_dice
#print axioms PaleyDice.paley_three_mod_eight
