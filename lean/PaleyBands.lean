import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Ring

namespace PaleyDice
open Finset

private theorem split_rows (m : ℕ) (f : Fin m → Fin m → Prop)
    [∀ s t, Decidable (f s t)] (hf : ∀ s t, s < t → ¬f s t ∧ f t s) :
    2 * (univ.filter (fun s : Fin m × Fin m => f s.1 s.2)).card > m^2 ↔
      0 < ∑ s : Fin m, if f s s then (1 : ℤ) else -1 := by
  let W (s t : Fin m) : ℤ := if f s t then 1 else 0
  let M (s : Fin m) : ℤ := if f s s then 1 else -1
  have diag : ∀ s t, W s t + W t s = 1 + if t = s then M s else 0 := by
    intro s t
    rcases lt_trichotomy s t with h|rfl|h
    · obtain ⟨ha,hb⟩ := hf s t h
      simp [W, ha, hb, ne_of_gt h]
    · by_cases h : f s s <;> simp [W, M, h]
    · obtain ⟨ha,hb⟩ := hf t s h
      simp [W, ha, hb, ne_of_lt h]
  have hw : ((univ.filter (fun s : Fin m × Fin m => f s.1 s.2)).card : ℤ)
      = ∑ s, ∑ t, W s t := by
    rw [← Fintype.sum_prod_type' W]
    unfold W
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have he : (2 : ℤ) * ((univ.filter (fun s : Fin m × Fin m => f s.1 s.2)).card : ℤ)
      = (m : ℤ)^2 + ∑ s, M s := by
    rw [hw, two_mul]
    calc
      _ = (∑ s, ∑ t, W s t) + ∑ s, ∑ t, W t s := by rw [sum_comm (f := W)]
      _ = ∑ s, ∑ t, (W s t + W t s) := by simp only [sum_add_distrib]
      _ = ∑ s, ((m : ℤ) + M s) := by
        apply sum_congr rfl
        intro s _
        simp [diag, sum_add_distrib]
      _ = _ := by simp [sum_add_distrib, sq]
  change _ ↔ 0 < ∑ s, M s
  rw [show (2 * (univ.filter (fun s : Fin m × Fin m => f s.1 s.2)).card > m^2) ↔
      ((2 : ℤ) * ((univ.filter (fun s : Fin m × Fin m => f s.1 s.2)).card : ℤ) >
        (m : ℤ)^2) from by norm_cast, he]
  omega

/-- Replace each ranking by the corresponding contiguous interval of face values.
When the two row numbers differ their two orders contribute one victory in total. -/
theorem bands {α : Type} [Fintype α] (p m : ℕ) (hcard : Fintype.card α = p)
    (rank : Fin m → α → ℕ) (hb : ∀ s i, 1 ≤ rank s i ∧ rank s i ≤ p)
    (hi : ∀ s, Function.Injective (rank s)) :
    ∃ D : α → Fin m → ℕ,
      Set.BijOn (Function.uncurry D) Set.univ (Set.Icc 1 (p*m)) ∧
      ∀ i j : α, i ≠ j →
        (2 * (univ.filter (fun s : Fin m × Fin m => D j s.2 < D i s.1)).card > m^2 ↔
         0 < ∑ s : Fin m, if rank s j < rank s i then (1 : ℤ) else -1) := by
  let D (i : α) (s : Fin m) := s.val * p + rank s i
  have ltrow : ∀ i j : α, ∀ s t : Fin m, s < t → D i s < D j t := by
    intro i j s t h
    have hw := Nat.mul_le_mul_right p (show s.val+1 ≤ t.val from h)
    rw [Nat.add_mul, Nat.one_mul] at hw
    have hb₁ := hb s i
    have hb₂ := hb t j
    unfold D
    omega
  refine ⟨D, ?_, ?_⟩
  · have hinj : Function.Injective (Function.uncurry D) := by
      rintro ⟨i,s⟩ ⟨j,t⟩ he
      change D i s = D j t at he
      rcases lt_trichotomy s t with h|rfl|h
      · exact False.elim ((ltrow i j s t h).ne he)
      · exact Prod.ext (hi s (Nat.add_left_cancel he)) rfl
      · exact False.elim ((ltrow j i t s h).ne he.symm)
    have hmap : Set.MapsTo (Function.uncurry D)
        (↑(univ : Finset (α × Fin m))) (↑(Icc 1 (p*m) : Finset ℕ)) := by
      rintro ⟨i,s⟩ _
      apply mem_Icc.mpr
      change 1 ≤ s.val * p + rank s i ∧ s.val * p + rank s i ≤ p*m
      have hw := Nat.mul_le_mul_right p (show s.val+1 ≤ m from s.isLt)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m p] at hw
      have := hb s i
      omega
    have hsurj := surjOn_of_injOn_of_card_le _ hmap (hinj.injOn)
      (by simp [Fintype.card_prod, hcard])
    have full : Set.BijOn (Function.uncurry D)
        (↑(univ : Finset (α × Fin m))) (↑(Icc 1 (p*m) : Finset ℕ)) :=
      ⟨hmap, hinj.injOn, hsurj⟩
    simpa using full
  · intro i j _
    have hrow : ∀ s t, s < t → ¬D j t < D i s ∧ D j s < D i t := by
      intro s t h
      exact ⟨not_lt.mpr (ltrow i j s t h).le, ltrow j i s t h⟩
    simpa only [D, Nat.add_lt_add_iff_left] using
      split_rows m (fun s t => D j t < D i s) hrow

end PaleyDice

#print axioms PaleyDice.bands
