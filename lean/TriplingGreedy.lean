import TriplingOrder
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Existence of a greedy order

`greedy_exists`: every finite nonempty family of reward sequences has a greedy order.
-/

namespace Tripling

open Finset

/-- An injective prefix of length `k` can be chosen so that each pick maximizes the window score
among the elements not picked earlier. -/
private theorem prefix_exists {α : Type*} [Fintype α] [Nonempty α] (s : α → ℕ → ℝ) (k : ℕ)
    (hk : k ≤ Fintype.card α) :
    ∃ f : ℕ → α, Set.InjOn f (Icc 1 k : Finset ℕ) ∧
      ∀ i ∈ Icc 1 k, ∀ x, (∀ j ∈ Icc 1 k, j < i → f j ≠ x) →
        window (s x) i (3 * i) ≤ window (s (f i)) i (3 * i) := by
  classical
  induction k with
  | zero =>
    refine ⟨fun _ => Classical.arbitrary α, fun a ha => ?_, fun i hi => ?_⟩
    · simp at ha
    · simp at hi
  | succ k ih =>
    obtain ⟨f, hinj, hmax⟩ := ih (Nat.le_of_succ_le hk)
    have hcard : ((Icc 1 k).image f).card < Fintype.card α := by
      have h : ((Icc 1 k).image f).card ≤ (Icc 1 k).card := card_image_le
      rw [Nat.card_Icc] at h
      omega
    have hne : (univ \ (Icc 1 k).image f).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ]
      omega
    obtain ⟨y, hy, hbest⟩ :=
      exists_max_image _ (fun x => window (s x) (k + 1) (3 * (k + 1))) hne
    have hnew : ∀ j ∈ Icc 1 k, f j ≠ y := fun j hj h =>
      (mem_sdiff.mp hy).2 (mem_image.mpr ⟨j, hj, h⟩)
    have hold : ∀ j ∈ Icc 1 k, Function.update f (k + 1) y j = f j := fun j hj =>
      Function.update_of_ne (by have := (mem_Icc.mp hj).2; omega) _ _
    have hsplit : ∀ j ∈ Icc 1 (k + 1), j ∈ Icc 1 k ∨ j = k + 1 := fun j hj => by
      rw [mem_Icc] at hj ⊢
      omega
    have hsub : ∀ j ∈ Icc 1 k, j ∈ Icc 1 (k + 1) := fun j hj => by
      rw [mem_Icc] at hj ⊢
      omega
    refine ⟨Function.update f (k + 1) y, fun a ha b hb hab => ?_, fun i hi x hx => ?_⟩
    · rcases hsplit a (mem_coe.mp ha) with ha | rfl <;>
        rcases hsplit b (mem_coe.mp hb) with hb | rfl
      · rw [hold a ha, hold b hb] at hab
        exact hinj (mem_coe.mpr ha) (mem_coe.mpr hb) hab
      · rw [hold a ha, Function.update_self] at hab
        exact absurd hab (hnew a ha)
      · rw [hold b hb, Function.update_self] at hab
        exact absurd hab.symm (hnew b hb)
      · rfl
    · rcases hsplit i hi with hi | rfl
      · rw [hold i hi]
        refine hmax i hi x fun j hj hji => ?_
        rw [← hold j hj]
        exact hx j (hsub j hj) hji
      · rw [Function.update_self]
        refine hbest x (mem_sdiff.mpr ⟨mem_univ x, fun hmem => ?_⟩)
        obtain ⟨j, hj, hjx⟩ := mem_image.mp hmem
        refine hx j (hsub j hj) ?_ ((hold j hj).trans hjx)
        have := (mem_Icc.mp hj).2
        omega

/-- Every finite nonempty family of reward sequences has a greedy order. -/
theorem greedy_exists {α : Type*} [Fintype α] [Nonempty α] (s : α → ℕ → ℝ) :
    ∃ P : Order α, Greedy s P := by
  classical
  obtain ⟨f, hinj, hmax⟩ := prefix_exists s (Fintype.card α) le_rfl
  have himage : (Icc 1 (Fintype.card α)).image f = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel]
  have hsurj : ∀ x, ∃ i, i ∈ Icc 1 (Fintype.card α) ∧ f i = x := fun x => by
    have hx : x ∈ (Icc 1 (Fintype.card α)).image f := himage ▸ mem_univ x
    exact mem_image.mp hx
  choose g hg hfg using hsurj
  have hgf : ∀ i ∈ Icc 1 (Fintype.card α), g (f i) = i := fun i hi =>
    hinj (mem_coe.mpr (hg _)) (mem_coe.mpr hi) (hfg _)
  refine ⟨⟨f, g, hg, hfg, hgf⟩, fun i hi x hix => hmax i hi x fun j hj hji hjx => ?_⟩
  have hgx : g x = j := by rw [← hjx, hgf j hj]
  change i ≤ g x at hix
  omega

end Tripling

#print axioms Tripling.greedy_exists
