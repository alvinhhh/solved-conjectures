import Counts

open Finset
namespace TernaryWitness

def correction (l r : ℕ) : ℕ := max (r - l) (2*r - 3*l)

private theorem sum_three (f : ZMod 3 → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  have hu : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [hu, sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc]

variable {J : Type*} [AddCommGroup J] [Fintype J] [DecidableEq J]

private def layer (X Y Z : Finset J) (i : ZMod 3) :=
  if i = 0 then X else if i = 1 then Y else Z

private theorem layer_counts (X Y Z : Finset J) :
    (slices (layer X Y Z)).card = X.card + Y.card + Z.card ∧
    ∀ (a : ZMod 3) (v : J), a ≠ 0 →
      nB (slices (layer X Y Z)) (a,v) =
        if a = 1 then cross X Y v + cross Y Z v + cross Z X v
        else cross X Z v + cross Y X v + cross Z Y v := by
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  constructor
  · rw [card_slices, sum_three]
    simp [layer, h10, h20, h21]
  intro a v ha
  have cases3 : ∀ i : ZMod 3, i ≠ 0 → i = 1 ∨ i = 2 := by decide
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h12 : (1 : ZMod 3) + 2 = 0 := by decide
  have h21' : (2 : ZMod 3) + 1 = 0 := by decide
  have h22 : (2 : ZMod 3) + 2 = 1 := by decide
  rw [count_slices, sum_three]
  rcases cases3 a ha with rfl | rfl <;>
    simp only [layer, zero_add, h11, h12, h21', h22, h10, h20, h21, ite_false, ite_true]

theorem partial_set (J : Type*) [AddCommGroup J] [Fintype J] [DecidableEq J]
    {l r : ℕ} (hl : Fintype.card J = l) (hr : r ≤ 3*l) :
    ∃ R : Finset (ZMod 3 × J), R.card = r ∧
      ∀ (a : ZMod 3) (v : J), a ≠ 0 → nB R (a,v) = correction l r := by
  have hu : (univ : Finset J).card = l := card_univ.trans hl
  by_cases h : r ≤ l
  · obtain ⟨X, _, hx⟩ := exists_subset_card_eq (s := (univ : Finset J)) (n := r) (by omega)
    obtain ⟨hc, hn⟩ := layer_counts X ∅ ∅
    refine ⟨_, hc.trans (by simp [hx]), fun a v ha => (hn a v ha).trans ?_⟩
    simp [correction]
    omega
  by_cases h' : r ≤ 2*l
  · obtain ⟨X, _, hx⟩ := exists_subset_card_eq (s := (univ : Finset J)) (n := r-l) (by omega)
    obtain ⟨hc, hn⟩ := layer_counts univ X ∅
    refine ⟨_, hc.trans (by rw [hu, hx, card_empty]; omega), fun a v ha => (hn a v ha).trans ?_⟩
    simp [hx, correction]
    omega
  obtain ⟨X, _, hx⟩ := exists_subset_card_eq (s := (univ : Finset J)) (n := r-2*l) (by omega)
  obtain ⟨hc, hn⟩ := layer_counts univ univ X
  refine ⟨_, hc.trans (by rw [hu, hx]; omega), fun a v ha => (hn a v ha).trans ?_⟩
  simp only [univ_cross, cross_univ, hu, hx, correction]
  split <;> omega

theorem inner (J : Type*) [AddCommGroup J] [Fintype J] [DecidableEq J]
    {l s r : ℕ} (hl : Fintype.card J = l) (hs : l ≤ s) (hs' : s ≤ 3*l) (hr : r ≤ 3*l) :
    ∃ A R : Finset (ZMod 3 × J), A.card = s ∧ R.card = r ∧
      triples A R + (3*l-s)*correction l r = r^2 := by
  obtain ⟨R, hR, hn⟩ := partial_set J hl hr
  let L := ({0} : Finset (ZMod 3)) ×ˢ (univ : Finset J)
  have hL : L.card = l := by simp [L, hl]
  have hu : (univ : Finset (ZMod 3 × J)).card = 3*l := by simp [Fintype.card_prod, ZMod.card, hl]
  obtain ⟨A, hLA, hAu, hA⟩ := exists_subsuperset_card_eq (subset_univ L) (n := s)
    (by omega) (by omega)
  refine ⟨A, R, hA, hR, ?_⟩
  have he : (∑ v ∈ univ \ A, nB R v) = (3*l-s)*correction l r := by
    calc
      _ = ∑ _v ∈ univ \ A, correction l r := by
        apply sum_congr rfl
        rintro ⟨a,v⟩ hv
        exact hn a v fun ha => (mem_sdiff.mp hv).2 (hLA (by simp [L, ha]))
      _ = _ := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset hAu, hu, hA]
  rw [triples, ← he, add_comm, sum_sdiff hAu, total, hR]

end TernaryWitness
