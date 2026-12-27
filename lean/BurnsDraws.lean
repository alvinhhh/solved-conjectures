import BurnsLoad
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
namespace CommitteePeak
open Finset

/-- Ordered sequences of n uniform k-subsets allowed to use points in V. -/
def draws (k n : ℕ) (V : Finset (Fin 12)) : Finset (Fin n → Finset (Fin 12)) :=
  Fintype.piFinset (fun _ : Fin n => powersetCard k V)

/-- Draws whose union contains every point in the specified query. -/
def good (k n : ℕ) (Q : Finset (Fin 12)) : Finset (Fin n → Finset (Fin 12)) :=
  (draws k n univ).filter fun f => ∀ x ∈ Q, ∃ i, x ∈ f i

/-- Probability of covering a fixed query. -/
def hit (k n : ℕ) (Q : Finset (Fin 12)) : ℝ :=
  ((good k n Q).card : ℝ) / ((draws k n univ).card : ℝ)

theorem count_draws (k n : ℕ) (V : Finset (Fin 12)) :
    (draws k n V).card = (V.card.choose k)^n := by
  rw [draws, Fintype.card_piFinset_const, card_powersetCard]

private def avoid (k n : ℕ) (B : Finset (Fin 12)) := draws k n (univ \ B)

private theorem count_avoid (k n : ℕ) (B : Finset (Fin 12)) :
    (avoid k n B).card = ((12 - B.card).choose k)^n := by
  rw [avoid, count_draws, card_sdiff_of_subset (subset_univ _)]
  simp

private theorem mem_avoid {k n : ℕ} {B : Finset (Fin 12)}
    {f : Fin n → Finset (Fin 12)} :
    f ∈ avoid k n B ↔ f ∈ draws k n univ ∧ ∀ x ∈ B, ∀ i, x ∉ f i := by
  simp only [avoid, draws, Fintype.mem_piFinset, mem_powersetCard]
  constructor
  · intro h
    exact ⟨fun i => ⟨subset_univ _, (h i).2⟩, fun _ hx i hi =>
      (mem_sdiff.mp ((h i).1 hi)).2 hx⟩
  · rintro ⟨h, he⟩ i
    exact ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hb => he x hb i hx⟩, (h i).2⟩

private theorem avoid_sub (k n : ℕ) (B : Finset (Fin 12)) :
    avoid k n B ⊆ draws k n univ := fun _ h => (mem_avoid.mp h).1

private theorem good_one (k n : ℕ) (x : Fin 12) :
    good k n {x} = draws k n univ \ avoid k n {x} := by
  ext f
  simp only [good, mem_filter, mem_sdiff, mem_avoid, mem_singleton, forall_eq]
  by_cases h : f ∈ draws k n univ <;> simp [h]

private theorem good_two (k n : ℕ) (x y : Fin 12) :
    good k n {x, y} = draws k n univ \ (avoid k n {x} ∪ avoid k n {y}) := by
  ext f
  simp only [good, mem_filter, mem_sdiff, mem_union, mem_avoid, forall_mem_insert,
    mem_singleton, forall_eq]
  by_cases h : f ∈ draws k n univ <;> simp [h, not_or]

private theorem avoid_pair (k n : ℕ) (x y : Fin 12) :
    avoid k n {x} ∩ avoid k n {y} = avoid k n {x, y} := by
  ext f
  simp only [mem_inter, mem_avoid, forall_mem_insert, mem_singleton, forall_eq]
  exact ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

theorem count_one (n : ℕ) (x : Fin 12) :
    (good 1 n {x}).card + 11^n = 12^n := by
  rw [good_one]
  have h := card_sdiff_add_card_eq_card (avoid_sub 1 n {x})
  rw [count_avoid, count_draws, card_singleton, card_univ, Fintype.card_fin] at h
  exact h

theorem count_two (n : ℕ) (x y : Fin 12) (hxy : x ≠ y) :
    (good 2 n {x,y}).card + 2 * 55^n = 66^n + 45^n := by
  have h := card_sdiff_add_card_eq_card
    (union_subset (avoid_sub 2 n {x}) (avoid_sub 2 n {y}))
  have he := card_union_add_card_inter (avoid 2 n {x}) (avoid 2 n {y})
  rw [avoid_pair, count_avoid, count_avoid, count_avoid, card_singleton, card_singleton,
    card_pair hxy] at he
  rw [count_draws, card_univ, Fintype.card_fin] at h
  rw [good_two]
  rw [show Nat.choose 12 2 = 66 by decide] at h
  rw [show Nat.choose (12-1) 2 = 55 by decide, show Nat.choose (12-2) 2 = 45 by decide] at he
  omega

theorem hit_one (n : ℕ) {Q : Finset (Fin 12)} (hQ : Q.card = 1) :
    hit 1 n Q = one n := by
  obtain ⟨x, rfl⟩ := card_eq_one.mp hQ
  have hh : ((good 1 n {x}).card : ℝ) + 11^n = 12^n := by exact_mod_cast count_one n x
  rw [hit, one, count_draws, card_univ, Fintype.card_fin, Nat.choose_one_right,
    Nat.cast_pow, div_pow]
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [hh]

theorem hit_two (n : ℕ) {Q : Finset (Fin 12)} (hQ : Q.card = 2) :
    hit 2 n Q = two n := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hQ
  have hh : ((good 2 n {x,y}).card : ℝ) + 2 * 55^n = 66^n + 45^n := by
    exact_mod_cast count_two n x y hxy
  rw [hit, two, count_draws, card_univ, Fintype.card_fin, show Nat.choose 12 2 = 66 by decide,
    Nat.cast_pow, show (5/6 : ℝ) = 55/66 by norm_num, show (15/22 : ℝ) = 45/66 by norm_num,
    div_pow, div_pow]
  norm_num only [Nat.cast_ofNat]
  field_simp
  linarith only [hh]

#print axioms draws
#print axioms good
#print axioms hit
#print axioms count_draws
#print axioms count_one
#print axioms count_two
#print axioms hit_one
#print axioms hit_two

end CommitteePeak
