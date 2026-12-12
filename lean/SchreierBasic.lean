import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Families with a prescribed maximum and a lower bound on the Schreier slack. -/
namespace SchreierCount
open Finset

/-- All members are positive, the maximum is n, and q min(s) ≥ p |s| + r. -/
def family (p q r n : ℕ) : Finset (Finset ℕ) :=
  (Icc 1 n).powerset.filter fun s => n ∈ s ∧ ∀ x ∈ s, p * s.card + r ≤ q * x

/-- The family in which equality holds at the minimum. -/
def exactFamily (p q n : ℕ) : Finset (Finset ℕ) :=
  (family p q 0 n).filter fun s => ∃ x ∈ s, p * s.card = q * x

def count (p q r n : ℕ) : ℤ := (family p q r n).card
def ordinary (p q : ℕ) := count p q 0
def maximal (p q n : ℕ) : ℤ := (exactFamily p q n).card

variable {s : Finset ℕ} {p q r n : ℕ}

lemma mem_family : s ∈ family p q r n ↔
    n ∈ s ∧ ∀ x ∈ s, 0 < x ∧ x ≤ n ∧ p * s.card + r ≤ q * x := by
  simp only [family, mem_filter, mem_powerset, subset_iff, mem_Icc]
  exact ⟨fun h => ⟨h.2.1, fun x hx => ⟨(h.1 hx).1, (h.1 hx).2, h.2.2 x hx⟩⟩,
    fun h => ⟨fun x hx => ⟨(h.2 x hx).1, (h.2 x hx).2.1⟩, h.1, fun x hx => (h.2 x hx).2.2⟩⟩

lemma mem_exact : s ∈ exactFamily p q n ↔
    s ∈ family p q 0 n ∧ ∃ x ∈ s, p * s.card = q * x := mem_filter

theorem maximal_eq (p q n : ℕ) : maximal p q n = ordinary p q n - count p q 1 n := by
  have hs : family p q 1 n ⊆ family p q 0 n := by
    intro s h
    obtain ⟨hn, ha⟩ := mem_family.mp h
    refine mem_family.mpr ⟨hn, fun x hx => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := ha x hx
    exact ⟨h₁, h₂, by omega⟩
  have he : exactFamily p q n = family p q 0 n \ family p q 1 n := by
    ext s
    rw [mem_exact, mem_sdiff]
    refine and_congr_right fun h => ?_
    obtain ⟨hn, ha⟩ := mem_family.mp h
    constructor
    · rintro ⟨x, hx, he⟩ h'
      have := (mem_family.mp h').2 x hx
      omega
    · intro h'
      by_contra hnone
      apply h'
      refine mem_family.mpr ⟨hn, fun x hx => ?_⟩
      have hne : p * s.card ≠ q * x := fun he => hnone ⟨x, hx, he⟩
      obtain ⟨h₁, h₂, h₃⟩ := ha x hx
      exact ⟨h₁, h₂, by omega⟩
  unfold maximal ordinary count
  rw [he, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]

end SchreierCount
