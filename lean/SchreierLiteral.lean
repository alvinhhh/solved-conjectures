import SchreierBasic

/-! The maximal count cannot agree at all positive indices with a fixed value. -/
namespace SchreierCount
open Finset

private lemma card_at_one (p q : ℕ) : (exactFamily p q 1).card ≤ 1 := by
  have hsub : exactFamily p q 1 ⊆ {{1}} := by
    intro s hs
    obtain ⟨h₁, hall⟩ := mem_family.mp (mem_exact.mp hs).1
    apply mem_singleton.mpr
    ext x
    rw [mem_singleton]
    constructor
    · intro hx
      obtain ⟨hl, hu, _⟩ := hall x hx
      omega
    · rintro rfl
      exact h₁
  simpa using card_le_card hsub

/-- Deleting any interior point preserves both endpoints and leaves exactly 3q terms. -/
private lemma erase_interior {p q a : ℕ} (hp : 0 < p)
    (hl : 3 * p < a) (hu : a < 3 * p + 3 * q) :
    (Icc (3 * p) (3 * p + 3 * q)).erase a ∈ exactFamily p q (3 * p + 3 * q) := by
  have ha : a ∈ Icc (3 * p) (3 * p + 3 * q) := mem_Icc.mpr ⟨hl.le, hu.le⟩
  have he : p * ((Icc (3 * p) (3 * p + 3 * q)).erase a).card = q * (3 * p) := by
    rw [card_erase_of_mem ha, Nat.card_Icc, show 3 * p + 3 * q + 1 - 3 * p - 1 = 3 * q by omega]
    ring
  refine mem_exact.mpr ⟨mem_family.mpr ⟨?_, ?_⟩, 3 * p, ?_, he⟩
  · exact mem_erase.mpr ⟨hu.ne', mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  · intro x hx
    obtain ⟨hmin, hmax⟩ := mem_Icc.mp (mem_erase.mp hx).2
    rw [he, Nat.add_zero]
    exact ⟨by omega, hmax, Nat.mul_le_mul_left q hmin⟩
  · exact mem_erase.mpr ⟨hl.ne, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

private lemma card_at_sum {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    2 ≤ (exactFamily p q (3 * p + 3 * q)).card := by
  let s := Icc (3 * p) (3 * p + 3 * q)
  have hne : s.erase (3 * p + 1) ≠ s.erase (3 * p + 2) := by
    intro h
    have hx : 3 * p + 1 ∈ s.erase (3 * p + 2) :=
      mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [← h] at hx
    exact (mem_erase.mp hx).1 rfl
  have hsub : {s.erase (3 * p + 1), s.erase (3 * p + 2)} ⊆
      exactFamily p q (3 * p + 3 * q) := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact erase_interior hp (by omega) (by omega)
    · rw [mem_singleton] at ht
      subst t
      exact erase_interior hp (by omega) (by omega)
  simpa [hne] using card_le_card hsub

theorem not_constant {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ¬ ∃ z : ℤ, ∀ n : ℕ, 0 < n → maximal p q n = z := by
  rintro ⟨z, hz⟩
  have h := (hz 1 (by decide)).trans (hz (3 * p + 3 * q) (by omega)).symm
  unfold maximal at h
  have := card_at_one p q
  have := card_at_sum hp hq
  omega

theorem not_constant_cast {R : Type*} [Ring R] [CharZero R] {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) :
    ¬ ∃ z : R, ∀ n : ℕ, 0 < n → (maximal p q n : R) = z := by
  rintro ⟨z, hz⟩
  refine not_constant hp hq ⟨maximal p q 1, fun n hn => ?_⟩
  exact Int.cast_injective (α := R) ((hz n hn).trans (hz 1 (by decide)).symm)

end SchreierCount
