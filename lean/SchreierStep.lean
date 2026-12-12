import SchreierBasic
import Mathlib.Data.Finset.Basic

namespace SchreierCount
open Finset

variable {p q r n : ℕ}

private lemma succ_not_mem {s : Finset ℕ} (hs : s ∈ family p q r n) : n + 1 ∉ s := by
  intro hn
  exact Nat.not_succ_le_self n ((mem_family.mp hs).2 _ hn).2.1

/-- When both largest elements occur, dropping the maximum increases the slack by p. -/
private lemma card_with_prev :
    ((family p q r (n + 1)).filter fun s => n ∈ s).card = (family p q (r + p) n).card := by
  refine card_bij' (fun s _ => s.erase (n + 1)) (fun s _ => insert (n + 1) s) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hf, hn⟩ := mem_filter.mp hs
    obtain ⟨hm, ha⟩ := mem_family.mp hf
    refine mem_family.mpr ⟨mem_erase.mpr ⟨Nat.ne_of_lt (Nat.lt_succ_self n), hn⟩, fun x hx => ?_⟩
    obtain ⟨hne, hx'⟩ := mem_erase.mp hx
    obtain ⟨hx₁, hx₂, hx₃⟩ := ha x hx'
    rw [← card_erase_add_one hm, Nat.mul_add, Nat.mul_one] at hx₃
    exact ⟨hx₁, by omega, by omega⟩
  · intro s hs
    obtain ⟨hn, ha⟩ := mem_family.mp hs
    refine mem_filter.mpr ⟨mem_family.mpr ⟨mem_insert_self _ _, fun x hx => ?_⟩,
      mem_insert_of_mem hn⟩
    rw [card_insert_of_notMem (succ_not_mem hs), Nat.mul_add, Nat.mul_one]
    rcases mem_insert.mp hx with rfl | hx'
    · have hb := (ha n hn).2.2
      refine ⟨Nat.succ_pos _, le_rfl, le_trans ?_ (Nat.mul_le_mul_left q (Nat.le_succ n))⟩
      omega
    · obtain ⟨hx₁, hx₂, hx₃⟩ := ha x hx'
      exact ⟨hx₁, by omega, by omega⟩
  · intro s hs
    exact insert_erase (mem_family.mp (mem_filter.mp hs).1).1
  · intro s hs
    exact erase_insert (succ_not_mem hs)

/-- If n is absent, lower the maximum to n. Only a singleton can change its minimum. -/
private lemma card_without_prev (hp : 0 < p) (h : r + p ≤ q * n) :
    ((family p q r (n + 1)).filter fun s => n ∉ s).card = (family p q r n).card := by
  refine card_bij' (fun s _ => insert n (s.erase (n + 1)))
    (fun s _ => insert (n + 1) (s.erase n)) ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hf, hn⟩ := mem_filter.mp hs
    obtain ⟨hm, ha⟩ := mem_family.mp hf
    have hn' : n ∉ s.erase (n + 1) := fun hx => hn (mem_of_mem_erase hx)
    refine mem_family.mpr ⟨mem_insert_self _ _, fun x hx => ?_⟩
    rw [card_insert_of_notMem hn', card_erase_add_one hm]
    rcases mem_insert.mp hx with hxn | hx'
    · subst x
      have hpos : 0 < n := by
        by_contra! hz
        rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at h
        omega
      refine ⟨hpos, le_rfl, ?_⟩
      rcases (s.erase (n + 1)).eq_empty_or_nonempty with he | ⟨y, hy⟩
      · rw [← card_erase_add_one hm, he, card_empty, Nat.zero_add, Nat.mul_one, Nat.add_comm]
        exact h
      · obtain ⟨hne, hy'⟩ := mem_erase.mp hy
        obtain ⟨_, hy₂, hy₃⟩ := ha y hy'
        exact hy₃.trans (Nat.mul_le_mul_left q (by omega))
    · obtain ⟨hne, hx''⟩ := mem_erase.mp hx'
      obtain ⟨hx₁, hx₂, hx₃⟩ := ha x hx''
      exact ⟨hx₁, by omega, hx₃⟩
  · intro s hs
    obtain ⟨hn, ha⟩ := mem_family.mp hs
    have hm : n + 1 ∉ s.erase n := fun hx => succ_not_mem hs (mem_of_mem_erase hx)
    refine mem_filter.mpr ⟨mem_family.mpr ⟨mem_insert_self _ _, fun x hx => ?_⟩, ?_⟩
    · rw [card_insert_of_notMem hm, card_erase_add_one hn]
      rcases mem_insert.mp hx with rfl | hx'
      · exact ⟨Nat.succ_pos _, le_rfl, (ha n hn).2.2.trans (Nat.mul_le_mul_left q (Nat.le_succ n))⟩
      · obtain ⟨hx₁, hx₂, hx₃⟩ := ha x (mem_of_mem_erase hx')
        exact ⟨hx₁, by omega, hx₃⟩
    · simp
  · intro s hs
    obtain ⟨hf, hn⟩ := mem_filter.mp hs
    have hn' : n ∉ s.erase (n + 1) := fun hx => hn (mem_of_mem_erase hx)
    rw [erase_insert hn', insert_erase (mem_family.mp hf).1]
  · intro s hs
    have hm : n + 1 ∉ s.erase n := fun hx => succ_not_mem hs (mem_of_mem_erase hx)
    rw [erase_insert hm, insert_erase (mem_family.mp hs).1]

theorem step (hp : 0 < p) (h : r + p ≤ q * n) :
    count p q r (n + 1) = count p q r n + count p q (r + p) n := by
  unfold count
  rw [← card_filter_add_card_filter_not (s := family p q r (n + 1)) (fun s => n ∈ s),
    card_with_prev, card_without_prev hp h, Nat.cast_add, add_comm]

end SchreierCount
