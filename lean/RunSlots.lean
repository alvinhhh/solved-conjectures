import RunCosts
import RunMarks
import RunSquares

namespace RunLength
open Finset

variable {α : Type*} {w : ℕ → α} {n d : ℕ} {r : Segment}

/-- A constant run uses every internal boundary. Other runs use just their mark.
The distance of a boundary at i is n - i. -/
private def slots (n : ℕ) (m : Segment → ℕ) (r : Segment) : Finset ℕ :=
  if r.p = 1 then Ico (n - r.b + 1) (n - r.a) else {n - m r}

private theorem slot_spec (m : Segment → ℕ) (hr : IsRun w n r)
    (hm : 2 ≤ r.p → r.a < m r ∧ m r + r.p ≤ r.b ∧ w (m r - 1) ≠ w (m r))
    (hd : d ∈ slots n m r) :
    d ∈ Ico 1 n ∧
      ((r.p = 1 ∧ r.a < n - d ∧ n - d < r.b ∧ w (n - d - 1) = w (n - d)) ∨
       (2 ≤ r.p ∧ n - d = m r ∧ w (n - d - 1) ≠ w (n - d))) := by
  have hn := hr.bound
  by_cases hp : r.p = 1
  · rw [slots, ite_eq_left hp, mem_Ico] at hd
    have h := hr.per (n - d - 1) (by omega) (by omega)
    rw [show n - d - 1 + r.p = n - d by omega] at h
    exact ⟨mem_Ico.mpr (by omega), Or.inl ⟨hp, by omega, by omega, h⟩⟩
  · rw [slots, ite_eq_right hp, mem_singleton] at hd
    have htwo : 2 ≤ r.p := by have := hr.pos; omega
    obtain ⟨ha, hb, hne⟩ := hm htwo
    have he : n - d = m r := by omega
    exact ⟨mem_Ico.mpr (by omega), Or.inr ⟨htwo, he, by rw [he]; exact hne⟩⟩

private theorem length_le_slots (m : Segment → ℕ) (hr : IsRun w n r)
    (hm : 2 ≤ r.p → r.a < m r ∧ m r + r.p ≤ r.b ∧ w (m r - 1) ≠ w (m r)) :
    r.b - r.a ≤ (∑ d ∈ slots n m r, charge n d) + excess n r.p + windows r := by
  have hn := hr.bound
  have hroom := hr.room
  by_cases hp : r.p = 1
  · have h : r.b - r.a ≤ ∑ d ∈ slots n m r, charge n d := by
      calc
        _ ≤ ∑ _d ∈ slots n m r, (2 : ℕ) := by
          rw [slots, ite_eq_left hp, sum_const_nat (m := 2) (fun _ _ => rfl),
            Nat.card_Ico]
          omega
        _ ≤ _ := sum_le_sum fun _ _ => le_min (le_max_left _ _) (le_max_left _ _)
    omega
  · have htwo : 2 ≤ r.p := by have := hr.pos; omega
    have hb := (hm htwo).2.1
    rw [slots, ite_eq_right hp, sum_singleton, windows, ite_eq_left htwo]
    unfold charge excess
    omega

theorem marked_total {α : Type*} (w : ℕ → α) (n : ℕ) :
    total w n ≤ markCost n + (∑ r ∈ runs w n, excess n r.p) +
      (∑ r ∈ runs w n, windows r) := by
  obtain ⟨m, hm, hinj⟩ := marks w n
  have hd : (runs w n : Set Segment).PairwiseDisjoint (slots n m) := by
    intro r hr s hs hne
    have h₁ := mem_runs.mp hr
    have h₂ := mem_runs.mp hs
    apply disjoint_left.mpr
    intro d hx hy
    rcases (slot_spec m h₁ (hm r h₁) hx).2 with ⟨hp, ha, hb, he⟩ | ⟨hp, hi, he⟩ <;>
      rcases (slot_spec m h₂ (hm s h₂) hy).2 with ⟨hq, hc, hf, hg⟩ | ⟨hq, hj, hg⟩
    · exact hne (overlap (i := n - d - 1) h₁ h₂ (hp.trans hq.symm)
        (by omega) (by omega) (by omega) (by omega))
    · exact hg he
    · exact he hg
    · exact hne (hinj r s h₁ h₂ hp hq (hi.symm.trans hj))
  have cost : (∑ r ∈ runs w n, ∑ d ∈ slots n m r, charge n d) ≤ markCost n := by
    rw [← sum_biUnion hd]
    apply sum_le_sum_of_subset
    intro d hd'
    obtain ⟨r, hr, hx⟩ := mem_biUnion.mp hd'
    have h := mem_runs.mp hr
    exact (slot_spec m h (hm r h) hx).1
  calc
    _ ≤ ∑ r ∈ runs w n, ((∑ d ∈ slots n m r, charge n d) + excess n r.p + windows r) := by
      apply sum_le_sum
      intro r hr
      have h := mem_runs.mp hr
      exact length_le_slots m h (hm r h)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib]
      exact Nat.add_le_add_right (Nat.add_le_add_right cost _) _

end RunLength
