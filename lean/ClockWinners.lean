import ClockPeak
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace BernoulliClock
open Finset

/-- One maximizing index, numbered from zero. -/
def topIndex (n : ℕ) : ℕ :=
  if n = 1 then 1 else
  match n % 4 with
  | 0 => n/2
  | 1 => 3*(n/4)
  | 2 => 0
  | _ => n/4 + 1

/-- All the maximizing indices, including both boundary pairs when n = 4t+2 ≥ 6. -/
def PeakAt (n i : ℕ) : Prop :=
  if n = 2 then i = 0 ∨ i = 2
  else if n % 4 = 2 then i = 0 ∨ i = 1 ∨ i = n-1 ∨ i = n
  else i = topIndex n

/-- Trichotomy against the row maximum, with explicit ties. -/
private def RowMax (n : ℕ) : Prop :=
  topIndex n ≤ n ∧ 0 < raw n (topIndex n) ∧
    ∀ i ≤ n, (PeakAt n i ∧ raw n i = raw n (topIndex n)) ∨
      (¬PeakAt n i ∧ raw n i < raw n (topIndex n))

private theorem four {t : ℕ} (ht : 1 ≤ t) : RowMax (2*(2*t)) := by
  let h := 2*t
  have hh : 2 ≤ h := by unfold h; omega
  have htop : topIndex (2*h) = h := by
    have hd : 2*h % 4 = 0 := by unfold h; omega
    simp [topIndex, hd, show 2*h ≠ 1 by omega]
  have eq (i : ℕ) : side h i = -raw (2*h) i := by
    unfold side h
    rw [pow_succ, pow_mul]
    norm_num
  change RowMax (2*h)
  unfold RowMax
  rw [htop]
  have he := (side_shape (show 1 ≤ h by omega)).middle
  rw [eq] at he
  refine ⟨by omega, by linarith, ?_⟩
  intro i hi
  rw [PeakAt, ite_eq_right (show 2*h ≠ 2 by omega),
    ite_eq_right (show 2*h % 4 ≠ 2 by unfold h; omega), htop]
  by_cases hx : i=h
  · exact Or.inl ⟨hx, by rw [hx]⟩
  have hx' := side_floor hh hi hx
  rw [eq, eq] at hx'
  exact Or.inr ⟨hx, by linarith⟩

private theorem four_two {t : ℕ} (ht : 1 ≤ t) : RowMax (2*(2*t+1)) := by
  let h := 2*t+1
  have hh : 3 ≤ h := by unfold h; omega
  have hmod : 2*h % 4 = 2 := by unfold h; omega
  have htop : topIndex (2*h) = 0 := by
    simp [topIndex, hmod, show 2*h ≠ 1 by omega]
  have eq (i : ℕ) : side h i = raw (2*h) i := by
    unfold side h
    rw [pow_succ, pow_succ, pow_mul]
    norm_num
  change RowMax (2*h)
  unfold RowMax
  rw [htop]
  have he := (side_shape (show 1 ≤ h by omega)).positive 1 le_rfl (by omega)
  rw [pref, sum_range_one, eq] at he
  refine ⟨Nat.zero_le _, he, ?_⟩
  intro i hi
  rw [PeakAt, ite_eq_right (show 2*h ≠ 2 by omega), ite_eq_left hmod]
  have heq := side_flat (show 2 ≤ h by omega)
  rw [eq, eq] at heq
  by_cases hx : i=0 ∨ i=1 ∨ i=2*h-1 ∨ i=2*h
  · left
    refine ⟨hx, ?_⟩
    rcases hx with rfl|rfl|rfl|rfl
    · rfl
    · exact heq.symm
    · exact (even_reflection h (by omega : 1 ≤ 2*h)).trans heq.symm
    · simpa using even_reflection h (Nat.zero_le _)
  · right
    refine ⟨hx, ?_⟩
    rw [← eq, ← eq]
    exact side_edge (by omega) (by omega) (by omega)

private theorem four_three (t : ℕ) : RowMax (2*(2*t+1)+1) := by
  let h := 2*t+1
  have hh : 1 ≤ h := by unfold h; omega
  have hd : (2*h+1)%4=3 := by unfold h; omega
  have htop : topIndex (2*h+1) = crest h := by
    simp only [topIndex, ite_eq_right (show 2*h+1 ≠ 1 by omega), hd, crest]
    omega
  have eq (i : ℕ) : raw (2*h+1) i = pref (side h) i := by
    have hq := odd_pref hh i
    rw [show (-1:ℚ)^(h+1)=1 by unfold h; rw [pow_succ, pow_succ, pow_mul]; norm_num,
      one_mul] at hq
    exact hq
  change RowMax (2*h+1)
  unfold RowMax
  rw [htop]
  refine ⟨by unfold crest; omega, by rw [eq]; exact crest_pos hh, ?_⟩
  intro i hi
  rw [PeakAt, ite_eq_right (show 2*h+1 ≠ 2 by omega),
    ite_eq_right (show (2*h+1)%4 ≠ 2 by omega), htop, eq, eq]
  by_cases hx : i=crest h
  · exact Or.inl ⟨hx, by rw [hx]⟩
  · exact Or.inr ⟨hx, crest_unique hh hi hx⟩

private theorem four_one {t : ℕ} (ht : 1 ≤ t) : RowMax (2*(2*t)+1) := by
  let h := 2*t
  have hh : 1 ≤ h := by unfold h; omega
  have hd : (2*h+1)%4=1 := by unfold h; omega
  have htop : topIndex (2*h+1) = 2*h+1-crest h := by
    simp only [topIndex, ite_eq_right (show 2*h+1 ≠ 1 by omega), hd, crest]
    unfold h
    omega
  have eq (i : ℕ) (hi : i ≤ 2*h+1) : raw (2*h+1) i = pref (side h) (2*h+1-i) := by
    rw [← odd_pref hh, odd_reflection h hi]
    unfold h
    rw [pow_succ, pow_mul]
    norm_num
  have he : raw (2*h+1) (2*h+1-crest h) = pref (side h) (crest h) := by
    rw [eq _ (by omega), show 2*h+1-(2*h+1-crest h)=crest h by unfold crest; omega]
  change RowMax (2*h+1)
  unfold RowMax
  rw [htop, he]
  refine ⟨by omega, crest_pos hh, ?_⟩
  intro i hi
  rw [PeakAt, ite_eq_right (show 2*h+1 ≠ 2 by omega),
    ite_eq_right (show (2*h+1)%4 ≠ 2 by omega), htop]
  by_cases hx : i=2*h+1-crest h
  · exact Or.inl ⟨hx, by rw [hx, he]⟩
  · right
    rw [eq _ hi]
    exact ⟨hx, crest_unique hh (by omega) (by omega)⟩

private theorem table {n : ℕ} (hn : 1 ≤ n) : RowMax n := by
  by_cases hs : n ≤ 2
  · interval_cases n <;> refine ⟨by decide, ?_, ?_⟩
    · norm_num [topIndex, raw, sum_range_succ, bernoulli_one]
    · intro i hi
      interval_cases i <;> norm_num [PeakAt, topIndex, raw, sum_range_succ, bernoulli_one]
    · norm_num [topIndex, raw, sum_range_succ, bernoulli_one, bernoulli_two]
    · intro i hi
      interval_cases i <;>
        norm_num [PeakAt, topIndex, raw, sum_range_succ, bernoulli_one, bernoulli_two]
  let t := n/4
  have he : n=2*(2*t) ∨ n=2*(2*t)+1 ∨ n=2*(2*t+1) ∨ n=2*(2*t+1)+1 := by
    unfold t
    omega
  rcases he with he|he|he|he
  · rw [he]; exact four (by omega)
  · rw [he]; exact four_one (by omega)
  · rw [he]; exact four_two (by omega)
  · rw [he]; exact four_three t

theorem raw_table {n : ℕ} (hn : 1 ≤ n) :
    topIndex n ≤ n ∧ 0 < raw n (topIndex n) ∧
      ∀ i ≤ n, raw n i ≤ raw n (topIndex n) ∧
        (raw n i = raw n (topIndex n) ↔ PeakAt n i) := by
  obtain ⟨ht, hp, h⟩ := table hn
  refine ⟨ht, hp, ?_⟩
  intro i hi
  rcases h i hi with ⟨hr,he⟩|⟨hr,he⟩
  · exact ⟨he.le, iff_of_true he hr⟩
  · exact ⟨he.le, iff_of_false he.ne hr⟩

#print axioms topIndex
#print axioms PeakAt
#print axioms raw_table
end BernoulliClock
