import AnimalSign

/-! Each reflected pair with unequal entries has two orientations. Keep just the increasing one. -/

namespace DirectedAnimals.Quota

open Finset
open scoped Classical

variable {P : Pops} {d n k i j r : ℕ}

theorem orient_swap (p : Duo) : orient p.swap = orient p := by
  by_cases e : p.1 = p.2
  · have h : p.swap = p := Prod.ext e.symm e
    rw [h]
  unfold orient
  simp only [Prod.fst_swap,Prod.snd_swap,Prod.swap_swap]
  split_ifs <;> first | rfl | omega

theorem orient_flip (i : ℕ) (P : Pops) (j : ℕ) :
    orient (row (flip i P) j) = orient (row P j) := by
  by_cases h : j = i
  · subst j; rw [flip_same,orient_swap]
  rw [flip_other_row P h]

theorem aligned_flip (d i : ℕ) (P : Pops) (j : ℕ) :
    aligned d (flip i P) j = aligned d P j := by
  induction j with
  | zero => rw [aligned_zero,aligned_zero,orient_flip]
  | succ j ih => rw [aligned_succ,aligned_succ,ih,orient_flip,orient_flip]

theorem gain_flip (d : ℕ) (P : Pops) (h : i ≤ k) (r : ℕ) :
    gain d (flip i P) k r = gain d P k r := by
  rw [aligned_gain,aligned_gain,aligned_flip,orient_flip,flip_after P h,flip_beyond d P h]

def sorted (P : Pops) (i : ℕ) : Prop := ∀ j < i, (row P j).1 < (row P j).2

noncomputable def kept (d k r i : ℕ) (P : Pops) : ℤ :=
  if sorted P i then gain d P k r else 0

theorem sorted_succ (P : Pops) (i : ℕ) :
    sorted P (i+1) ↔ sorted P i ∧ (row P i).1 < (row P i).2 := by
  constructor
  · exact fun h => ⟨fun j hj => h j (by omega),h i (by omega)⟩
  rintro ⟨h,g⟩ j hj
  rcases eq_or_lt_of_le (show j ≤ i by omega) with e|e
  · rw [e]; exact g
  exact h j e

theorem sorted_flip (P : Pops) (i : ℕ) : sorted (flip i P) i ↔ sorted P i := by
  apply forall_congr'
  intro j
  by_cases e : j < i
  · rw [flip_other_row P e.ne]
  simp [e]

theorem unequal (h : succeeds d P k r) (b : i ≤ k) : (row P i).1 ≠ (row P i).2 := by
  have v : (orient (row P i)).1 < (orient (row P i)).2 := by
    rcases eq_or_lt_of_le b with e|e
    · subst i; exact h.2.1.1
    exact (h.1 i e).2
  intro e
  simp [orient,e] at v

theorem kept_step (hd : 0 < d) (h : occupied P (frame k r)) (b : i ≤ k) :
    kept d k r (i+1) P + kept d k r (i+1) (flip i P) = kept d k r i P := by
  simp only [kept,sorted_succ,sorted_flip,flip_same,Prod.fst_swap,Prod.snd_swap,
    gain_flip d P b]
  by_cases s : sorted P i
  · by_cases e : gain d P k r = 0
    · simp [e]
    have u := gain_ok hd h
    have m := unequal (u.2.mp (lt_of_le_of_ne u.1 (Ne.symm e))) b
    rcases lt_or_gt_of_ne m with f|f
    · simp [s,f,not_lt.mpr f.le]
    · simp [s,f,not_lt.mpr f.le]
  simp [s]

theorem kept_sum (hd : 0 < d) (h : i ≤ k+1) (n r : ℕ) :
    (∑ P ∈ profiles (frame k r) n, gain d P k r) =
    2^i * ∑ P ∈ profiles (frame k r) n, kept d k r i P := by
  induction i with
  | zero => simp [kept,sorted]
  | succ i ih =>
    have b : i ≤ k := by omega
    have eq : (∑ P ∈ profiles (frame k r) n, kept d k r i P) =
        2 * ∑ P ∈ profiles (frame k r) n, kept d k r (i+1) P := by
      rw [two_mul]
      have z := sum_flip b (kept d k r (i+1)) n r
      exact calc
        _ = ∑ P ∈ profiles (frame k r) n, (kept d k r (i+1) P +
                kept d k r (i+1) (flip i P)) := sum_congr rfl
              (fun _ hp => (kept_step hd (mem_profiles.mp hp).1 b).symm)
        _ = _ := by rw [sum_add_distrib,z]
    rw [ih (by omega),eq,pow_succ,mul_assoc]

theorem sorted_difference (hd : 0 < d) (n k r : ℕ) :
    (Nat.card (Fixed d n (frame k r) 1) : ℤ)-Nat.card (Fixed d n (frame k r) 0) =
    ∑ P ∈ profiles (frame k r) n, kept d k r (k+1) P := by
  have h := (sum_gain hd k n r).symm.trans (kept_sum hd (le_refl (k+1)) n r)
  exact mul_left_cancel₀ (ne_of_gt (pow_pos (by decide : (0 : ℤ) < 2) (k+1))) h

end DirectedAnimals.Quota
