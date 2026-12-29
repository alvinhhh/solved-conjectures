import CayleyPotential

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace CayleyAvoid
open Finset
open scoped Classical

variable {r : ℕ} (a : Fin r → Pair)

private def runColour (i : Fin r) : Bool :=
  decide (∃ j, j < i ∧ Split (a j) ∧ Increasing (a j) (a i))

private theorem runColour_iff (i : Fin r) :
    runColour a i = true ↔ ∃ j, j < i ∧ Split (a j) ∧ Increasing (a j) (a i) := by
  simp [runColour]

private def runTag (i : Fin r) : Tag := (runColour a i, diagonal (a i))

private theorem later_offset_le (h : Good a) {i j : Fin r} (hij : i < j)
    (hi : Split (a i)) (hj : Split (a j)) (he : runTag a j = runTag a i) :
    offset (a j) ≤ offset (a i) := by
  apply le_of_not_gt
  intro hlt
  have hd : diagonal (a i) = diagonal (a j) := congrArg Prod.snd he.symm
  have inc := diagonal_inc hd hlt
  have cj : runColour a j = true := (runColour_iff a j).2 ⟨i, hij, hi, inc⟩
  have ci : runColour a i = runColour a j := congrArg Prod.fst he.symm
  obtain ⟨k, hki, hk, hinc⟩ := (runColour_iff a i).1 (ci.trans cj)
  exact h k i j hki hij hk hi hj hinc inc

private def advance (i : Fin r) (s : Limit) : Limit :=
  if Split (a i) then Function.update s (runTag a i) (offset (a i)) else s

private def runLimits : ℕ → Limit
  | 0 => limit
  | n + 1 => if hi : n < r then advance a ⟨n, hi⟩ (runLimits n) else runLimits n

private theorem runLimits_step (i : Fin r) :
    runLimits a (i.val + 1) = advance a i (runLimits a i.val) := by
  rw [runLimits, dite_eq_left i.isLt]

/-- Every split still to be read fits the current limit for its tag. -/
private theorem runLimits_bound (h : Good a) (n : ℕ) (j : Fin r)
    (hj : Split (a j)) (hn : n ≤ j.val) :
    offset (a j) ≤ runLimits a n (runTag a j) := by
  induction n with
  | zero => exact offset_le (a j) (runColour a j)
  | succ n ih =>
    let i : Fin r := ⟨n, Nat.lt_trans (show n < j.val from hn) j.isLt⟩
    have hij : i < j := hn
    have old := ih (Nat.le_of_succ_le hn)
    change offset (a j) ≤ runLimits a (i.val + 1) (runTag a j)
    rw [runLimits_step, advance]
    by_cases hi : Split (a i)
    · rw [ite_eq_left hi]
      by_cases he : runTag a j = runTag a i
      · rw [he, Function.update_self]
        exact later_offset_le a h hij hi hj he
      · rw [Function.update_of_ne he]
        exact old
    · rw [ite_eq_right hi]
      exact old

private theorem advance_mem (i : Fin r) (s : Limit)
    (bound : Split (a i) → offset (a i) ≤ s (runTag a i)) :
    (a i, advance a i s) ∈ moves s := by
  unfold moves advance
  refine (mem_image (s := choices s) (f := readChoice s)).mpr ?_
  by_cases hi : Split (a i)
  · rw [ite_eq_left hi]
    refine ⟨.inr ⟨((a i).1.1, runTag a i), offset (a i)⟩, ?_, ?_⟩
    · rw [choices, inr_mem_disjSum, mem_sigma]
      exact ⟨mem_univ _, mem_range.mpr (Nat.lt_succ_of_le (bound hi))⟩
    · exact congrArg (fun p => (p, Function.update s (runTag a i) (offset (a i))))
        (split_code (a i) hi (runColour a i))
  · rw [ite_eq_right hi]
    obtain ⟨z, hz⟩ := plain_code (a i) hi
    refine ⟨.inl z, ?_, ?_⟩
    · rw [choices, inl_mem_disjSum]
      exact mem_univ _
    · exact congrArg (fun p => (p, s)) hz

theorem good_accepted (h : Good a) : Accepted moves limit a := by
  refine ⟨fun i => runLimits a i.val, ?_, ?_⟩
  · rfl
  · intro i
    change (a i, runLimits a (i.val + 1)) ∈ moves (runLimits a i.val)
    rw [runLimits_step]
    exact advance_mem a i (runLimits a i.val) (fun hi => runLimits_bound a h i.val i hi le_rfl)

end CayleyAvoid
