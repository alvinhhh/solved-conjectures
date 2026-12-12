import GridSix
import GridSymmetry
namespace Grid
variable {w h n : ℕ}

/-- Half-open intervals overlap in at least three labels. A comparison of
distance two fixes the orientation. A crossing comparison factors at c+1. -/
theorem glue {f : ℕ → ℕ} {a b c d : ℕ}
    (l : Good f a b) (r : Good f c d) (ac : a ≤ c) (ov : c+3 ≤ b) (bd : b ≤ d) :
    Good f a d := by
  rcases l with l|l <;> rcases r with r|r
  · left
    intro i j hi ij hj
    by_cases x : j < b
    · exact l i j hi ij x
    by_cases y : c ≤ i
    · exact r i j y ij hj
    exact lt_trans (l i (c+1) hi (by omega) (by omega))
      (r (c+1) j (by omega) (by omega) hj)
  · exact ((l c (c+2) ac le_rfl (by omega)).not_gt
      (r c (c+2) le_rfl le_rfl (by omega))).elim
  · exact ((l c (c+2) ac le_rfl (by omega)).not_gt
      (r c (c+2) le_rfl le_rfl (by omega))).elim
  · right
    intro i j hi ij hj
    by_cases x : j < b
    · exact l i j hi ij x
    by_cases y : c ≤ i
    · exact r i j y ij hj
    exact lt_trans (r (c+1) j (by omega) (by omega) hj)
      (l i (c+1) hi (by omega) (by omega))

theorem two_columns {p : Points n} (m : Maximal w h p) (size : n = w*h)
    (hh : 3 ≤ h) {c : ℕ} (hc : c+1 < w) :
    Good (rank p) (c*h) ((c+2)*h) := by
  have H (r : ℕ) (hr : r+3 ≤ h) : Good (rank p) (c*h) (c*h+2*r+6) := by
    induction r with
    | zero => simpa using window m size hc hr
    | succ r ih =>
      exact glue (ih (by omega)) (window m size hc hr) (by omega) (by omega) (by omega)
  rw [show (c+2)*h = c*h+2*(h-3)+6 by rw [Nat.add_mul]; omega]
  exact H _ (by omega)

theorem tall {p : Points n} (m : Maximal w h p) (size : n = w*h)
    (hw : 2 ≤ w) (hh : 3 ≤ h) : Oriented p := by
  have H (c : ℕ) (hc : c+1 < w) : Good (rank p) 0 ((c+2)*h) := by
    induction c with
    | zero => simpa using two_columns m size hh hc
    | succ c ih =>
      apply glue (ih (by omega)) (two_columns m size hh hc) (Nat.zero_le _)
      · simp only [Nat.succ_mul]
        omega
      · exact Nat.mul_le_mul_right h (by omega)
  have g := H (w-2) (by omega)
  rw [Nat.sub_add_cancel hw, ← size] at g
  rcases g with g|g
  · left
    intro i j hij
    have e := g i j (Nat.zero_le _) hij j.isLt
    rw [rank_val,rank_val] at e
    exact e
  · right
    intro i j hij
    have e := g i j (Nat.zero_le _) hij j.isLt
    rw [rank_val,rank_val] at e
    exact e

theorem classification (size : n = w*h) (hw : 1 < w) (hh : 1 < h) (hn : 4 < n)
    (p : Points n) : Maximal w h p ↔ Oriented p := by
  refine ⟨fun m => ?_,oriented_max⟩
  by_cases h3 : 3 ≤ h
  · exact tall m size hw h3
  have w3 : 3 ≤ w := by
    rw [show h = 2 by omega,Nat.mul_two] at size
    omega
  exact inverse_oriented (tall (transpose_max m) (size.trans (Nat.mul_comm _ _)) hh w3)

end Grid
