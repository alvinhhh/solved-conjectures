import RowsBasic

/-! A smaller representative at the first rejection threshold. -/
namespace TernaryRows

private theorem prepend_reject (p : Word) {w : Word} (hw : Reject w) : Reject (p ++ w) := by
  obtain ⟨v, ⟨ha, hb, hc, hca, hcb, hba⟩, hl⟩ := hw
  refine ⟨p ++ v, ?_, List.Lex.append_left _ hl p⟩
  simp only [Same, List.count_append, pairs_append, ha, hb, hc, hca, hcb, hba,
    and_self]

/-- Move the two equal A blocks between the markers and begin with B. -/
private theorem suffix_reject {D e : ℕ} (hd : 0 < D) (he : 0 < e) :
    Reject (run A D ++ run B (2*e) ++ [C,C] ++ test D e) := by
  refine ⟨run B e ++ [C] ++ run A (2*D) ++ run B (2*e) ++ [C], ?_, ?_⟩
  · have ca : C ≠ A := by decide
    have cb : C ≠ B := by decide
    have ba : B ≠ A := by decide
    simp +decide [Same, test, pairs_append, pairs_run ca, pairs_run cb, pairs_run ba,
      pairs, List.count_replicate, Nat.mul_left_comm, Nat.mul_comm]
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    simp only [run, List.replicate_succ, List.cons_append]
    exact List.Lex.rel (show B < A by decide)

theorem small_reject {a b q h D e : ℕ} (hh : h < a) (hD : D ≤ h)
    (hd : 0 < D) (he : 0 < e) (hb : b = 2*e+1) : Reject (sample a b q h D e) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh.le
  have hrun : run A h = run A (h-D) ++ run A D := by
    rw [← List.replicate_add, Nat.sub_add_cancel hD]
  unfold sample front
  rw [hb, Nat.add_sub_cancel, Nat.add_sub_cancel_left, hrun]
  simpa only [List.append_assoc] using
    prepend_reject (run B q ++ run A k ++ [B] ++ run A (h-D)) (suffix_reject hd he)

end TernaryRows
