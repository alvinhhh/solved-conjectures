import LastRows

/-! A bitwise test excluding support gaps of three above a lower cutoff. -/
namespace LastGap

/-- Above the cutoff, every value present in both endpoint rows also occurs
in at least one of the two intermediate rows. -/
abbrev blocks (l : List Nat) (j N : Nat) : Prop :=
  (((row l j &&& row l (j+3)) ||| (row l (j+1) ||| row l (j+2))) >>> N) =
    ((row l (j+1) ||| row l (j+2)) >>> N)

theorem exclude_three {W s N : Nat} {w : List Nat} (hf : Fits W s w) (hN : 0 < N)
    (hc : ∀ j, 0 < j → j+3 ≤ w.length → blocks (rows W s w) j N) :
    ∀ x, N ≤ x → x < W → ¬ Gap w x 3 := by
  rintro x hNx hx ⟨_, j, hj, hk, hgap⟩
  have hzero := (has_bound hj).2
  have hpos : 0 < j := by omega
  have he := congrArg (fun z : Nat => z.testBit (x-N)) (hc j hpos (has_bound hk).1)
  have hlo := (rows_bit hf hx j).mpr hj
  have hhi := (rows_bit hf hx (j+3)).mpr hk
  simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le hNx, Nat.testBit_or,
    Nat.testBit_and, hlo, hhi, Bool.true_and, Bool.true_or] at he
  have hm := he.symm
  rw [Bool.or_eq_true] at hm
  rcases hm with h | h
  · exact hgap (j+1) (by omega) (by omega) ((rows_bit hf hx (j+1)).mp h)
  · exact hgap (j+2) (by omega) (by omega) ((rows_bit hf hx (j+2)).mp h)

end LastGap
