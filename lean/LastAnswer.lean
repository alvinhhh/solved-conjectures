import LastExample
import LastRange
import LastTail

/-! The last occurrence of a gap need not be the largest gap in that fiber. -/
namespace LastGap

private def others : List Nat := [192, 224, 264, 272, 290, 324, 847]

private theorem forever (x : Nat) (hx : 8196 ≤ x) :
    Has gens x 3 ∧ Has gens x 5 ∧ Has gens x 7 := by
  have hf : Fits 8324 7 others := by unfold Fits; decide
  have cover : ∀ j ∈ [2, 4, 6],
      (takePos 8324 7 128 (row (rows 8324 7 others) j) >>> 8196) = mask 128 := by
    decide +kernel
  have hg (j : Nat) (hj : j ∈ [2,4,6]) : Has gens x (j+1) :=
    tail (by decide : 8324 = 8196+128) (by decide) (by decide : 8324 ≤ 128 * 2^7)
      (fun _ hy => rows_bit hf hy j) (cover j hj) x hx
  exact ⟨hg 2 (by decide), hg 4 (by decide), hg 6 (by decide)⟩

theorem last (x : Nat) (hx : 2541 < x) : ¬ Gap gens x 3 := by
  by_cases h : x < 8196
  · have hf : Fits 8196 7 gens := by unfold Fits; decide
    have hc : ∀ j ∈ [1, 2, 3, 4, 5], blocks (rows 8196 7 gens) j 2542 := by
      decide +kernel
    apply exclude_three hf (by decide : 0 < 2542) _ x hx h
    intro j hj hk
    change j+3 ≤ 8 at hk
    apply hc
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · obtain ⟨h₃, h₅, h₇⟩ := forever x (by omega)
    rintro ⟨_, j, hj, hk, hn⟩
    have hj' := (has_bound hj).2
    have hk' : j+3 ≤ 8 := (has_bound hk).1
    by_cases h₂ : j ≤ 2
    · exact hn 3 (by omega) (by omega) h₃
    by_cases h₄ : j ≤ 4
    · exact hn 5 (by omega) (by omega) h₅
    exact hn 7 (by omega) (by omega) h₇

/-- Gap 3 occurs for the last time at 2541, together with the strictly larger gap 4. -/
theorem counterexample :
    Numerical gens ∧ Minimal gens ∧
    (∀ k, Has gens 2541 k ↔ k = 1 ∨ k = 5 ∨ k = 8) ∧
    Gap gens 2541 3 ∧ (∀ x, 2541 < x → ¬ Gap gens x 3) ∧ Gap gens 2541 4 := by
  refine ⟨numerical (fun x hx => ⟨3, (forever x hx).1⟩), minimal, at_last, ?_, last, ?_⟩
  · refine ⟨by decide, 5, (at_last _).mpr (by decide), (at_last _).mpr (by decide), ?_⟩
    intro k h₁ h₂ hk
    have := (at_last _).mp hk
    omega
  · refine ⟨by decide, 1, (at_last _).mpr (by decide), (at_last _).mpr (by decide), ?_⟩
    intro k h₁ h₂ hk
    have := (at_last _).mp hk
    omega

end LastGap
