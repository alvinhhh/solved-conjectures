import LastRows

namespace LastGap

def gens : List Nat := [128, 192, 224, 264, 272, 290, 324, 847]

theorem minimal : Minimal gens := by
  have bits : ∀ a ∈ gens, ∀ k ∈ List.range 8,
      (row (rows 848 3 (gens.erase a)) k).testBit a ≠ true := by decide +kernel
  have fit : Fits 848 3 gens := by unfold Fits; decide
  have bound : ∀ a ∈ gens, a < 848 := by decide
  refine ⟨by decide, ?_, ?_⟩
  · decide
  intro a ha k hk
  have hf : Fits 848 3 (gens.erase a) := fun b hb => fit b (List.mem_of_mem_erase hb)
  have hlen := (has_bound hk).1
  rw [List.length_erase_of_mem ha] at hlen
  change k ≤ 7 at hlen
  exact bits a ha k (List.mem_range.mpr (by omega)) ((rows_bit hf (bound a ha) k).mpr hk)

theorem at_last (k : Nat) : Has gens 2541 k ↔ k = 1 ∨ k = 5 ∨ k = 8 := by
  have bits : ∀ j ∈ List.range 9,
      (row (rows 2542 5 gens) j).testBit 2541 = true ↔ j = 1 ∨ j = 5 ∨ j = 8 := by
    decide +kernel
  by_cases hk : k < 9
  · have hf : Fits 2542 5 gens := by unfold Fits; decide
    rw [← rows_bit hf (by decide : 2541 < 2542) k]
    exact bits k (List.mem_range.mpr hk)
  · have h : ¬ Has gens 2541 k := by
      intro hz
      have hl : k ≤ 8 := (has_bound hz).1
      omega
    exact iff_of_false h (by omega)

end LastGap
