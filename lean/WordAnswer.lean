import WordSupremum
import WordMain

namespace WordSupremum

variable (α β : Type) [Fintype α] [Nontrivial α] [Finite β] [Nontrivial β]

/-- Foster, Saarela and Vanhatalo, Open Problem 2, for all finite nonunary alphabets.
The ratio set uses the supremum over injective morphisms inside the supremum over words. -/
theorem open_problem_two :
    (paperRatios α β).Nonempty ∧
    IsLUB (paperRatios α β) (2 * (Fintype.card α : ℝ) - 2) ∧
    sSup (paperRatios α β) = 2 * (Fintype.card α : ℝ) - 2 := by
  have h := Fintype.one_lt_card (α := α)
  exact problem_two (d := Fintype.card α - 1) (by omega) (WordsLower.lower (by omega))

theorem exact_mapped_exponent :
    WordSupremum.F α β = 2 * (Fintype.card α : ℝ) - 2 :=
  exact_for_alphabets α β (WordsLower.lower (by have := Fintype.one_lt_card (α := α); omega))

#print axioms open_problem_two
#print axioms exact_mapped_exponent
end WordSupremum
