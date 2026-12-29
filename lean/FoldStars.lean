import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.SetTheory.Cardinal.Finite

open scoped BigOperators

namespace FoldGap

theorem weak_finite {ι : Type} [Fintype ι] (n : ℕ) :
    Finite {f : ι → ℕ // ∑ i, f i = n} := by
  classical
  exact Finite.of_equiv (Sym ι n) (Sym.equivNatSumOfFintype ι n)

theorem weak_card {ι : Type} [Fintype ι] [Nonempty ι] (n : ℕ) :
    Nat.card {f : ι → ℕ // ∑ i, f i = n} =
      (n + Fintype.card ι - 1).choose (Fintype.card ι - 1) := by
  classical
  rw [Nat.card_congr (Sym.equivNatSumOfFintype ι n).symm, Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, Nat.add_comm (Fintype.card ι) n]
  exact Nat.choose_symm_of_eq_add (Nat.add_sub_assoc Fintype.card_pos n)

end FoldGap
