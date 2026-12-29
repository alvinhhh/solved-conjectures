import FoldDurfee
import FoldCells
import Mathlib.Data.Nat.Sqrt
import Mathlib.SetTheory.Cardinal.Finite

namespace FoldGap

theorem durfee_sum (V : YoungDiagram → ℕ → Prop) {n : ℕ} (hn : 0 < n)
    (h : ∀ d : ℕ, 0 < d → Finite {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ V μ d}) :
    Nat.card {μ : YoungDiagram // μ.card = n ∧ ∃ d, IsDurfee μ d ∧ V μ d} =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt n),
        Nat.card {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ V μ d} := by
  let sizes := Finset.Icc 1 (Nat.sqrt n)
  let fiber (d : ℕ) := {μ : YoungDiagram // IsDurfee μ d ∧ μ.card = n ∧ V μ d}
  let diagrams := {μ : YoungDiagram // μ.card = n ∧ ∃ d, IsDurfee μ d ∧ V μ d}
  let forget : (Σ d : ↥sizes, fiber d.val) → diagrams := fun ⟨d, μ⟩ =>
    ⟨μ.val, μ.property.2.1, d.val, μ.property.1, μ.property.2.2⟩
  have bij : Function.Bijective forget := by
    constructor
    · rintro ⟨d, ⟨μ, hμ⟩⟩ ⟨e, ⟨ν, hν⟩⟩ heq
      have he : μ = ν := congrArg Subtype.val heq
      subst ν
      have hd : d = e := Subtype.ext ((existsUnique_durfee μ).unique hμ.1 hν.1)
      subst e
      rfl
    · rintro ⟨μ, hμ, d, hd, hv⟩
      have weight := (card_zone (mem_zone hd)).symm.trans hμ
      have hdmem : d ∈ sizes := by
        refine Finset.mem_Icc.mpr ⟨?_, Nat.le_sqrt.mpr (by omega)⟩
        apply Nat.pos_of_ne_zero
        intro hz
        subst d
        exact (Nat.ne_of_gt hn) weight.symm
      exact ⟨⟨⟨d, hdmem⟩, ⟨μ, hd, hμ, hv⟩⟩, rfl⟩
  let : ∀ d : ↥sizes, Finite (fiber d.val) :=
    fun d => h d.val (Finset.mem_Icc.mp d.property).1
  rw [Nat.card_congr (Equiv.ofBijective forget bij).symm, Nat.card_sigma]
  exact Finset.sum_attach sizes (fun d => Nat.card (fiber d))

theorem durfee_zero (V : YoungDiagram → ℕ → Prop) (hV : V ⊥ 0) :
    Nat.card {μ : YoungDiagram // μ.card = 0 ∧ ∃ d, IsDurfee μ d ∧ V μ d} = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ?_⟩
  · intro μ ν
    apply Subtype.ext
    apply YoungDiagram.ext
    exact (Finset.card_eq_zero.mp μ.property.1).trans (Finset.card_eq_zero.mp ν.property.1).symm
  · exact ⟨⟨⊥, rfl, 0, ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,
        YoungDiagram.notMem_bot _⟩, hV⟩⟩

end FoldGap
