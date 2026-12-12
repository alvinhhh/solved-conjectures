import SplcSegments
import SplcInterface
import Mathlib.Tactic.FinCases

/-! The hard inputs in the original segment format, including solutions
that are real or have incomplete price columns. -/
namespace ThresholdMarket.Graph

open SplcMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (C : Type) [Fintype C]

def schedule : Schedule (Person V E × C) (Good V E × C) 2 where
  B := (G.table C).B
  budget := (G.table C).budget
  len _ j k := (G.table C).len j (decide (k = 1))
  rate i j k := (G.table C).slope i j (decide (k = 1))

variable [Nonempty C]

theorem schedule_valid : (G.schedule C).Valid where
  positive := zero_lt_one.trans (G.budget_bound C)
  budgets := (G.table_valid C).positive
  total := (G.table_valid C).total
  lengths _ j k := (G.table_valid C).nonneg j (decide (k = 1))
  capacity _ j := by
    have h := (G.table_valid C).capacity j
    rw [Fintype.sum_bool,add_comm] at h
    rw [Fin.sum_univ_two]
    exact h
  slopes i j k := (G.table_valid C).slopes i j (decide (k = 1))
  ordered i j := by
    intro a b hab
    apply (G.table_valid C).decreasing i j (a := decide (a = 1)) (b := decide (b = 1))
    fin_cases a <;> fin_cases b <;> first | decide | exact False.elim (by revert hab; decide)

variable [Nonempty V]

theorem schedule_utility (i : Person V E × C) {x : Good V E × C → ℝ}
    (hx : (G.realized C).box x) :
    (G.schedule C).utility i x = (G.realized C).utility i x := by
  rw [(G.realized C).prefix_utility i x hx ((G.table_valid C).represents.order i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two,Fintype.sum_bool,add_comm]
  have f₀ : (Finset.univ.filter fun t : Fin 2 => t < 0) = ∅ := by decide
  have f₁ : (Finset.univ.filter fun t : Fin 2 => t < 1) = {0} := by decide
  have b₀ : (Finset.univ.filter fun t : Bool => t < false) = ∅ := by decide
  have b₁ : (Finset.univ.filter fun t : Bool => t < true) = {false} := by decide
  simp only [front,f₀,f₁,b₀,b₁,Finset.sum_empty,Finset.sum_singleton]
  rfl

theorem schedule_iff (ε : ℝ) (x : Good V E × C → ℝ)
    (p : Person V E × C → Good V E × C → ℝ) :
    (G.schedule C).Equilibrium ε x p ↔ (G.realized C).Accepts ε x p := by
  constructor
  · rintro ⟨hx,ht,hn,ha,hd,hu,hl⟩
    refine ⟨hx,ht,hn,ha,?_,hu,hl⟩
    intro i y hy hb
    rw [← G.schedule_utility C i hy, ← G.schedule_utility C i hx]
    exact hd i y hy hb
  · rintro ⟨hx,ht,hn,ha,hd,hu,hl⟩
    refine ⟨hx,ht,hn,ha,?_,hu,hl⟩
    intro i y hy hb
    rw [G.schedule_utility C i hy,G.schedule_utility C i hx]
    exact hd i y hy hb

end ThresholdMarket.Graph

#print axioms ThresholdMarket.Graph.schedule
#print axioms ThresholdMarket.Graph.schedule_valid
#print axioms ThresholdMarket.Graph.schedule_utility
#print axioms ThresholdMarket.Graph.schedule_iff
