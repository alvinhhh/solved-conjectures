import SplcInstance
import SplcCopies

/-! The table utility is the replicated utility at every point of the
enlarged box, including alternatives on its boundary. -/
noncomputable section
namespace ThresholdMarket

open SplcMarket

theorem two_pieces (B a b t : ℝ) (hB : 1 ≤ B) (ht : 0 ≤ t ∧ t ≤ B) :
    (∑ k : Bool, (if k then a else a+b) *
      front (fun k : Bool => if k then B-1 else 1) t k) = a*t + b*min t 1 := by
  have h₀ : Finset.univ.filter (fun r : Bool => r < false) = ∅ := by decide
  have h₁ : Finset.univ.filter (fun r : Bool => r < true) = {false} := by decide
  rw [Fintype.sum_bool]
  simp only [front,h₀,h₁,Finset.sum_empty,Finset.sum_singleton,sub_zero,
    Bool.false_eq_true,↓reduceIte,max_eq_left ht.1]
  rcases le_total t 1 with hl | hl
  · rw [max_eq_right (sub_nonpos.mpr hl), min_eq_right (sub_nonneg.mpr hB),
      min_eq_right hl,min_eq_left hl]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hl),min_eq_right (sub_le_sub ht.2 (le_refl 1)),
      min_eq_left hl,min_eq_right hl]
    ring

namespace Graph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [Nonempty V] (G : Graph V E) (C : Type) [Fintype C] [Nonempty C]

def realized := (G.table_valid C).market

theorem realized_total : (G.realized C).B = Fintype.card C * money V E := funds_eq _ _ _

theorem realized_budget (i : Person V E × C) :
    (G.realized C).budget i = budget i.1 := pocket_eq _

theorem realized_lengths (j : Good V E × C) (k : Bool) :
    (G.realized C).len j k = if k then (G.realized C).B - 1 else 1 := by
  change ((if k then funds V E C - 1 else 1 : ℚ) : ℝ) =
    if k then (funds V E C : ℝ) - 1 else 1
  cases k <;> simp

theorem realized_rates (i : Person V E × C) (j : Good V E × C) (k : Bool) :
    (G.realized C).slope i j k =
      if k then line G i.1 j.1 else line G i.1 j.1 + kink G i.1 j.1 :=
  G.rate_eq _ _ _

theorem realized_utility (i : Person V E × C) (x : Good V E × C → ℝ)
    (hx : (G.realized C).box x) :
    (G.realized C).utility i x = repeatedValue G i.1 (fun j l => x (j,l)) := by
  have hb : 1 ≤ (G.realized C).B := by
    change (1 : ℝ) ≤ (funds V E C : ℝ)
    exact_mod_cast (G.budget_bound C).le
  rw [(G.realized C).prefix_utility i x hx ((G.table_valid C).represents.order i)]
  simp only [Fintype.sum_prod_type, repeatedValue]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  have hlen : (G.realized C).len (j,l) =
      (fun k : Bool => if k then (G.realized C).B - 1 else 1) :=
    funext (G.realized_lengths C _)
  simp only [G.realized_rates,hlen]
  exact two_pieces _ _ _ _ hb (hx (j,l))

end Graph
end ThresholdMarket
end

#print axioms ThresholdMarket.two_pieces
#print axioms ThresholdMarket.Graph.realized
#print axioms ThresholdMarket.Graph.realized_total
#print axioms ThresholdMarket.Graph.realized_budget
#print axioms ThresholdMarket.Graph.realized_lengths
#print axioms ThresholdMarket.Graph.realized_rates
#print axioms ThresholdMarket.Graph.realized_utility
