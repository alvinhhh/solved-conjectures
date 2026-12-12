import SplcBids
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.BigOperators

/-! Rational coefficients and finite alphabets, independent of the game
and of the number of copies. -/
namespace ThresholdMarket

def large : ℚ := 10^9
def small : ℚ := 1/10^6
def weight : ℚ := 1/1000

def pocket {V E : Type} : Person V E → ℚ
  | .inl _ => large
  | .inr (.inl _) => 1-small
  | .inr (.inr _) => 4*small

def coeff (a b : ℕ) : ℚ := 1 - a*small + (1/2-3*b)*(small*weight)

def budgets : Finset ℚ := {large,1-small,4*small}

def baseRates : Finset ℚ := {0,1,small,1/large}

def extraRates : Finset ℚ :=
  {0,weight,5} ∪ (Finset.univ.image fun z : Fin 3 × Fin 3 => coeff z.1.val z.2.val)

def allRates : Finset ℚ :=
  baseRates ∪ baseRates.biUnion (fun a => extraRates.image (a+·))

variable {V E : Type}

theorem pocket_mem (i : Person V E) : pocket i ∈ budgets := by
  rcases i with v | e | e <;> simp [pocket,budgets]

theorem pocket_eq (i : Person V E) : (pocket i : ℝ) = budget i := by
  rcases i with v | e | e <;> norm_num [pocket,budget,large,small,R,c]

namespace Graph

variable [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph V E)

def base : Person V E → Good V E → ℚ
  | .inl v, .inr (.inl w) => if w = v then 1 else 0
  | .inr (.inl e), .inl u => if G.tail e = u then small else 0
  | .inr (.inl e), .inr (.inr f) => if f = e then 1 else 0
  | .inr (.inr e), .inr (.inl v) => if G.head e = v then 1 / large else 0
  | _, _ => 0

def extra : Person V E → Good V E → ℚ
  | .inl v, .inl w =>
    if w = v then coeff (enter G.tail v).card (enter G.head v).card else 0
  | .inr (.inr e), .inl v => if G.head e = v then weight else 0
  | .inr (.inr e), .inr (.inr f) => if f = e then 5 else 0
  | _, _ => 0

def rate (i : Person V E) (j : Good V E) (k : Bool) :=
  if k then G.base i j else G.base i j + G.extra i j

theorem base_eq (i : Person V E) (j : Good V E) :
    (G.base i j : ℝ) = line G i j := by
  rcases i with v | e | e <;> rcases j with w | w | f <;>
    simp [base,line,small,c,large,R,apply_ite] <;> grind

theorem extra_eq (i : Person V E) (j : Good V E) :
    (G.extra i j : ℝ) = kink G i j := by
  rcases i with v | e | e <;> rcases j with w | w | f <;>
    simp [extra,kink,coeff,A,weight,d,small,c,apply_ite]
  grind

theorem base_mem (i : Person V E) (j : Good V E) : G.base i j ∈ baseRates := by
  rcases i with v | e | e <;> rcases j with w | w | f <;>
    simp only [base] <;> try split
  all_goals simp [baseRates]

theorem extra_mem (i : Person V E) (j : Good V E) : G.extra i j ∈ extraRates := by
  have hc (v : V) : coeff (enter G.tail v).card (enter G.head v).card ∈ extraRates :=
    Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(⟨_,Nat.lt_succ_of_le (G.out_two v)⟩,⟨_,Nat.lt_succ_of_le (G.in_two v)⟩),
        Finset.mem_univ _, rfl⟩)
  rcases i with v | e | e <;> rcases j with w | w | f <;>
    simp only [extra] <;> try split
  all_goals first | exact hc _ | simp [extraRates]

theorem rate_mem (i : Person V E) (j : Good V E) (k : Bool) : G.rate i j k ∈ allRates := by
  unfold rate
  split
  · exact Finset.mem_union_left _ (G.base_mem i j)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_,G.base_mem i j,Finset.mem_image_of_mem _ (G.extra_mem i j)⟩)

end Graph
end ThresholdMarket

#print axioms ThresholdMarket.large
#print axioms ThresholdMarket.small
#print axioms ThresholdMarket.weight
#print axioms ThresholdMarket.pocket
#print axioms ThresholdMarket.coeff
#print axioms ThresholdMarket.budgets
#print axioms ThresholdMarket.baseRates
#print axioms ThresholdMarket.extraRates
#print axioms ThresholdMarket.allRates
#print axioms ThresholdMarket.pocket_mem
#print axioms ThresholdMarket.pocket_eq
#print axioms ThresholdMarket.Graph.base
#print axioms ThresholdMarket.Graph.extra
#print axioms ThresholdMarket.Graph.rate
#print axioms ThresholdMarket.Graph.base_eq
#print axioms ThresholdMarket.Graph.extra_eq
#print axioms ThresholdMarket.Graph.base_mem
#print axioms ThresholdMarket.Graph.extra_mem
#print axioms ThresholdMarket.Graph.rate_mem
