import KnappCore
import KnappSums

open Finset
noncomputable section
namespace Knapp
variable {α : Type*} [DecidableEq α]
open scoped Classical

/-- Signed feasibility count at a chosen rank. -/
def alt (G : IntervalGreedoid α) (k : ℕ) (W : Finset α) : ℤ :=
  ∑ I ∈ W.powerset, if G.feasible I then (-1 : ℤ) ^ (k - I.card) else 0

def delta (G : IntervalGreedoid α) (N U : Finset α) : ℤ :=
  (2 : ℤ) ^ (unlocked G N U).card - 1

/-- Sum of the contributions for which the restriction already has rank k. -/
def fullWeight (G : IntervalGreedoid α) (k : ℕ) (U : Finset α) : ℤ :=
  ∑ W ∈ U.powerset, if rank G W = k then
    (-1 : ℤ) ^ (U \ W).card * alt G k W else 0

/-- The defect at the critical rank after the inaccessible singletons are summed out. -/
def defect (G : IntervalGreedoid α) (S N : Finset α) (k : ℕ) : ℤ :=
  ∑ U ∈ S.powerset, if rank G U = k then
    delta G N U * ((if G.feasible U then 1 else 0) - fullWeight G k U) else 0

end Knapp
