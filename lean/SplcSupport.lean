import SplcReduction

/-! Bounds on both sides of the support graph, before amplification. -/
noncomputable section
namespace ThresholdMarket.Graph

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E] (G : Graph V E)

def projects : Person V E → Finset (Good V E)
  | .inl v => {X v, U v}
  | .inr (.inl e) => {X (G.tail e), Q e}
  | .inr (.inr e) => {X (G.head e), U (G.head e), Q e}

def buyers : Good V E → Finset (Person V E)
  | .inl v => insert (P v)
      (((enter G.tail v).image K) ∪ ((enter G.head v).image H))
  | .inr (.inl v) => insert (P v) ((enter G.head v).image H)
  | .inr (.inr e) => {K e, H e}

theorem projects_bound (i : Person V E) : (G.projects i).card ≤ 3 := by
  rcases i with v | e | e <;> simp [projects,X,U,Q]

theorem buyers_bound (j : Good V E) : (G.buyers j).card ≤ 5 := by
  rcases j with v | v | e
  · apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (G.out_two v))
        (Finset.card_image_le.trans (G.in_two v)))
  · apply (Finset.card_insert_le _ _).trans
    exact Nat.succ_le_succ ((Finset.card_image_le.trans (G.in_two v)).trans (by decide))
  · simp [buyers,K,H]

theorem outside_projects (i : Person V E) (j : Good V E) (h : j ∉ G.projects i) :
    line G i j = 0 ∧ kink G i j = 0 := by
  rcases i with v | e | e <;> rcases j with w | w | f <;>
    simp [projects,X,U,Q] at h <;> simp [line,kink] <;> grind

theorem outside_buyers (i : Person V E) (j : Good V E) (h : i ∉ G.buyers j) :
    line G i j = 0 ∧ kink G i j = 0 := by
  rcases i with v | e | e <;> rcases j with w | w | f <;>
    simp [buyers,P,K,H,enter] at h <;> simp [line,kink] <;> grind

end ThresholdMarket.Graph
end

#print axioms ThresholdMarket.Graph.projects
#print axioms ThresholdMarket.Graph.buyers
#print axioms ThresholdMarket.Graph.projects_bound
#print axioms ThresholdMarket.Graph.buyers_bound
#print axioms ThresholdMarket.Graph.outside_projects
#print axioms ThresholdMarket.Graph.outside_buyers
