import SplcRealize

/-! Decode the weak search relation itself. The returned pair need not
have full columns and need not have been constructed by any particular map. -/
noncomputable section
namespace ThresholdMarket.Graph

open SplcMarket

variable {V E C : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [Nonempty V] [Fintype C] [Nonempty C] (G : Graph V E) {ε : ℝ}

theorem replicated {x : Good V E × C → ℝ} {p : Person V E × C → Good V E × C → ℝ}
    (h : (G.realized C).Accepts ε x p) :
    Copies G ε (fun j l => x (j,l)) (fun i k j l => p (i,k) (j,l)) := by
  obtain ⟨hx,ht,hn,_,hd,hu,_⟩ := h
  refine ⟨fun i k j l => hn (i,k) (j,l), ?_,?_,?_,?_⟩
  · intro j l
    rw [← G.realized_total C]
    exact hx (j,l)
  · rw [Fintype.sum_prod_type,G.realized_total] at ht
    exact ht
  · intro j l
    simpa only [Fintype.sum_prod_type] using hu (j,l)
  · intro i k y hy hb
    let z : Good V E × C → ℝ := fun a => y a.1 a.2
    have hz : (G.realized C).box z := by
      intro a
      rw [G.realized_total]
      exact hy a.1 a.2
    have hc : charge (p (i,k)) z ≤ (G.realized C).budget (i,k) := by
      rw [charge,Fintype.sum_prod_type,G.realized_budget]
      exact hb
    have hr := hd (i,k) z hz hc
    rw [G.realized_utility C _ _ hz, G.realized_utility C _ _ hx] at hr
    exact hr

theorem single_total : (G.realized Unit).B = money V E := by simp [G.realized_total]

theorem single_utility (i : Person V E) (x : Good V E × Unit → ℝ)
    (hx : (G.realized Unit).box x) :
    (G.realized Unit).utility (i,()) x = util G i (fun j => x (j,())) := by
  rw [G.realized_utility Unit _ _ hx]
  simp only [util,repeatedValue,Fintype.sum_unique]

theorem single {x : Good V E × Unit → ℝ} {p : Person V E × Unit → Good V E × Unit → ℝ}
    (h : (G.realized Unit).Accepts ε x p) :
    Approx G ε (fun j => x (j,())) (fun i j => p (i,()) (j,())) := by
  obtain ⟨hx,ht,hn,ha,hd,hu,hl⟩ := h
  refine ⟨fun i j => hn (i,()) (j,()),?_,?_,?_,?_,?_,?_⟩
  · intro j
    rw [← G.single_total]
    exact hx (j,())
  · simpa only [Fintype.sum_prod_type,Fintype.sum_unique,G.single_total] using ht
  · intro i
    simpa only [charge,cost,Fintype.sum_prod_type,Fintype.sum_unique,G.realized_budget] using
      ha (i,())
  · intro i y hy hb
    let z := fun a : Good V E × Unit => y a.1
    have hz : (G.realized Unit).box z := by
      intro a
      rw [G.single_total]
      exact hy a.1
    have hc : charge (p (i,())) z ≤ (G.realized Unit).budget (i,()) := by
      rw [charge,Fintype.sum_prod_type,G.realized_budget]
      simpa only [z,cost,Fintype.sum_unique] using hb
    have hr := hd (i,()) z hz hc
    rw [G.single_utility i _ hz, G.single_utility i _ hx] at hr
    exact hr
  · intro j
    simpa only [Fintype.sum_prod_type,Fintype.sum_unique] using hu (j,())
  · intro j
    simpa only [Fintype.sum_prod_type,Fintype.sum_unique] using hl (j,())

theorem accepted {x : Good V E × C → ℚ} {p : Person V E × C → Good V E × C → ℚ}
    {a : ℚ} (h : (G.table C).verify a x p = true) :
    (G.realized C).Accepts a (fun j => x j) (fun i j => p i j) :=
  (((G.table_valid C).verify_iff a x p).mp h).1

end ThresholdMarket.Graph
end

#print axioms ThresholdMarket.Graph.replicated
#print axioms ThresholdMarket.Graph.single_total
#print axioms ThresholdMarket.Graph.single_utility
#print axioms ThresholdMarket.Graph.single
#print axioms ThresholdMarket.Graph.accepted
