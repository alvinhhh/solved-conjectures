import SketchBudget
import SketchMatrix
import SketchEndpoint
import SketchConvergence

/-!
# Greatest binary linear sketches and the limiting region

The outputs here are the actual ordered pair of messages of prescribed ranks.
The two ranks can differ. The two hypotheses always share a channel.
-/

open Filter Topology
noncomputable section
namespace SketchLimit.Budget

variable {n a b k : ℕ} {p q : ℝ}

theorem greatest_iff_columns (C : Sketch n k) :
    GreatestNoise p q C ↔
      SketchExistence.BestFull p q n (SketchMatrix.columns C) :=
  SketchMatrix.best_iff p q C

theorem greatest_exists_iff_columns (n k : ℕ) (p q : ℝ) :
    (∃ C : Sketch n k, GreatestNoise p q C) ↔
      ∃ l : List (Cube k), SketchExistence.BestFull p q n l :=
  SketchMatrix.exists_best_iff n k p q

/-- The full finite existence criterion for the two encoders. -/
theorem finite_criterion (ha : a ≤ n) (hb : b ≤ n)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (hne : p ≠ q) :
    (∃ (A : Sketch n a) (B : Sketch n b), GreatestPair p q A B) ↔
      Best ha hb p q ∨ p = 0 ∨ p = 1 ∨ q = 0 ∨ q = 1 := by
  rw [exists_greatest_iff ha hb, greatest_exists_iff_columns,
      best_iff_greatest_noise, greatest_iff_columns, SketchMatrix.columns_truncation]
  exact SketchExistence.finite_existence_full hp.1 hp.2 hq.1 hq.2 hne
    ((min_le_left a b).trans ha)

/-- The existence question outside the finite truncation region. -/
theorem outside_region (ha : a ≤ n) (hb : b ≤ n)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (hne : p ≠ q)
    (hout : ¬ Best ha hb p q) :
    (∃ (A : Sketch n a) (B : Sketch n b), GreatestPair p q A B) ↔
      p = 0 ∨ p = 1 ∨ q = 0 ∨ q = 1 := by
  rw [finite_criterion ha hb hp hq hne, or_iff_right hout]

/-- Any two rank extensions of a greatest noise sketch give a greatest pair. -/
theorem extend_greatest (ha : a ≤ n) (hb : b ≤ n)
    (C : Sketch n (min a b)) (hc : GreatestNoise p q C)
    (A : Sketch n a) (B : Sketch n b)
    (hA : ∀ x, (truncation (min_le_left a b)).map (A.map x) = C.map x)
    (hB : ∀ x, (truncation (min_le_right a b)).map (B.map x) = C.map x) :
    GreatestPair p q A B := by
  have hd := decode_common (p := p) (q := q) A B C _ _ hA hB
  exact (beats_pairs_iff ha hb _).mpr fun D => hd.trans (hc D)

/-- Select the collision minimizer, then extend its rows in both encoders.
This works in both orders of the hypotheses. -/
theorem endpoint_choice (ha : a ≤ n) (hb : b ≤ n)
    {d r : ℝ} (hd : d = 0 ∨ d = 1) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∃ (C : Sketch n (min a b)) (A : Sketch n a) (B : Sketch n b),
      SketchMatrix.columns C =
        SketchExistence.endpointMinimizer d r ((min_le_left a b).trans ha) ∧
      (∀ D : Sketch n (min a b), SketchExistence.collision d r (SketchMatrix.columns C) ≤
        SketchExistence.collision d r (SketchMatrix.columns D)) ∧
      (∀ x, (truncation (min_le_left a b)).map (A.map x) = C.map x) ∧
      (∀ x, (truncation (min_le_right a b)).map (B.map x) = C.map x) ∧
      GreatestPair d r A B ∧ GreatestPair r d A B := by
  let hk := (min_le_left a b).trans ha
  let l := SketchExistence.endpointMinimizer d r hk
  have h := SketchExistence.endpoint_minimizer hd hr.1 hr.2 hk
  let C := SketchMatrix.ofColumns l h.1 h.2.1
  have hc : SketchMatrix.columns C = l := SketchMatrix.columns_ofColumns _ _ _
  obtain ⟨A, hA⟩ := extend_sketch C (min_le_left a b) ha
  obtain ⟨B, hB⟩ := extend_sketch C (min_le_right a b) hb
  refine ⟨C, A, B, hc, ?_, hA, hB, ?_, ?_⟩
  · intro D
    rw [hc]
    exact h.2.2.1 _ (SketchMatrix.columns_length D) (SketchMatrix.columns_reach D)
  · apply extend_greatest ha hb C _ A B hA hB
    rw [greatest_iff_columns, hc]
    exact h.2.2.2.1
  · apply extend_greatest ha hb C _ A B hA hB
    rw [greatest_iff_columns, hc]
    exact h.2.2.2.2

/-- One cutoff simultaneously covers all compressed lengths and budget splits. -/
theorem distributed_limit (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hne : p ≠ q) :
    ∀ᶠ k : ℕ in atTop, ∀ (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n),
      min a b = k → k < n → (Best ha hb p q ↔ rho p * rho q ≤ 0) := by
  filter_upwards [limit_region hp hq hne] with k hk
  intro n a b ha hb he hn
  subst k
  exact (best_iff_smaller_best ha hb p q).trans (hk n hn)

theorem distributed_convergence {length left right : ℕ → ℕ}
    (ha : ∀ i, left i ≤ length i) (hb : ∀ i, right i ≤ length i)
    (hg : Tendsto (fun i => min (left i) (right i)) atTop atTop)
    (hc : ∀ i, min (left i) (right i) < length i)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (hne : p ≠ q) :
    ∀ᶠ i in atTop, Best (ha i) (hb i) p q ↔ rho p * rho q ≤ 0 := by
  filter_upwards [hg.eventually (distributed_limit hp hq hne)] with i hi
  exact hi _ _ _ (ha i) (hb i) rfl (hc i)

#print axioms finite_criterion
#print axioms outside_region
#print axioms extend_greatest
#print axioms endpoint_choice
#print axioms distributed_limit
#print axioms distributed_convergence

end SketchLimit.Budget
