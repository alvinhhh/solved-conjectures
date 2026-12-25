import PoolSavings
import PoolPhases

/-!
A complete play exists from each admissible position. At the initial
position all such plays obey the saving bound. The two final parity
comparisons use the move counts of Section 5 of the proof.
-/

namespace PoolAnswer

open PoolSavings

theorem can_finish (p : State) (h : ∀ s ∈ p.M, 3 ≤ s) :
    ∃ q, Reach p q ∧ Finished q := by
  by_cases done : Finished p
  · exact ⟨p, Relation.ReflTransGen.refl, done⟩
  obtain ⟨u, hu⟩ := exists_step p done
  obtain ⟨q, hq, hf⟩ := can_finish u (sizes_step h hu)
  exact ⟨q, Relation.ReflTransGen.head hu hq, hf⟩
termination_by remaining p
decreasing_by
  have := remaining_step h hu
  omega

theorem savings_bound (A : ℕ) (M : Multiset ℕ) (hA : 1 ≤ A)
    (hM : ∀ s ∈ M, 3 ≤ s) (h0 : M ≠ 0) :
    (∃ q, Reach (start A M) q ∧ Finished q) ∧
    ∀ q, Reach (start A M) q → Finished q →
      A + M.card + q.b + delta A (oddCount M) ≤ A + (M.map (fun s => (s + 1) / 2)).sum := by
  exact ⟨can_finish _ hM, fun _ r f => colour_count_bound A M hA hM h0 r f⟩

/-- Two triples at the end of the sorted list, Case 2. -/
theorem two_triples (A w R P M : ℕ) (hp : 2 * P = 2 * A + 6 + R + w)
    (hm : P ≤ M + 2) (hg : 2 * A + 1 + ((R + 1 - A) + 1) / 2 ≤ M) :
    P ≤ M + delta A w := by
  unfold delta
  split_ifs <;> omega

/-- All nonsingleton openings are Bob's, Case 3. Here x and e count
Alice's singleton and inner moves before Bob opens the last triple. -/
theorem last_triple (A w R P M x e : ℕ) (hp : 2 * P = 2 * A + 3 + R + w)
    (hm : P ≤ M + 2) (he : x + 2 * e = R + 1)
    (hfix : (x = A ∧ 2 * A + e = M) ∨ (x < A ∧ 2 * A + e ≤ M + 1)) :
    P ≤ M + delta A w := by
  unfold delta
  split_ifs <;> omega

end PoolAnswer

#print axioms PoolAnswer.can_finish
#print axioms PoolAnswer.savings_bound
#print axioms PoolAnswer.two_triples
#print axioms PoolAnswer.last_triple
