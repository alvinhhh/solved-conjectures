import BobValues
import PoolAnswer
import Mathlib.Data.Multiset.Replicate

set_option autoImplicit false
set_option warningAsError true

namespace TripleGame

open BobGame PoolSavings

private def unopened (a : ℕ) (M : Parts) : Parts := Multiset.replicate a 1 + M

private theorem single_eq {a : ℕ} (M : Parts) (ha : 0 < a) :
    unopened a M = 1 ::ₘ unopened (a - 1) M := by
  unfold unopened
  rw [← Multiset.cons_add, ← Multiset.replicate_succ, Nat.sub_add_cancel ha]

private theorem part_eq (a : ℕ) {M : Parts} {r : ℕ} (hr : r ∈ M) :
    unopened a M = r ::ₘ unopened a (M.erase r) := by
  unfold unopened
  rw [← Multiset.add_cons, Multiset.cons_erase hr]

private theorem unopened_good (a : ℕ) {M : Parts} (hm : ∀ r ∈ M, 3 ≤ r) :
    Good (unopened a M) := by
  intro r hr
  rw [unopened, Multiset.mem_add, Multiset.mem_replicate] at hr
  rcases hr with ⟨_, rfl⟩ | h
  · exact Nat.zero_lt_one
  · have := hm r h
    omega

private theorem opening (s : Scores) {U V : Parts} {r : ℕ} (t : ℕ)
    (good : Good U) (eq : U = r ::ₘ V) : s.A U t ≤ s.B V (t + (r - 1)) := by
  subst U
  exact s.a_open r V t (good r (Multiset.mem_cons_self r V))
    (fun k hk => good k (Multiset.mem_cons_of_mem hk))

/-- Bob's points so far plus the value of the remaining game. -/
private def total (s : Scores) (p : State) : ℕ :=
  p.b + if p.alice then s.A (unopened p.a p.M) p.T else s.B (unopened p.a p.M) p.T

private theorem score_step (s : Scores) (p : State) (hm : ∀ r ∈ p.M, 3 ≤ r)
    (live : ¬ Finished p) : ∃ q, Step p q ∧ total s p ≤ total s q := by
  have good := unopened_good p.a hm
  cases turn : p.alice with
  | true =>
    obtain ⟨q, step⟩ := exists_step p live
    refine ⟨q, step, ?_⟩
    obtain ⟨mv, legal, _, rfl⟩ := step
    cases mv with
    | eat =>
      have ht : 0 < p.T := legal.1
      have bound := s.a_pool _ (p.T - 1) good
      rw [Nat.sub_add_cancel ht] at bound
      simpa [total, PoolSavings.next, turn] using Nat.add_le_add_left bound p.b
    | single =>
      have ha : 0 < p.a := legal
      have bound := opening s p.T good (single_eq p.M ha)
      simpa [total, PoolSavings.next, turn] using Nat.add_le_add_left bound p.b
    | part r =>
      have hr : r ∈ p.M := legal
      have bound := opening s p.T good (part_eq p.a hr)
      simpa [total, PoolSavings.next, turn] using Nat.add_le_add_left bound p.b
  | false =>
    have ne : unopened p.a p.M ≠ 0 := by
      intro eq
      have card := congrArg Multiset.card eq
      rw [unopened, Multiset.card_add, Multiset.card_replicate, Multiset.card_zero] at card
      exact live ⟨by omega, Multiset.card_eq_zero.mp (by omega)⟩
    rcases s.b_best _ p.T good ne with ⟨t, ht, best⟩ | ⟨r, V, eq, best⟩
    · refine ⟨_, ⟨.eat, ⟨by omega, live⟩, by simp [turn], rfl⟩, ?_⟩
      rw [ht] at best
      simp [total, PoolSavings.next, turn, ht, best, Nat.add_assoc]
    · have hr : r ∈ unopened p.a p.M := eq.symm ▸ Multiset.mem_cons_self r V
      rw [unopened, Multiset.mem_add, Multiset.mem_replicate] at hr
      rcases hr with ⟨ha, rfl⟩ | h
      · have pos := Nat.pos_of_ne_zero ha
        rw [single_eq p.M pos, Multiset.cons_inj_right] at eq
        subst V
        refine ⟨_, ⟨.single, pos, by simp [turn], rfl⟩, ?_⟩
        simp [total, PoolSavings.next, turn, best]
      · rw [part_eq p.a h, Multiset.cons_inj_right] at eq
        subst V
        refine ⟨_, ⟨.part r, h, by simp [turn], rfl⟩, ?_⟩
        simp [total, PoolSavings.next, turn, best]

private theorem finish (s : Scores) (p : State) (hm : ∀ r ∈ p.M, 3 ≤ r) :
    ∃ q, Reach p q ∧ Finished q ∧ total s p ≤ q.b := by
  by_cases done : Finished p
  · refine ⟨p, Relation.ReflTransGen.refl, done, ?_⟩
    simp [total, unopened, done.1, done.2, s.a_nil, s.b_nil]
  obtain ⟨u, step, bound⟩ := score_step s p hm done
  obtain ⟨q, reach, ended, score⟩ := finish s u (sizes_step hm step)
  exact ⟨q, Relation.ReflTransGen.head step reach, ended, bound.trans score⟩
termination_by remaining p
decreasing_by
  have := remaining_step hm step
  omega

theorem savings (s : Scores) (a : ℕ) (M : Parts) (ha : 1 ≤ a) (hm : ∀ r ∈ M, 3 ≤ r)
    (hne : M ≠ 0) :
    s.A (Multiset.replicate a 1 + M) 0 + PoolSavings.delta a (PoolSavings.oddCount M) ≤
      PoolSavings.hsum M := by
  obtain ⟨q, reach, ended, score⟩ := finish s (start a M) hm
  have bound := PoolSavings.alice_saving a M ha hm hne reach ended
  simp [total, start, unopened] at score
  omega

end TripleGame
