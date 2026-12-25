import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
The list of phase sizes starts with 1 (phase zero). A phase of size t
can use u singleton openings and v pool moves when u + 2v = t.
A plan records the totals, with the distribution witnessed by the
constructors. This file proves the exact feasibility test and minimum.
-/

namespace MixedPrefix

def odds (ts : List ℕ) : ℕ := (ts.map (fun t => t % 2)).sum

def capacity (ts : List ℕ) : ℕ := (ts.map (fun t => t / 2)).sum

def needed (ts : List ℕ) (A : ℕ) : ℕ := (ts.sum - A + 1) / 2

inductive Plan : List ℕ → ℕ → ℕ → Prop
  | empty : Plan [] 0 0
  | phase {t x e u v : ℕ} {ts : List ℕ} (eq : u + 2 * v = t)
      (tail : Plan ts x e) : Plan (t :: ts) (u + x) (v + e)

theorem decompose (ts : List ℕ) : ts.sum = odds ts + 2 * capacity ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hs : odds (t :: ts) = t % 2 + odds ts := by simp [odds]
    have hc : capacity (t :: ts) = t / 2 + capacity ts := by simp [capacity]
    rw [List.sum_cons]
    omega

theorem plan_totals {ts : List ℕ} {x e : ℕ} (p : Plan ts x e) :
    x + 2 * e = ts.sum ∧ odds ts ≤ x := by
  induction p with
  | empty => exact ⟨rfl, Nat.le_refl _⟩
  | @phase t x e u v ts heq _ ih =>
    have hs : odds (t :: ts) = t % 2 + odds ts := by simp [odds]
    rw [List.sum_cons]
    omega

theorem allocate (ts : List ℕ) (e : ℕ) (he : e ≤ capacity ts) :
    ∃ x, Plan ts x e := by
  induction ts generalizing e with
  | nil =>
    have : e = 0 := Nat.eq_zero_of_le_zero he
    subst e
    exact ⟨0, .empty⟩
  | cons t ts ih =>
    have hc : capacity (t :: ts) = t / 2 + capacity ts := by simp [capacity]
    let v := min (t / 2) e
    have hv : v ≤ t / 2 ∧ v ≤ e := by unfold v; omega
    have hr : e - v ≤ capacity ts := by unfold v; omega
    obtain ⟨x, p⟩ := ih (e - v) hr
    have result : Plan (t :: ts) (t - 2 * v + x) (v + (e - v)) :=
      .phase (by omega) p
    rw [Nat.add_sub_of_le hv.2] at result
    exact ⟨_, result⟩

/-- The odd phases are the only obstruction. If feasible, the stated
ceiling is the smallest possible number of Alice pool moves. -/
theorem prefix_optimum (ts : List ℕ) (A : ℕ) :
    (odds ts ≤ A ↔ ∃ x ≤ A, Plan ts x (needed ts A)) ∧
    ∀ x e, x ≤ A → Plan ts x e → odds ts ≤ A ∧ needed ts A ≤ e := by
  have hs := decompose ts
  constructor
  · constructor
    · intro h
      have hcap : needed ts A ≤ capacity ts := by unfold needed; omega
      obtain ⟨x, p⟩ := allocate ts _ hcap
      have eq := (plan_totals p).1
      unfold needed at eq
      exact ⟨x, by omega, p⟩
    · rintro ⟨x, hx, p⟩
      exact Nat.le_trans (plan_totals p).2 hx
  · intro x e hx p
    have ht := plan_totals p
    unfold needed
    omega

end MixedPrefix

#print axioms MixedPrefix.odds
#print axioms MixedPrefix.capacity
#print axioms MixedPrefix.needed
#print axioms MixedPrefix.Plan
#print axioms MixedPrefix.decompose
#print axioms MixedPrefix.plan_totals
#print axioms MixedPrefix.allocate
#print axioms MixedPrefix.prefix_optimum
