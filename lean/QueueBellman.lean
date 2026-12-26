import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A first-event formulation on individually labelled jobs.
The value of a committed job includes its own reward. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace QueuePriority
open Finset

structure Data (ι : Type*) where
  speed : ι → ℝ
  rate : ι → ℝ
  reward : ι → ℝ
  speed_pos : ∀ i, 0 < speed i
  rate_pos : ∀ i, 0 < rate i
  reward_pos : ∀ i, 0 < reward i

variable {ι : Type*} [LinearOrder ι]

/-- Minus the generator of the process of waiting jobs. -/
def G (d : Data ι) (f : Finset ι → ℝ) (s : Finset ι) : ℝ :=
  ∑ k ∈ s, d.rate k * (f s - f (s.erase k))

/-- V is the value at a free epoch. Q i s is the value with i in service
and s still waiting. The race equation conditions on the very next event. -/
structure Bellman (d : Data ι) where
  V : Finset ι → ℝ
  Q : ι → Finset ι → ℝ
  empty : V ∅ = 0
  dominates : ∀ i s, i ∉ s → Q i s ≤ V (insert i s)
  attained : ∀ s : Finset ι, s.Nonempty → ∃ i ∈ s, V s = Q i (s.erase i)
  race : ∀ i s, i ∉ s →
    d.speed i * Q i s + G d (Q i) s = d.speed i * (d.reward i + V s)

variable {d : Data ι}
theorem g_sub (d : Data ι) (f g : Finset ι → ℝ) (s : Finset ι) :
    G d (fun t => f t - g t) s = G d f s - G d g s := by
  unfold G
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem g_add (d : Data ι) (f g : Finset ι → ℝ) (s : Finset ι) :
    G d (fun t => f t + g t) s = G d f s + G d g s := by
  unfold G
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem g_mul (d : Data ι) (c : ℝ) (f : Finset ι → ℝ) (s : Finset ι) :
    G d (fun t => c * f t) s = c * G d f s := by
  unfold G
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem g_const (d : Data ι) (c : ℝ) (s : Finset ι) :
    G d (fun _ => c) s = 0 := by simp [G]

/-- Discrete comparison on all subsets of a finite set. -/
theorem minimum {s : Finset ι} {r : ℝ} (hr : 0 < r) (f : Finset ι → ℝ)
    (h : ∀ t ⊆ s, 0 ≤ r * f t + G d f t) : 0 ≤ f s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_contra! hn
    have hg : G d f s ≤ 0 := by
      apply sum_nonpos
      intro k hk
      have le := ih (s.erase k) (erase_ssubset hk)
        (fun t ht => h t (ht.trans (erase_subset k s)))
      exact mul_nonpos_of_nonneg_of_nonpos (d.rate_pos k).le (sub_nonpos.mpr (hn.le.trans le))
    exact (not_lt_of_ge (h s (Subset.refl _))) (add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg hr hn) hg)

variable (B : Bellman d)

/-- Change in a committed value on adding one waiting job. -/
def extra (i j : ι) (s : Finset ι) : ℝ := B.Q i (insert j s) - B.Q i s

theorem extra_race {i j : ι} {s : Finset ι} (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j) :
    (d.speed i + d.rate j) * extra B i j s + G d (extra B i j) s =
      d.speed i * (B.V (insert j s) - B.V s) := by
  have hg : G d (B.Q i) (insert j s) =
      d.rate j * extra B i j s + G d (fun t => B.Q i (insert j t)) s := by
    unfold G
    rw [sum_insert hj, erase_insert hj]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [erase_insert_of_ne (show j ≠ k from fun e => hj (e ▸ hk))]
  have e := B.race i (insert j s) (by simp [hne, hi])
  rw [hg] at e
  unfold extra at e ⊢
  rw [g_sub]
  linarith only [e, B.race i s hi]

theorem add_job {j : ι} {s : Finset ι} (hj : j ∉ s) :
    B.V s ≤ B.V (insert j s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      have e := B.race j ∅ hj
      rw [show G d (B.Q j) ∅ = 0 by simp [G], add_zero, B.empty, add_zero] at e
      have e' := mul_left_cancel₀ (d.speed_pos j).ne' e
      exact (B.empty.le.trans ((d.reward_pos j).le.trans (e'.symm.le.trans (B.dominates j ∅ hj))))
    obtain ⟨i, hi, he⟩ := B.attained s h
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    have le : 0 ≤ extra B i j (s.erase i) := by
      apply minimum (d := d) (add_pos (d.speed_pos i) (d.rate_pos j))
      intro t ht
      have hjt : j ∉ t := fun e => hj (erase_subset i s (ht e))
      rw [extra_race B (fun e => notMem_erase i s (ht e)) hjt hij]
      exact mul_nonneg (d.speed_pos i).le (sub_nonneg.mpr
        (ih t (Finset.ssubset_of_subset_of_ssubset ht (erase_ssubset hi)) hjt))
    have hu := B.dominates i (insert j (s.erase i)) (by simp [hij])
    rw [insert_comm, insert_erase hi] at hu
    rw [he]
    exact (sub_nonneg.mp le).trans hu

def loss (i : ι) (s : Finset ι) : ℝ := d.reward i + B.V s - B.Q i s

theorem loss_race {i : ι} {s : Finset ι} (hi : i ∉ s) :
    d.speed i * loss B i s + G d (loss B i) s = G d B.V s := by
  unfold loss
  rw [g_sub, g_add, g_const]
  linarith only [B.race i s hi]

theorem loss_nonneg {i : ι} {s : Finset ι} (hi : i ∉ s) : 0 ≤ loss B i s := by
  apply minimum (d := d) (d.speed_pos i)
  intro t ht
  rw [loss_race B (fun e => hi (ht e))]
  apply sum_nonneg
  intro k hk
  have e := add_job B (notMem_erase k t)
  rw [insert_erase hk] at e
  exact mul_nonneg (d.rate_pos k).le (sub_nonneg.mpr e)

#print axioms minimum
#print axioms extra_race
#print axioms add_job
#print axioms loss_race
#print axioms loss_nonneg
end QueuePriority

#print axioms QueuePriority.Data
#print axioms QueuePriority.G
#print axioms QueuePriority.Bellman
#print axioms QueuePriority.extra
#print axioms QueuePriority.loss
