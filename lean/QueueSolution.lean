import QueueCompare

/-! Construction of a Bellman solution by finite backward induction.
Each call with k remaining waiting jobs uses only k-1 in the next layer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace QueuePriority
open Finset

variable {ι : Type*} [LinearOrder ι]

def best (f : ι → Finset ι → ℝ) (s : Finset ι) : ℝ :=
  if h : s.Nonempty then s.sup' h (fun i => f i (s.erase i)) else 0

theorem best_at (f : ι → Finset ι → ℝ) (s : Finset ι) (h : s.Nonempty) :
    ∃ i ∈ s, best f s = f i (s.erase i) := by
  unfold best
  rw [dite_eq_left h]
  exact Finset.exists_mem_eq_sup' h (fun i => f i (s.erase i))

theorem best_ge (f : ι → Finset ι → ℝ) {i : ι} {s : Finset ι} (hi : i ∈ s) :
    f i (s.erase i) ≤ best f s := by
  unfold best
  rw [dite_eq_left (show s.Nonempty from ⟨i,hi⟩)]
  exact Finset.le_sup' (fun j => f j (s.erase j)) hi

theorem best_eq {f g : ι → Finset ι → ℝ} {s : Finset ι}
    (e : ∀ i ∈ s, f i (s.erase i) = g i (s.erase i)) :
    best f s = best g s := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h, best]
  obtain ⟨i,hi,hf⟩ := best_at f s h
  obtain ⟨j,hj,hg⟩ := best_at g s h
  exact le_antisymm ((hf.trans (e i hi)).le.trans (best_ge g hi))
    ((hg.trans (e j hj).symm).le.trans (best_ge f hj))

variable (d : Data ι)

def step (f : ι → Finset ι → ℝ) (i : ι) (s : Finset ι) : ℝ :=
  (d.speed i * (d.reward i + best f s) +
    ∑ k ∈ s, d.rate k * f i (s.erase k)) / (d.speed i + ∑ k ∈ s, d.rate k)

def layer : ℕ → ι → Finset ι → ℝ
  | 0 => fun i _ => d.reward i
  | k+1 => step d (layer k)

def action (i : ι) (s : Finset ι) : ℝ := layer d s.card i s

theorem action_step (i : ι) (s : Finset ι) :
    action d i s = step d (action d) i s := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · subst s
    have hh : d.speed i ≠ 0 := (d.speed_pos i).ne'
    simp [action, layer, step, best, hh, mul_div_cancel_left₀]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_pos.mpr hs).ne'
  have e : ∀ j ∈ s, ∀ r, layer d k r (s.erase j) = action d r (s.erase j) := by
    intro j hj r
    unfold action
    rw [card_erase_of_mem hj, hk, Nat.succ_sub_one]
  change layer d s.card i s = _
  rw [hk, layer]
  unfold step
  rw [best_eq (g := action d) (s := s) (f := layer d k) (fun j hj => e j hj j)]
  have he : (∑ j ∈ s, d.rate j * layer d k i (s.erase j)) =
      ∑ j ∈ s, d.rate j * action d i (s.erase j) := by
    apply sum_congr rfl
    intro j hj
    rw [e j hj i]
  rw [he]

theorem action_race (i : ι) (s : Finset ι) :
    d.speed i * action d i s + G d (action d i) s =
      d.speed i * (d.reward i + best (action d) s) := by
  have hp : 0 < d.speed i + ∑ k ∈ s, d.rate k :=
    add_pos_of_pos_of_nonneg (d.speed_pos i) (sum_nonneg (fun k _ => (d.rate_pos k).le))
  have e := action_step d i s
  unfold step at e
  have he := (eq_div_iff hp.ne').mp e
  unfold G
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linarith only [he]

def solution : Bellman d where
  V := best (action d)
  Q := action d
  empty := by simp [best]
  dominates := by
    intro i s hi
    have hy := best_ge (action d) (mem_insert_self i s)
    rwa [erase_insert hi] at hy
  attained := best_at (action d)
  race := fun i s _ => action_race d i s

/-- The prescribed action attains the Bellman maximum for every finite backlog. -/
theorem first_optimal (hp : ordered d) {s : Finset ι} (hs : s.Nonempty) :
    best (action d) s = action d (s.min' hs) (s.erase (s.min' hs)) := by
  have hmin := min'_mem s hs
  have h : ∀ j ∈ s.erase (s.min' hs), s.min' hs < j := by
    intro j hj
    obtain ⟨hne,hj'⟩ := mem_erase.mp hj
    exact lt_of_le_of_ne (min'_le s j hj') hne.symm
  have he := priority (solution d) hp h
  rw [insert_erase hmin] at he
  exact he

#print axioms best_at
#print axioms best_ge
#print axioms best_eq
#print axioms action_step
#print axioms action_race
#print axioms solution
#print axioms first_optimal
end QueuePriority

#print axioms QueuePriority.best
#print axioms QueuePriority.step
#print axioms QueuePriority.layer
#print axioms QueuePriority.action
