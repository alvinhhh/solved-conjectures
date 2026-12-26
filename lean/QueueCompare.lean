import QueueTest

/-! A lower bound for comparing actions at a free epoch, in two steps.
The comparison uses the first-event equations only on smaller backlogs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
namespace QueuePriority
open Finset

variable {ι : Type*} [LinearOrder ι] {d : Data ι} (B : Bellman d)

def gap (i j : ι) (s : Finset ι) : ℝ :=
  B.Q i (insert j s) - B.Q j (insert i s)

def bridge (i j : ι) (s : Finset ι) : ℝ :=
  ((d.speed i + d.rate j - d.speed j) * d.reward i - d.rate j * d.reward j) +
    (d.speed j - d.rate j) * (loss B i s - loss B j s) -
    (d.speed i + d.rate j - d.speed j - d.rate i) * extra B j i s

theorem gap_bound {i j : ι} {s : Finset ι} (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j)
    (hfirst : B.V (insert i s) = B.Q i s) :
    bridge B i j s ≤ (d.speed i + d.rate j) * gap B i j s + G d (gap B i j) s := by
  have h₁ := extra_race B hi hj hne
  have h₂ := extra_race B hj hi hne.symm
  rw [hfirst] at h₂
  have e : gap B i j = fun t => B.Q i t - B.Q j t + extra B i j t - extra B j i t := by
    funext t
    unfold gap extra
    ring
  rw [e, g_sub, g_add, g_sub]
  unfold bridge loss
  have h₃ := mul_le_mul_of_nonneg_left (B.dominates j s hj) (d.speed_pos i).le
  linarith only [h₁, h₂, h₃, B.race i s hi, B.race j s hj]

theorem bridge_race {i j : ι} {s : Finset ι} (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j)
    (hfirst : B.V (insert i s) = B.Q i s) :
    (d.speed j + d.rate i) * bridge B i j s + G d (bridge B i j) s =
      slack (d.speed i) (d.rate i) (d.reward i) (d.speed j) (d.rate j) (d.reward j) +
      d.rate j * (d.speed i - d.rate i) * loss B i s -
      d.rate i * (d.speed j - d.rate j) * loss B j s := by
  have he := extra_race B hj hi hne.symm
  rw [hfirst, show B.Q i s - B.V s = d.reward i - loss B i s by unfold loss; ring] at he
  have h₁ := congrArg (fun x => (d.speed j - d.rate j) * x) (loss_race B hi)
  have h₂ := congrArg (fun x => (d.speed j - d.rate j) * x) (loss_race B hj)
  have h₃ := congrArg (fun x => (d.speed i + d.rate j - d.speed j - d.rate i) * x) he
  unfold bridge slack
  rw [g_sub, g_add, g_const, g_mul, g_sub, g_mul]
  linarith only [h₁, h₂, h₃]

theorem compare_actions {i j : ι} {s : Finset ι} (hi : i ∉ s) (hj : j ∉ s) (hne : i ≠ j)
    (hp : passes (d.speed i) (d.rate i) (d.reward i) (d.speed j) (d.rate j) (d.reward j))
    (hfirst : ∀ t ⊆ s, B.V (insert i t) = B.Q i t) :
    B.Q j (insert i s) ≤ B.Q i (insert j s) := by
  have hw : ∀ t ⊆ s, loss B i t ≤ d.reward i := by
    intro t ht
    have h := add_job B (j := i) (s := t) (fun e => hi (ht e))
    rw [hfirst t ht] at h
    unfold loss
    linarith only [h]
  have hbridge : ∀ t ⊆ s, 0 ≤ bridge B i j t := by
    intro t ht
    apply minimum (d := d) (add_pos (d.speed_pos j) (d.rate_pos i))
    intro r hr
    have hs := hr.trans ht
    have hir : i ∉ r := fun e => hi (hs e)
    have hjr : j ∉ r := fun e => hj (hs e)
    rw [bridge_race B hir hjr hne (hfirst r hs)]
    have hb := offset_bounds B hir hjr (fun u hu => hw u (hu.trans hs))
    exact vertex_bound (d.speed_pos j) (d.rate_pos i) (d.rate_pos j) hp
      (loss_nonneg B hir) (hw r hs) (loss_nonneg B hjr) hb.1 hb.2
  apply sub_nonneg.mp
  apply minimum (d := d) (add_pos (d.speed_pos i) (d.rate_pos j)) (gap B i j)
  intro t ht
  exact (hbridge t ht).trans (gap_bound B (fun e => hi (ht e)) (fun e => hj (ht e))
    hne (hfirst t ht))

/-- The order of the distinct labels is the prescribed priority.
Equal-class copies can be given any fixed internal order. -/
def ordered (d : Data ι) : Prop :=
  ∀ i j, i < j → passes (d.speed i) (d.rate i) (d.reward i) (d.speed j) (d.rate j) (d.reward j)

theorem priority (hp : ordered d) {i : ι} {s : Finset ι} (h : ∀ j ∈ s, i < j) :
    B.V (insert i s) = B.Q i s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hi : i ∉ s := fun he => (lt_irrefl i) (h i he)
    obtain ⟨j,hj,he⟩ := B.attained (insert i s) (insert_nonempty _ _)
    rcases mem_insert.mp hj with rfl|hjs
    · rwa [erase_insert hi] at he
    have hij := h j hjs
    rw [erase_insert_of_ne hij.ne] at he
    have hs : ∀ t ⊆ s.erase j, B.V (insert i t) = B.Q i t := by
      intro t ht
      apply ih t (Finset.ssubset_of_subset_of_ssubset ht (erase_ssubset hjs))
      exact fun k hk => h k (erase_subset j s (ht hk))
    have hc := compare_actions B (fun e => hi (erase_subset j s e)) (notMem_erase j s)
      hij.ne (hp i j hij) hs
    rw [insert_erase hjs] at hc
    exact le_antisymm (he.le.trans hc) (B.dominates i s hi)

#print axioms gap_bound
#print axioms bridge_race
#print axioms compare_actions
#print axioms priority
end QueuePriority

#print axioms QueuePriority.gap
#print axioms QueuePriority.bridge
#print axioms QueuePriority.ordered
