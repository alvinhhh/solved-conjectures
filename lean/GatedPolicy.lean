import GatedSharp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section

namespace GateCycle

/-- A finite deterministic decision problem with real rewards and discounts
that may differ across actions. A feasible starting policy is specified separately. -/
structure Model (I A : Type) where
  src : A → I
  dst : A → I
  reward : A → ℝ
  disc : A → ℝ
  discount : ∀ a, 0 ≤ disc a ∧ disc a < 1

namespace Model
open scoped Classical

variable {I A : Type} (M : Model I A)

abbrev Policy := {p : I → A // ∀ i, M.src (p i) = i}

/-- The linear part of the policy evaluation equations. -/
def residual (p : M.Policy) : (I → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun v i := v i - M.disc (p.val i) * v (M.dst (p.val i))
  map_add' := by
    intro v w
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro a v
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

variable [Fintype I]

theorem residual_order (p : M.Policy) {v w : I → ℝ}
    (h : ∀ i, M.residual p v i ≤ M.residual p w i) (i : I) : v i ≤ w i := by
  let z := fun j => v j - w j
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ z ⟨i, Finset.mem_univ _⟩
  suffices h0 : z j ≤ 0 from sub_nonpos.mp ((hj i (Finset.mem_univ _)).trans h0)
  by_contra! hbad
  have he : v j - M.disc (p.val j) * v (M.dst (p.val j)) ≤
      w j - M.disc (p.val j) * w (M.dst (p.val j)) := h j
  have hd := M.discount (p.val j)
  have hlt := (mul_le_mul_of_nonneg_left
    (hj (M.dst (p.val j)) (Finset.mem_univ _)) hd.1).trans_lt
      (mul_lt_of_lt_one_left hbad hd.2)
  dsimp only [z] at hlt
  linarith only [he, hlt]

theorem residual_injective (p : M.Policy) : Function.Injective (M.residual p) := by
  intro v w he
  funext i
  exact le_antisymm (M.residual_order p (fun j => (congrFun he j).le) i)
    (M.residual_order p (fun j => (congrFun he j).ge) i)

/-- Existence follows by finite dimensionality, uniqueness by comparison at a maximum. -/
theorem evaluation (p : M.Policy) :
    ∃! v : I → ℝ, ∀ i, v i = M.reward (p.val i) + M.disc (p.val i) * v (M.dst (p.val i)) := by
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (M.residual_injective p)
    (fun i => M.reward (p.val i))
  refine ⟨v, ?_, ?_⟩
  · intro i
    exact sub_eq_iff_eq_add.mp (congrFun hv i)
  · intro w hw
    apply M.residual_injective p
    rw [hv]
    funext i
    exact sub_eq_iff_eq_add.mpr (hw i)

def value (p : M.Policy) : I → ℝ := Classical.choose (M.evaluation p).exists

theorem value_eq (p : M.Policy) (i : I) :
    M.value p i = M.reward (p.val i) + M.disc (p.val i) * M.value p (M.dst (p.val i)) :=
  Classical.choose_spec (M.evaluation p).exists i

def score (p : M.Policy) (a : A) : ℝ :=
  M.reward a + M.disc a * M.value p (M.dst a) - M.value p (M.src a)

theorem current_zero (p : M.Policy) (i : I) : M.score p (p.val i) = 0 := by
  rw [score, p.property i]
  exact sub_eq_zero.mpr (M.value_eq p i).symm

variable [Fintype A]

/-- A best alternative at every state, keeping the current action when it is best. -/
theorem best_exists (p : M.Policy) :
    ∃ b : M.Policy, (∀ a, M.score p a ≤ M.score p (b.val (M.src a))) ∧
      (∀ i, b.val i ≠ p.val i → 0 < M.score p (b.val i)) := by
  have localBest (i : I) : ∃ a, M.src a = i ∧
      (∀ u, M.src u = i → M.score p u ≤ M.score p a) ∧ (a ≠ p.val i → 0 < M.score p a) := by
    let s := Finset.univ.filter (fun a => M.src a = i)
    have mem (u : A) (hu : M.src u = i) : u ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s (M.score p)
      ⟨p.val i, mem _ (p.property i)⟩
    by_cases h : 0 < M.score p a
    · exact ⟨a, (Finset.mem_filter.mp ha).2, fun u hu => hmax u (mem u hu), fun _ => h⟩
    · refine ⟨p.val i, p.property i, ?_, fun hne => (hne rfl).elim⟩
      intro u hu
      rw [M.current_zero]
      exact (hmax u (mem u hu)).trans (le_of_not_gt h)
  choose f hf hmax hnew using localBest
  exact ⟨⟨f, hf⟩, fun a => hmax (M.src a) a rfl, hnew⟩

def best (p : M.Policy) : M.Policy := Classical.choose (M.best_exists p)

theorem best_spec (p : M.Policy) :
    (∀ a, M.score p a ≤ M.score p ((M.best p).val (M.src a))) ∧
      (∀ i, (M.best p).val i ≠ p.val i → 0 < M.score p ((M.best p).val i)) :=
  Classical.choose_spec (M.best_exists p)

end Model
end GateCycle

namespace GateCycle.Model
open scoped Classical
variable {I A : Type} (M : Model I A) [Fintype I] [Fintype A] [Nonempty I]

theorem winner_exists (p : M.Policy) : ∃ a, ∀ b, M.score p b ≤ M.score p a := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a, _, h⟩ := Finset.exists_max_image Finset.univ (M.score p)
    ⟨p.val i, Finset.mem_univ _⟩
  exact ⟨a, fun b => h b (Finset.mem_univ b)⟩

def winner (p : M.Policy) : A := Classical.choose (M.winner_exists p)
def maximum (p : M.Policy) : ℝ := M.score p (M.winner p)

theorem maximum_spec (p : M.Policy) (a : A) : M.score p a ≤ M.maximum p :=
  Classical.choose_spec (M.winner_exists p) a

/-- The actual periodic states, computed from the directed policy. -/
def periodic (p : M.Policy) : Finset I :=
  Finset.univ.filter fun i => ∃ m : ℕ, 0 < m ∧ (fun j => M.dst (p.val j))^[m] i = i

def singleton (p : M.Policy) : M.Policy :=
  ⟨fun i => if i = M.src (M.winner p) then M.winner p else p.val i, by
    intro i
    dsimp only
    split
    · exact Eq.symm ‹_›
    · exact p.property i⟩

variable [DecidableEq A]

def approved (θ : ℝ) (p : M.Policy) : Prop :=
  (∃ i ∈ M.periodic (M.best p), (M.best p).val i ≠ p.val i) →
    θ * M.maximum p ≤ ∑ a ∈ (M.periodic (M.best p)).image (M.best p).val, M.score p a

def step (θ : ℝ) (p : M.Policy) : M.Policy :=
  if 0 < M.maximum p then
    if M.approved θ p then M.best p else M.singleton p
  else p

def chain (θ : ℝ) (p : M.Policy) (t : ℕ) : M.Policy := (M.step θ)^[t] p

theorem chain_succ (θ : ℝ) (p : M.Policy) (t : ℕ) :
    M.chain θ p (t+1) = M.step θ (M.chain θ p t) :=
  Function.iterate_succ_apply' (M.step θ) t p

def run (θ : ℝ) (p : M.Policy) : Run I A where
  policy t := (M.chain θ p t).val
  core t := M.periodic (M.chain θ p t)
  x := {
    src := M.src
    dst := M.dst
    disc := M.disc
    reward := M.reward
    value := fun t => M.value (M.chain θ p t)
    delta := fun t => M.maximum (M.chain θ p t)
    cycles := fun t => (M.periodic (M.chain θ p (t+1))).image (M.chain θ p (t+1)).val
  }

/-- Existence of an execution from any feasible initial policy. The upper
bound on all executions does not depend on the choices made here. -/
theorem run_valid (θ : ℝ) (p : M.Policy) : (M.run θ p).Execution θ := by
  refine ⟨M.discount, fun t => (M.chain θ p t).property, fun t => M.current_zero (M.chain θ p t),
    fun _ => rfl, fun _ => rfl, fun t => M.maximum_spec (M.chain θ p t),
    fun t => ⟨M.winner (M.chain θ p t), rfl⟩, ?_⟩
  intro t hpos
  let z := M.chain θ p t
  change 0 < M.maximum z at hpos
  refine ⟨(M.best z).val, ⟨(M.best z).property, (M.best_spec z).1, (M.best_spec z).2⟩, ?_, ?_⟩
  · intro hg
    change M.approved θ z at hg
    change (M.chain θ p (t+1)).val = (M.best z).val
    rw [M.chain_succ]
    change (M.step θ z).val = _
    rw [step, ite_eq_left hpos, ite_eq_left hg]
  · intro hn
    change ¬ M.approved θ z at hn
    have hs : M.chain θ p (t+1) = M.singleton z := by
      rw [M.chain_succ]
      change M.step θ z = _
      rw [step, ite_eq_left hpos, ite_eq_right hn]
    refine ⟨M.src (M.winner z), ?_, ?_⟩
    · change M.score z ((M.chain θ p (t+1)).val _) = M.maximum z
      rw [hs]
      simp [singleton, maximum]
    · intro j hj
      change (M.chain θ p (t+1)).val j = z.val j
      rw [hs]
      simp only [singleton, ite_eq_right hj]

theorem stopped_fixed (θ : ℝ) (p : M.Policy) {t : ℕ} (hs : (M.run θ p).stopped t) :
    ∀ u ≥ t, M.chain θ p u = M.chain θ p t := by
  have hle : M.maximum (M.chain θ p t) ≤ 0 := hs (M.winner _)
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u _ ih =>
    rw [M.chain_succ, ih]
    exact ite_eq_right (not_lt.mpr hle)

/-- A concrete execution, with an integral event bound given by a ceiling. -/
theorem optimize (p : M.Policy) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    let K := ⌈((Fintype.card A : ℝ) + 1) *
      ((Fintype.card I : ℝ)^2 * (2 + Real.log (Fintype.card I))) / θ⌉₊
    ∃ t ≤ K + (K+1) * ((Fintype.card I - 1) * Fintype.card I * Fintype.card A),
      (M.run θ p).stopped t ∧
      (∀ q : M.Policy, ∀ i, M.value q i ≤ M.value (M.chain θ p t) i) ∧
      ∀ u ≥ t, M.chain θ p u = M.chain θ p t := by
  intro K
  obtain ⟨t, ht, hs, hd⟩ := Run.reaches_optimum_fast (M.run_valid θ p) hθ hθ'
    (M := K) (Nat.le_ceil _)
  exact ⟨t, ht, hs, fun q => hd q.val (M.value q) q.property (M.value_eq q), M.stopped_fixed θ p hs⟩

end GateCycle.Model

end

#print axioms GateCycle.Model
#print axioms GateCycle.Model.Policy
#print axioms GateCycle.Model.residual
#print axioms GateCycle.Model.residual_order
#print axioms GateCycle.Model.residual_injective
#print axioms GateCycle.Model.evaluation
#print axioms GateCycle.Model.value
#print axioms GateCycle.Model.value_eq
#print axioms GateCycle.Model.score
#print axioms GateCycle.Model.current_zero
#print axioms GateCycle.Model.best_exists
#print axioms GateCycle.Model.best
#print axioms GateCycle.Model.best_spec
#print axioms GateCycle.Model.winner_exists
#print axioms GateCycle.Model.winner
#print axioms GateCycle.Model.maximum
#print axioms GateCycle.Model.maximum_spec
#print axioms GateCycle.Model.periodic
#print axioms GateCycle.Model.singleton
#print axioms GateCycle.Model.approved
#print axioms GateCycle.Model.step
#print axioms GateCycle.Model.chain
#print axioms GateCycle.Model.chain_succ
#print axioms GateCycle.Model.run
#print axioms GateCycle.Model.run_valid
#print axioms GateCycle.Model.stopped_fixed
#print axioms GateCycle.Model.optimize
