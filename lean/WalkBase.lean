import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace ElephantWalk

structure Param where
  a : ℝ
  lower : 1 / 2 < a
  upper : a < 1

def Param.p (q : Param) : unitInterval := ⟨(1+q.a)/2, by
  constructor <;> linarith [q.lower, q.upper]⟩

abbrev Draw (n : ℕ) := Fin (n+1) × Bool
abbrev Path := (n : ℕ) → Draw n
def parentLaw (n : ℕ) : Measure (Fin (n+1)) := Measure.uniformOfFinset Finset.univ
instance (n : ℕ) : IsProbabilityMeasure (parentLaw n) := by
  constructor
  simp [parentLaw, Measure.uniformOfFinset_apply]
  exact ENNReal.div_self (by simp) (by finiteness)
def drawLaw (q : Param) (n : ℕ) : Measure (Draw n) :=
  (parentLaw n).prod (bernoulliMeasure true false q.p)
instance (q : Param) (n : ℕ) : IsProbabilityMeasure (drawLaw q n) := by
  unfold drawLaw
  infer_instance
def law (q : Param) : Measure Path := Measure.infinitePi (drawLaw q)
instance (q : Param) : IsProbabilityMeasure (law q) := by unfold law; infer_instance
def sign (b : Bool) : ℝ := if b then 1 else -1

def step (ω : Path) : ℕ → ℝ
  | 0 => 1
  | n+1 => sign (ω n).2 * step ω (ω n).1.val
termination_by n => n
decreasing_by exact (ω n).1.isLt

def pos (n : ℕ) (ω : Path) := ∑ i ∈ Finset.range (n+1), step ω i

theorem pos_succ (n : ℕ) (ω : Path) :
    pos (n+1) ω = pos n ω + sign (ω n).2 * step ω (ω n).1.val := by
  rw [pos, Finset.sum_range_succ, step]; rfl

theorem step_pm (ω : Path) (i : ℕ) : step ω i = 1 ∨ step ω i = -1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [step]
    | succ n =>
      rw [step]; rcases ih _ (ω n).1.isLt with h | h <;> rw [h] <;>
        cases e : (ω n).2 <;> simp [sign]

abbrev Hist (n : ℕ) := (i : ↥(Finset.range n)) → Draw i.val
def hist (n : ℕ) (ω : Path) : Hist n := fun i => ω i.val
def past (n : ℕ) (x : Hist n) : Path :=
  fun i => if h : i ∈ Finset.range n then x ⟨i,h⟩ else (0,true)

@[fun_prop] theorem hist_meas (n : ℕ) : Measurable (hist n) :=
  Measurable.of_eval fun _i => measurable_pi_apply _

theorem step_past (ω : Path) (n i : ℕ) (hi : i ≤ n) :
    step (past n (hist n ω)) i = step ω i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [step]
    | succ k =>
      have h : past n (hist n ω) k = ω k := by
        simp [past, hist, Finset.mem_range.mpr (show k < n by omega)]
      rw [step, step, h, ih _ (ω k).1.isLt (Nat.le_trans (Nat.le_of_lt (ω k).1.isLt) hi)]

theorem pos_past (n : ℕ) (ω : Path) : pos n (past n (hist n ω)) = pos n ω :=
  Finset.sum_congr rfl fun i hi => step_past ω n i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

@[fun_prop] theorem pos_meas (n : ℕ) : Measurable (pos n) := by
  rw [show pos n = (pos n ∘ past n) ∘ hist n from funext fun ω => (pos_past n ω).symm]
  exact (measurable_of_countable _).comp (hist_meas n)

theorem int_pos (q : Param) (n : ℕ) (f : ℝ → ℝ) :
    Integrable (fun ω => f (pos n ω)) (law q) := by
  have h : Integrable (fun x => f (pos n (past n x))) ((law q).map (hist n)) :=
    Integrable.of_finite
  simpa only [Function.comp_def, pos_past] using h.comp_measurable (hist_meas n)

theorem draws_indep (q : Param) : iIndepFun (fun n (ω : Path) => ω n) (law q) :=
  iIndepFun_infinitePi (X := fun n (z : Draw n) => z) (by fun_prop)

theorem fresh (q : Param) (n : ℕ) :
    IndepFun (hist n) (fun ω : Path => ω n) (law q) := by
  have h := (draws_indep q).indepFun_finset (Finset.range n) {n} (by simp)
    (fun i => measurable_pi_apply i)
  exact h.comp measurable_id (measurable_pi_apply (⟨n,by simp⟩ : ↥({n} : Finset ℕ)))

theorem fresh_integral (q : Param) (n : ℕ) (f : Hist n → Draw n → ℝ) :
    (∫ ω, f (hist n ω) (ω n) ∂law q) =
      ∫ ω, (∫ z, f (hist n ω) z ∂drawLaw q n) ∂law q := by
  have h := (fresh q n).map_prod_eq_prod_map_map (hist_meas n).aemeasurable
    (measurable_pi_apply n).aemeasurable
  have he : (law q).map (fun ω => ω n) = drawLaw q n :=
    (measurePreserving_eval_infinitePi (drawLaw q) n).map_eq
  rw [he] at h
  have hm : Measurable (fun ω : Path => (hist n ω, ω n)) := by fun_prop
  have hf : Measurable (Function.uncurry f) := measurable_of_countable _
  change (∫ ω, Function.uncurry f (hist n ω, ω n) ∂law q) = _
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, h,
    integral_prod _ (Integrable.of_finite), integral_map (hist_meas n).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rfl
end ElephantWalk
