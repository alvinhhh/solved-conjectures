import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Finite differences of the reciprocal and a harmonic sum. -/
namespace Cluster
noncomputable section

def H : ℕ → ℝ
  | 0 => 0
  | n + 1 => H n + (n + 1 : ℝ)⁻¹

/-- Summed probability of avoiding a set of mass x while hitting
each of n disjoint blocks of mass b. -/
def delay (x b : ℝ) : ℕ → ℝ
  | 0 => x⁻¹
  | n + 1 => delay x b n * ((n + 1 : ℝ) * b) / (x + (n + 1 : ℝ) * b)

theorem delay_pos {x b : ℝ} (hx : 0 < x) (hb : 0 < b) (n : ℕ) :
    0 < delay x b n := by
  induction n with
  | zero => rw [delay]; positivity
  | succ n ih => rw [delay]; positivity

theorem delay_shift {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (n : ℕ) :
    delay (x+b) b n * (x + (n + 1 : ℝ)*b) = delay x b n * x := by
  induction n with
  | zero =>
    rw [delay, delay]
    simp only [Nat.cast_zero, zero_add, one_mul]
    rw [inv_mul_cancel₀ (by positivity), inv_mul_cancel₀ hx.ne']
  | succ n ih =>
    rw [delay, delay, Nat.cast_succ]
    rw [show x + ((n:ℝ) + 1 + 1)*b = x + b + ((n:ℝ) + 1)*b by ring]
    rw [div_mul_cancel₀ _ (by positivity)]
    have he := congrArg (fun z : ℝ => z * (((n:ℝ) + 1)*b)) ih
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linarith only [he]

theorem delay_sub {x b : ℝ} (hx : 0 < x) (hb : 0 ≤ b) (n : ℕ) :
    delay x b n - delay (x+b) b n = delay x b (n+1) := by
  rw [delay, eq_div_iff (by positivity)]
  linarith only [delay_shift hx hb n]

theorem delay_self {b : ℝ} (hb : 0 < b) (n : ℕ) :
    delay b b n = (n + 1 : ℝ)⁻¹ / b := by
  induction n with
  | zero => simp [delay]
  | succ n ih =>
    rw [delay, ih, Nat.cast_succ]
    field_simp
    ring

theorem delay_scale {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (n : ℕ) :
    delay (b*x) b n = delay x 1 n / b := by
  induction n with
  | zero =>
    rw [delay, delay]
    field_simp
  | succ n ih =>
    rw [delay, ih, delay]
    field_simp

theorem H_inc (n : ℕ) : H n ≤ H (n+1) := by
  rw [H]
  exact le_add_of_nonneg_right (by positivity)

theorem H_two_le {n : ℕ} (h : 2 ≤ n) : (3:ℝ)/2 ≤ H n := by
  induction n, h using Nat.le_induction with
  | base => norm_num [H]
  | succ n _ ih => exact le_trans ih (H_inc _)

end
end Cluster

/-! Independent draws on a finite alphabet, tracking the set of unobserved labels. -/
namespace Cluster
noncomputable section
open Finset
open scoped ENNReal

abbrev Reward (X : Type) := Finset X → ℝ

variable {X : Type} [Fintype X] [DecidableEq X]

def Valid (p : X → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def run (p : X → ℝ) : ℕ → Reward X → Reward X
  | 0, f => f
  | n + 1, f => fun R => ∑ i, p i * run p n f (R.erase i)

def score (p : X → ℝ) (f : Reward X) (n : ℕ) := run p n f univ

def Cost (p : X → ℝ) (f : Reward X) (a : ℝ) := HasSum (score p f) a

def total (p : X → ℝ) (f : Reward X) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (score p f n)

theorem run_add (p : X → ℝ) (f g : Reward X) (n : ℕ) (R : Finset X) :
    run p n (f+g) R = run p n f R + run p n g R := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih => simp only [run, ih, mul_add, sum_add_distrib]

theorem run_sub (p : X → ℝ) (f g : Reward X) (n : ℕ) (R : Finset X) :
    run p n (f-g) R = run p n f R - run p n g R := by
  induction n generalizing R with
  | zero => rfl
  | succ n ih => simp only [run, ih, mul_sub, sum_sub_distrib]

theorem run_mono {p : X → ℝ} (hp : Valid p) {f g : Reward X} (h : ∀ R, f R ≤ g R)
    (n : ℕ) (R : Finset X) : run p n f R ≤ run p n g R := by
  induction n generalizing R with
  | zero => exact h _
  | succ n ih =>
    rw [run, run]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _) (hp.1 i)

theorem run_nonneg {p : X → ℝ} (hp : Valid p) {f : Reward X} (hf : ∀ R, 0 ≤ f R)
    (n : ℕ) (R : Finset X) : 0 ≤ run p n f R := by
  induction n generalizing R with
  | zero => exact hf _
  | succ n ih =>
    rw [run]
    exact sum_nonneg fun i _ => mul_nonneg (hp.1 i) (ih _)

namespace Cost

variable {p : X → ℝ} {f g : Reward X} {a b : ℝ}

theorem add (ha : Cost p f a) (hb : Cost p g b) : Cost p (f+g) (a+b) := by
  unfold Cost score at *
  rw [show (fun n => run p n (f+g) univ) =
    fun n => run p n f univ + run p n g univ from funext fun n => run_add p f g n _]
  exact HasSum.add ha hb

theorem sub (ha : Cost p f a) (hb : Cost p g b) : Cost p (f-g) (a-b) := by
  unfold Cost score at *
  rw [show (fun n => run p n (f-g) univ) =
    fun n => run p n f univ - run p n g univ from funext fun n => run_sub p f g n _]
  exact HasSum.sub ha hb

theorem zero (p : X → ℝ) : Cost p 0 0 := by
  have hz (n : ℕ) (R : Finset X) : run p n 0 R = 0 := by
    induction n generalizing R with
    | zero => rfl
    | succ n ih => simp [run, ih]
  rw [Cost, show score p 0 = fun _ : ℕ => (0:ℝ) from funext fun n => hz n univ]
  exact hasSum_zero

theorem sum {ι : Type} (s : Finset ι) (f : ι → Reward X) (a : ι → ℝ)
    (h : ∀ i ∈ s, Cost p (f i) (a i)) : Cost p (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero p
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem total_eq (ha : Cost p f a) (hp : Valid p) (hf : ∀ R, 0 ≤ f R) :
    total p f = ENNReal.ofReal a := by
  unfold Cost at ha
  rw [total, ← ENNReal.ofReal_tsum_of_nonneg (f := score p f)
    (fun n => run_nonneg hp hf n univ) ha.summable, ha.tsum_eq]

theorem lower (ha : Cost p f a) (hp : Valid p) (hg : ∀ R, 0 ≤ g R) (h : ∀ R, f R ≤ g R) :
    ENNReal.ofReal a ≤ total p g := by
  unfold Cost HasSum at ha
  apply le_of_tendsto (ENNReal.tendsto_ofReal ha)
  refine Filter.Eventually.of_forall fun s => ?_
  change ENNReal.ofReal (∑ n ∈ s, score p f n) ≤ _
  calc
    _ ≤ ENNReal.ofReal (∑ n ∈ s, score p g n) :=
      ENNReal.ofReal_le_ofReal (sum_le_sum fun n _ => run_mono hp h n univ)
    _ = ∑ n ∈ s, ENNReal.ofReal (score p g n) :=
      ENNReal.ofReal_sum_of_nonneg fun n _ => run_nonneg hp hg n univ
    _ ≤ total p g := ENNReal.sum_le_tsum s

theorem upper (ha : Cost p f a) (hp : Valid p) (hg : ∀ R, 0 ≤ g R) (h : ∀ R, g R ≤ f R) :
    total p g ≤ ENNReal.ofReal a := by
  rw [← ha.total_eq hp (fun R => le_trans (hg R) (h R))]
  exact ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (run_mono hp h n univ)

end Cost

variable {p : X → ℝ}

def avoid (F : Finset X) : Reward X := fun R => if F ⊆ R then 1 else 0

omit [Fintype X] in
theorem avoid_erase (F R : Finset X) (i : X) :
    avoid F (R.erase i) = if i ∈ F then 0 else avoid F R := by
  by_cases hi : i ∈ F
  · have h : ¬ F ⊆ R.erase i := fun h => notMem_erase i R (h hi)
    simp [avoid, hi, h]
  · have h : F ⊆ R.erase i ↔ F ⊆ R :=
      ⟨fun sub => sub.trans (erase_subset _ _), fun sub j hj =>
        mem_erase.mpr ⟨fun e => hi (e ▸ hj), sub hj⟩⟩
    simp [avoid, hi, h]

theorem avoid_run (hp : Valid p) (F : Finset X) (n : ℕ) (R : Finset X) :
    run p n (avoid F) R = (1 - ∑ i ∈ F, p i)^n * avoid F R := by
  induction n generalizing R with
  | zero => simp [run]
  | succ n ih =>
    simp only [run]
    have hsum : (∑ i ∈ univ \ F, p i) = 1 - ∑ i ∈ F, p i :=
      eq_sub_of_add_eq ((sum_sdiff (subset_univ F)).trans hp.2)
    rw [← sum_sdiff (f := fun i => p i * run p n (avoid F) (R.erase i)) (subset_univ F)]
    have hz : ∑ i ∈ F, p i * run p n (avoid F) (R.erase i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [ih, avoid_erase, ite_eq_left hi, mul_zero, mul_zero]
    rw [hz, add_zero]
    calc
      _ = ∑ i ∈ univ \ F, p i * ((1 - ∑ j ∈ F, p j)^n * avoid F R) := by
        refine sum_congr rfl fun i hi => ?_
        rw [ih, avoid_erase, ite_eq_right (mem_sdiff.mp hi).2]
      _ = _ := by rw [← sum_mul, hsum, pow_succ]; ring

theorem avoid_score (hp : Valid p) (F : Finset X) (n : ℕ) :
    score p (avoid F) n = (1 - ∑ i ∈ F, p i)^n := by
  rw [score, avoid_run hp]
  simp [avoid]

theorem avoid_cost (hp : Valid p) (F : Finset X) (h : 0 < ∑ i ∈ F, p i) :
    Cost p (avoid F) (∑ i ∈ F, p i)⁻¹ := by
  have hle : ∑ i ∈ F, p i ≤ 1 := by
    rw [← hp.2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp.1 i)
  rw [Cost, show score p (avoid F) = fun n => (1 - ∑ i ∈ F, p i)^n from funext (avoid_score hp F)]
  simpa only [sub_sub_cancel] using hasSum_geometric_of_lt_one (sub_nonneg.mpr hle)
    (sub_lt_self (1:ℝ) h)

theorem avoid_infinite (hp : Valid p) (F : Finset X) (h : ∑ i ∈ F, p i = 0) :
    total p (avoid F) = ∞ := by
  simp only [total, avoid_score hp, h, sub_zero, one_pow, ENNReal.ofReal_one]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

end
end Cluster

/-! Hitting a family of disjoint equal-mass blocks before a fixed forbidden set. -/
namespace Cluster
noncomputable section
open Finset

variable {X I : Type} [DecidableEq X] [DecidableEq I]

def gate (F : Finset X) (D : I → Finset X) (s : Finset I) : Reward X := fun R =>
  if F ⊆ R ∧ ∀ i ∈ s, ¬ D i ⊆ R then 1 else 0

def miss (D : I → Finset X) (s : Finset I) : Reward X := fun R =>
  if ∃ i ∈ s, D i ⊆ R then 1 else 0

omit [DecidableEq I] in
theorem gate_empty (F : Finset X) (D : I → Finset X) : gate F D ∅ = avoid F := by
  funext R
  simp [gate, avoid]

theorem gate_insert (F : Finset X) (D : I → Finset X) (s : Finset I) (i : I) :
    gate F D (insert i s) = gate F D s - gate (F ∪ D i) D s := by
  funext R
  by_cases h : D i ⊆ R <;> simp [gate, h, union_subset_iff]

theorem miss_insert (D : I → Finset X) (s : Finset I) (i : I) :
    miss D (insert i s) = miss D s + gate (D i) D s := by
  funext R
  by_cases h : ∃ j ∈ s, D j ⊆ R
  · have hn : ¬ ∀ j ∈ s, ¬ D j ⊆ R := by
      obtain ⟨j,hj,hd⟩ := h
      exact fun h' => h' j hj hd
    simp [miss, gate, h, hn]
  · have hn : ∀ j ∈ s, ¬ D j ⊆ R := fun j hj hd => h ⟨j,hj,hd⟩
    simp [miss, gate, h]
    by_cases hd : D i ⊆ R
    · exact (ite_eq_left hd).trans (ite_eq_left (And.intro hd hn)).symm
    · exact (ite_eq_right hd).trans (ite_eq_right (fun h' => hd h'.1)).symm

omit [DecidableEq I] in
theorem gate_nonneg (F : Finset X) (D : I → Finset X) (s : Finset I) (R : Finset X) :
    0 ≤ gate F D s R := by
  unfold gate
  split <;> norm_num

variable [Fintype X] {p : X → ℝ} {D : I → Finset X} {b : ℝ}

theorem gate_cost (hp : Valid p) (hb : 0 ≤ b) (s : Finset I)
    (hm : ∀ i ∈ s, ∑ a ∈ D i, p a = b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j))
    (F : Finset X) (hf : 0 < ∑ a ∈ F, p a)
    (ho : ∀ i ∈ s, Disjoint F (D i)) :
    Cost p (gate F D s) (delay (∑ a ∈ F, p a) b s.card) := by
  induction s using Finset.induction_on generalizing F with
  | empty =>
    rw [gate_empty, card_empty, delay]
    exact avoid_cost hp F hf
  | @insert i s hi ih =>
    have hm' : ∀ j ∈ s, ∑ a ∈ D j, p a = b := fun j hj => hm j (mem_insert_of_mem hj)
    have hd' : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → Disjoint (D j) (D l) :=
      fun j hj l hl => hd j (mem_insert_of_mem hj) l (mem_insert_of_mem hl)
    have ho' : ∀ j ∈ s, Disjoint F (D j) := fun j hj => ho j (mem_insert_of_mem hj)
    have he : ∑ a ∈ F ∪ D i, p a = (∑ a ∈ F, p a) + b := by
      rw [sum_union (ho i (mem_insert_self i s)), hm i (mem_insert_self i s)]
    have hu : 0 < ∑ a ∈ F ∪ D i, p a := he.symm ▸ add_pos_of_pos_of_nonneg hf hb
    have h' := ih hm' hd' (F ∪ D i) hu (fun j hj =>
      disjoint_union_left.mpr ⟨ho' j hj, hd i (mem_insert_self i s) j (mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj))⟩)
    rw [he] at h'
    rw [gate_insert, card_insert_of_notMem hi, ← delay_sub hf hb]
    exact (ih hm' hd' F hf ho').sub h'

theorem miss_cost (hp : Valid p) (hb : 0 < b) (s : Finset I)
    (hm : ∀ i ∈ s, ∑ a ∈ D i, p a = b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j)) :
    Cost p (miss D s) (H s.card / b) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show miss D ∅ = 0 by funext R; simp [miss], card_empty, H, zero_div]
    exact Cost.zero p
  | @insert i s hi ih =>
    have hm' : ∀ j ∈ s, ∑ a ∈ D j, p a = b := fun j hj => hm j (mem_insert_of_mem hj)
    have hd' : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → Disjoint (D j) (D l) :=
      fun j hj l hl => hd j (mem_insert_of_mem hj) l (mem_insert_of_mem hl)
    have he := hm i (mem_insert_self i s)
    have hgate := gate_cost hp hb.le s hm' hd' (D i) (he.symm ▸ hb)
      (fun j hj => hd i (mem_insert_self i s) j (mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj)))
    rw [he, delay_self hb] at hgate
    rw [miss_insert, card_insert_of_notMem hi, H, add_div]
    exact (ih hm' hd').add hgate

end
end Cluster
