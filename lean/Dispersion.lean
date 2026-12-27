import Init.Data.List.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A rigidity theorem for the dispersive order. The class of probability laws
is represented through the inverse-CDF equivalence on open unit ranks. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace DispRigidity

variable {α : Type*}

/-- The quantile is the lower generalized inverse on ranks strictly between 0 and 1. -/
structure Family (α : Type*) where
  F : α → ℝ → ℝ
  Q : α → ℝ → ℝ
  inverse : ∀ (f : α) {u : ℝ}, 0 < u → u < 1 → ∀ x : ℝ, Q f u ≤ x ↔ u ≤ F f x

variable (D : Family α)

def nested (f g : α) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → (∃ x, D.F f x = r) → ∃ y, D.F g y = r

def dispersive (f g : α) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v → v < 1 → D.Q f v - D.Q f u ≤ D.Q g v - D.Q g u

/-- Arbitrarily small positive perturbations in the direction of another quantile. -/
def closed : Prop :=
  ∀ f g : α, ∀ η : ℝ, 0 < η →
    ∃ (ε : ℝ) (h : α), 0 < ε ∧ ε < η ∧
      ∀ u : ℝ, 0 < u → u < 1 → D.Q h u = D.Q g u + ε * D.Q f u

theorem quantile_mono (f : α) {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    D.Q f u ≤ D.Q f v :=
  (D.inverse f hu (huv.trans hv) _).mpr
    (huv.le.trans ((D.inverse f (hu.trans huv) hv _).mp le_rfl))

/-- This uses the attained range of the cdf, with no closure of that range. -/
theorem cut (f : α) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∃ x, D.F f x = r) ↔ ∀ v : ℝ, r < v → v < 1 → D.Q f r < D.Q f v := by
  constructor
  · rintro ⟨x,hx⟩ v hrv hv
    have hq := (D.inverse f hr hr' x).mpr hx.ge
    exact lt_of_le_of_lt hq (lt_of_not_ge fun h =>
      hrv.not_ge (((D.inverse f (hr.trans hrv) hv x).mp h).trans_eq hx))
  · intro h
    refine ⟨D.Q f r, le_antisymm ?_ ((D.inverse f hr hr' _).mp le_rfl)⟩
    by_contra! hF
    obtain ⟨v,hrv,hv⟩ := exists_between (lt_min hF hr')
    have hv' := lt_of_lt_of_le hv (min_le_right _ _)
    exact (h v hrv hv').not_ge ((D.inverse f (hr.trans hrv) hv' _).mpr
      (hv.le.trans (min_le_left _ _)))

theorem nested_of_dispersive {f g : α} (h : dispersive D f g) : nested D f g := by
  intro r hr hr' hx
  apply (cut D g hr hr').mpr
  intro v hrv hv
  linarith only [h r v hr hrv hv, (cut D f hr hr').mp hx v hrv hv]

/-- On any class closed under the indicated perturbations, the classical
dispersive order is the only transitive relation agreeing on nested ranges. -/
theorem unique (hclosed : closed D) (R : α → α → Prop)
    (htrans : ∀ f g h : α, R f g → R g h → R f h)
    (hag : ∀ f g : α, nested D f g → (R f g ↔ dispersive D f g))
    (f g : α) : R f g ↔ dispersive D f g := by
  refine ⟨?_, fun h => (hag _ _ (nested_of_dispersive D h)).mpr h⟩
  intro hfg u v hu huv hv
  by_contra! hlt
  have hpos : 0 < D.Q f v - D.Q f u :=
    lt_of_le_of_lt (sub_nonneg.mpr (quantile_mono D g hu huv hv)) hlt
  have hd := div_pos (sub_pos.mpr hlt) hpos
  obtain ⟨ε,h,hε,hsmall,he⟩ := hclosed f g _ hd
  have hgh : dispersive D g h := by
    intro x y hx hxy hy
    rw [he y (hx.trans hxy) hy, he x hx (hxy.trans hy)]
    linarith only [mul_le_mul_of_nonneg_left (quantile_mono D f hx hxy hy) hε.le]
  have hfh : nested D f h := by
    intro r hr hr' hx
    apply (cut D h hr hr').mpr
    intro t hrt ht
    rw [he t (hr.trans hrt) ht, he r hr hr']
    exact add_lt_add_of_le_of_lt (quantile_mono D g hr hrt ht)
      (mul_lt_mul_of_pos_left ((cut D f hr hr').mp hx t hrt ht) hε)
  have hh := (hag f h hfh).mp
    (htrans f g h hfg ((hag g h (nested_of_dispersive D hgh)).mpr hgh)) u v hu huv hv
  rw [he v (hu.trans huv) hv, he u hu (huv.trans hv)] at hh
  linarith only [hh, (lt_div_iff₀ hpos).mp hsmall]

#print axioms quantile_mono
#print axioms cut
#print axioms nested_of_dispersive
#print axioms unique
end DispRigidity
end


/-! An obstruction to dispersion comparisons on unbounded lattice supports. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section
namespace DispTail

/-- Inclusive tail intervals share an open subinterval. -/
def overlap (S T : ℕ → ℝ) (i j : ℕ) : Prop :=
  S (i+1) < T j ∧ T (j+1) < S i

/-- A matching cut, oriented so shared endpoints go to the correct atom. -/
theorem locate {T : ℕ → ℝ} (ht : Antitone T) {i : ℕ} {s : ℝ} (hi : s ≤ T i)
    (hsmall : ∃ k, T k < s) : ∃ j, i ≤ j ∧ s ≤ T j ∧ T (j+1) < s := by
  classical
  let k := Nat.find hsmall
  have h : T k < s := Nat.find_spec hsmall
  have hik : i < k := lt_of_not_ge fun hki => h.not_ge (hi.trans (ht hki))
  refine ⟨k-1, by omega, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hsmall (show k-1 < k by omega))
  · rwa [Nat.sub_add_cancel (show 1 ≤ k by omega)]

/-- If the target mass is at most the source mass then the next matching
index must increase. The two-step tail bound forces an increase of one. -/
theorem step {S T : ℕ → ℝ} (ht : Antitone T) {i j k : ℕ}
    (hp : 0 < S i) (hp' : 0 < S (i+1))
    (h₁ : S i ≤ T j) (h₂ : T (j+1) < S i)
    (h₃ : S (i+1) ≤ T k) (h₄ : T (k+1) < S (i+1))
    (hcomp : T j - T (j+1) ≤ S i - S (i+1))
    (hskip : 2 * T (j+2) * S i < T j * S (i+1)) :
    k = j+1 := by
  have hl : j < k := by
    by_contra! hk
    have hle := ht (Nat.succ_le_succ hk)
    linarith only [hle,h₁,h₄,hcomp]
  have hu : k < j+2 := by
    by_contra! hk
    have hlo := mul_le_mul_of_nonneg_right (h₃.trans (ht hk)) hp.le
    have hhi := mul_le_mul_of_nonneg_right
      (show T j ≤ 2 * S i by linarith only [h₂,hcomp,hp']) hp'.le
    linarith only [hlo,hhi,hskip]
  omega

/-- No eventual comparison if two target tail steps are sufficiently small
and every fixed translate of the target tail eventually exceeds twice the source. -/
theorem obstruction (S T : ℕ → ℝ) (N : ℕ)
    (hs : StrictAnti S) (ht : StrictAnti T) (hp : ∀ i, 0 < S i)
    (hsmall : ∀ x : ℝ, 0 < x → ∃ k, T k < x)
    (hdom : ∀ i, N ≤ i → S i ≤ T i)
    (hskip : ∀ i j : ℕ, N ≤ i → i ≤ j →
      2 * T (j+2) * S i < T j * S (i+1))
    (hshift : ∀ c : ℕ, ∃ i, N ≤ i ∧ 2 * S i < T (i+c)) :
    ∃ i j, N ≤ i ∧ i ≤ j ∧ overlap S T i j ∧
      S i - S (i+1) < T j - T (j+1) := by
  by_contra! hfail
  have hex : ∀ i : ℕ, ∃ j, N ≤ i → i ≤ j ∧ S i ≤ T j ∧ T (j+1) < S i := by
    intro i
    by_cases hi : N ≤ i
    · obtain ⟨j,hj⟩ := locate ht.antitone (hdom i hi) (hsmall _ (hp i))
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  let J := fun i => Classical.choose (hex i)
  have spec (i : ℕ) (hi : N ≤ i) :
      i ≤ J i ∧ S i ≤ T (J i) ∧ T (J i+1) < S i := Classical.choose_spec (hex i) hi
  have comp (i : ℕ) (hi : N ≤ i) : T (J i) - T (J i+1) ≤ S i - S (i+1) := by
    obtain ⟨hj,ha,hb⟩ := spec i hi
    exact hfail i (J i) hi hj ⟨lt_of_lt_of_le (hs (Nat.lt_succ_self i)) ha,hb⟩
  let c := J N - N
  have hJ (i : ℕ) (hi : N ≤ i) : J i = i+c := by
    induction i, hi using Nat.le_induction with
    | base => exact (Nat.add_sub_of_le (spec N le_rfl).1).symm
    | succ i hi ih =>
      obtain ⟨hj,ha,hb⟩ := spec i hi
      obtain ⟨_,hc,hd⟩ := spec (i+1) (Nat.le_succ_of_le hi)
      have he := step ht.antitone (hp i) (hp (i+1)) ha hb hc hd (comp i hi)
        (hskip i (J i) hi hj)
      rw [he,ih]
      omega
  obtain ⟨i,hi,hgt⟩ := hshift c
  rw [← hJ i hi] at hgt
  linarith only [hgt,(spec i hi).2.2,comp i hi,hp (i+1)]

#print axioms locate
#print axioms step
#print axioms obstruction
end DispTail
end


set_option warningAsError true
set_option autoImplicit false

namespace DispWitness

/-- Masses and ranks are numerators over the same positive denominator.
The first support point is zero. The gaps determine all later points. -/
def Legal (scale : Nat) (masses gaps : List Nat) : Prop :=
  0 < scale ∧ 2 ≤ masses.length ∧ masses.sum = scale ∧
  gaps.length + 1 = masses.length ∧
  masses.all (fun m => decide (0 < m)) = true ∧
  gaps.all (fun d => decide (0 < d)) = true

structure Law (scale : Nat) where
  masses : List Nat
  gaps : List Nat
  valid : Legal scale masses gaps

theorem legal_inputs {scale : Nat} (F : Law scale) :
    0 < scale ∧ 2 ≤ F.masses.length ∧ F.masses.sum = scale ∧
    F.gaps.length + 1 = F.masses.length ∧
    (∀ m ∈ F.masses, 0 < m) ∧ (∀ d ∈ F.gaps, 0 < d) := by
  have ⟨hs, hn, ht, hc, hm, hd⟩ := F.valid
  exact ⟨hs, hn, ht, hc,
    fun m h => of_decide_eq_true (List.all_eq_true.mp hm m h),
    fun d h => of_decide_eq_true (List.all_eq_true.mp hd d h)⟩

#print axioms legal_inputs

structure AtomInterval where
  lo : Nat
  hi : Nat

/-- Both readings use cumulative ranks for the open atom intervals. -/
def intervalsFrom (lo : Nat) : List Nat → List AtomInterval
  | [] => []
  | m :: ms => ⟨lo, lo + m⟩ :: intervalsFrom (lo + m) ms

def overlap (I J : AtomInterval) : Bool :=
  decide (I.lo < J.hi ∧ J.lo < I.hi)

def massTest {scale : Nat} (F G : Law scale) : Bool :=
  let js := intervalsFrom 0 G.masses
  (intervalsFrom 0 F.masses).all fun i =>
    js.all fun j => !(overlap i j) || decide (j.hi - j.lo ≤ i.hi - i.lo)

inductive Reading where
  | cumulative
  | literal

def advance (reading : Reading) (prev mass : Nat) : Nat :=
  match reading with
  | .cumulative => prev + mass
  | .literal => mass

structure Cut where
  prevLevel : Nat
  level : Nat
  nextLevel : Nat
  gap : Nat

/-- One entry per nonfinal atom. The last mass supplies the last upper
endpoint but carries no gap. Repeated literal levels retain multiplicity. -/
def cutsFrom (reading : Reading) (prev : Nat) : List Nat → List Nat → List Cut
  | m :: n :: ms, d :: ds =>
    let r := advance reading prev m
    ⟨prev, r, advance reading r n, d⟩ :: cutsFrom reading r (n :: ms) ds
  | _, _ => []

def cuts {scale : Nat} (reading : Reading) (F : Law scale) : List Cut :=
  cutsFrom reading 0 F.masses F.gaps

def gapSum (ys : List Cut) (accept : Nat → Bool) : Nat :=
  ys.foldr (fun y acc => if accept y.level then y.gap + acc else acc) 0

/-- The two windows are (prevLevel, level] and [level, nextLevel). -/
def gapSums (ys : List Cut) (x : Cut) : Nat × Nat :=
  (gapSum ys (fun s => decide (x.prevLevel < s ∧ s ≤ x.level)),
   gapSum ys (fun s => decide (x.level ≤ s ∧ s < x.nextLevel)))

def gapTest {scale : Nat} (reading : Reading) (F G : Law scale) : Bool :=
  let ys := cuts reading G
  (cuts reading F).all fun x =>
    let sums := gapSums ys x
    decide (x.gap ≤ sums.1 ∧ x.gap ≤ sums.2)

def Rel {scale : Nat} (reading : Reading) (F G : Law scale) : Prop :=
  massTest F G = true ∧ gapTest reading F G = true

/-- Both sums in support order, including the windows that fail. -/
def allSums {scale : Nat} (reading : Reading) (F G : Law scale) : List (Nat × Nat) :=
  (cuts reading F).map (gapSums (cuts reading G))

-- Proposition 2 with m = 3, in units of 1/84.
def uniform3 : Law 84 :=
  ⟨[28, 28, 28], [3, 3], by unfold Legal; decide⟩

def uniform4 : Law 84 :=
  ⟨[21, 21, 21, 21], [4, 4, 4], by unfold Legal; decide⟩

def uniform7 : Law 84 :=
  ⟨[12, 12, 12, 12, 12, 12, 12], [5, 5, 1, 1, 5, 5], by unfold Legal; decide⟩

theorem cumulative_sums :
    allSums .cumulative uniform3 uniform4 = [(4, 4), (4, 4)] ∧
    allSums .cumulative uniform4 uniform7 = [(5, 6), (6, 6), (6, 5)] ∧
    allSums .cumulative uniform3 uniform7 = [(10, 2), (2, 10)] ∧
    massTest uniform3 uniform7 = true := by
  decide +kernel

#print axioms cumulative_sums

theorem cumulative_failure :
    Rel .cumulative uniform3 uniform4 ∧ Rel .cumulative uniform4 uniform7 ∧
    ¬ Rel .cumulative uniform3 uniform7 := by
  unfold Rel
  decide +kernel

#print axioms cumulative_failure

theorem cumulative_not_transitive :
    ¬ (∀ F G H : Law 84, Rel .cumulative F G → Rel .cumulative G H → Rel .cumulative F H) :=
  fun h => cumulative_failure.2.2
    (h uniform3 uniform4 uniform7 cumulative_failure.1 cumulative_failure.2.1)

#print axioms cumulative_not_transitive

-- Individual masses in the gap sums, with initial lower endpoint zero.
def literalF : Law 100 :=
  ⟨[15, 20, 65], [1, 1], by unfold Legal; decide⟩

def literalG : Law 100 :=
  ⟨[10, 12, 16, 27, 35], [2, 2, 2, 2], by unfold Legal; decide⟩

def literalH : Law 100 :=
  ⟨[8, 5, 11, 14, 22, 5, 28, 7], [3, 3, 3, 3, 3, 3, 3], by unfold Legal; decide⟩

theorem literal_sums :
    allSums .literal literalF literalG = [(4, 2), (2, 2)] ∧
    allSums .literal literalG literalH = [(9, 3), (3, 3), (3, 3), (3, 3)] ∧
    allSums .literal literalF literalH = [(15, 0), (0, 6)] ∧
    massTest literalF literalH = true := by
  decide +kernel

#print axioms literal_sums

theorem literal_failure :
    Rel .literal literalF literalG ∧ Rel .literal literalG literalH ∧
    ¬ Rel .literal literalF literalH := by
  unfold Rel
  decide +kernel

#print axioms literal_failure

theorem literal_not_transitive :
    ¬ (∀ F G H : Law 100, Rel .literal F G → Rel .literal G H → Rel .literal F H) :=
  fun h => literal_failure.2.2
    (h literalF literalG literalH literal_failure.1 literal_failure.2.1)

#print axioms literal_not_transitive

-- Nested cumulative ranges and the classical same-cut gap criterion of §2.
def Nested {scale : Nat} (F G : Law scale) : Prop :=
  (cuts .cumulative F).all (fun x =>
    (cuts .cumulative G).any (fun y => decide (x.level = y.level))) = true

def ClassicalGapTest {scale : Nat} (F G : Law scale) : Prop :=
  (cuts .cumulative F).all (fun x =>
    (cuts .cumulative G).any (fun y => decide (x.level = y.level ∧ x.gap ≤ y.gap))) = true

/-- Equal successive masses make the literal right windows empty. -/
theorem literal_uniform_self_failure :
    Nested uniform3 uniform3 ∧ ClassicalGapTest uniform3 uniform3 ∧
    Rel .cumulative uniform3 uniform3 ∧
    allSums .literal uniform3 uniform3 = [(6, 0), (0, 0)] ∧
    ¬ Rel .literal uniform3 uniform3 := by
  unfold Nested ClassicalGapTest Rel
  decide +kernel

#print axioms literal_uniform_self_failure

/-- Quantile increment for ranks u/scale and v/scale, via formula (1). -/
def increment {scale : Nat} (F : Law scale) (u v : Nat) : Nat :=
  gapSum (cuts .cumulative F) (fun s => decide (u ≤ s ∧ s < v))

def nested2 : Law 84 :=
  ⟨[42, 42], [3], by unfold Legal; decide⟩

def nested4 : Law 84 :=
  ⟨[21, 21, 21, 21], [3, 1, 3], by unfold Legal; decide⟩

theorem nested_failure :
    Nested nested2 nested4 ∧ ¬ Nested nested4 nested2 ∧
    Rel .cumulative nested2 nested4 ∧ ¬ ClassicalGapTest nested2 nested4 ∧
    allSums .cumulative nested2 nested4 = [(4, 4)] := by
  unfold Nested Rel ClassicalGapTest
  decide +kernel

#print axioms nested_failure

theorem nested_not_equivalent :
    ¬ (∀ F G : Law 84, Nested F G → (Rel .cumulative F G ↔ ClassicalGapTest F G)) :=
  fun h => nested_failure.2.2.2.1
    ((h nested2 nested4 nested_failure.1).mp nested_failure.2.2.1)

#print axioms nested_not_equivalent

theorem nested_increment_failure :
    ∃ u v : Nat, 0 < u ∧ u < v ∧ v < 84 ∧
      increment nested2 u v = 3 ∧ increment nested4 u v = 1 ∧
      increment nested4 u v < increment nested2 u v :=
  ⟨42, 43, by decide +kernel⟩

#print axioms nested_increment_failure

end DispWitness

#print axioms DispRigidity.Family
#print axioms DispRigidity.nested
#print axioms DispRigidity.dispersive
#print axioms DispRigidity.closed
#print axioms DispTail.overlap
#print axioms DispWitness.Legal
#print axioms DispWitness.Law
#print axioms DispWitness.AtomInterval
#print axioms DispWitness.intervalsFrom
#print axioms DispWitness.overlap
#print axioms DispWitness.massTest
#print axioms DispWitness.Reading
#print axioms DispWitness.advance
#print axioms DispWitness.Cut
#print axioms DispWitness.cutsFrom
#print axioms DispWitness.cuts
#print axioms DispWitness.gapSum
#print axioms DispWitness.gapSums
#print axioms DispWitness.gapTest
#print axioms DispWitness.Rel
#print axioms DispWitness.allSums
#print axioms DispWitness.uniform3
#print axioms DispWitness.uniform4
#print axioms DispWitness.uniform7
#print axioms DispWitness.literalF
#print axioms DispWitness.literalG
#print axioms DispWitness.literalH
#print axioms DispWitness.Nested
#print axioms DispWitness.ClassicalGapTest
#print axioms DispWitness.increment
#print axioms DispWitness.nested2
#print axioms DispWitness.nested4
