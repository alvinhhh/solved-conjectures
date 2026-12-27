import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Arithmetic and path separation for the three rank cutoffs.

The interface to an ordinal profile is conditional. At a committee with at most
ten non-row members, supply counts of unrepresented voters satisfying `Coverage`
and `Safe`. The latter encodes the consequence of having a candidate for each
choice of supporters. No ballots, candidates with prescribed supporters, or
endpoint proportionality certificates are constructed here.
-/

set_option autoImplicit false

namespace RankCuts

abbrev Column := Fin 9

def seats (s : ℕ) : ℕ := 324 * s
def quota (s : ℕ) : ℕ := 29 * s + 1
noncomputable def ratio (s : ℕ) : ℝ := ((59 * s - 10 : ℕ) : ℝ) / (quota s : ℝ)

structure Counts where
  b : ℕ
  d : ℕ
  e : ℕ
  p : ℕ

/-- For committees of size k with k possible rows, this also counts missing rows. -/
def Counts.t (c : Counts) : ℕ := c.b + c.d + c.e + c.p

inductive Cut where
  | B | D | E

def width : Cut → ℕ
  | .B => 1
  | .D => 3
  | .E => 2

def ordinary (s : ℕ) : Cut → ℕ
  | .B => 30 * s - 10
  | .D | .E => 9 * s

def special (s : ℕ) : Cut → ℕ
  | .B => 0
  | .D => 3 * s - 10
  | .E => 12 * s - 10

def support (s : ℕ) (r : Cut) : ℕ :=
  width r * ordinary s r + special s r + 29 * s

theorem support_eq {s : ℕ} (hs : 12 ≤ s) (r : Cut) :
    support s r = 59 * s - 10 := by
  cases r <;> simp only [support, width, ordinary, special] <;> omega

/-- Numbers left unrepresented in the pool, each ordinary column and Z. -/
structure Remaining where
  pool : Cut → ℕ
  col : Cut → Column → ℕ
  z : Cut → ℕ

/-- Only D and E can cover several voters of an unused ordinary column. -/
def active (c : Counts) : Cut → ℕ
  | .B => 0
  | .D => c.d
  | .E => c.d + c.e

def zCapacity (s : ℕ) (c : Counts) : Cut → ℕ
  | .B => 0
  | .D => c.d * (3 * s)
  | .E => c.d * (3 * s) + c.e * (12 * s)

/-- Upper bounds on coverage, written additively to avoid truncated differences.
Each private candidate contributes at most one. The Z bounds drop the -10. -/
structure Coverage (s : ℕ) (c : Counts) (U : Finset Column) (a : Remaining) : Prop where
  pool : ∀ r, seats s ≤ a.pool r + c.t * (29 * s)
  col : ∀ r, ∀ i ∈ U, 3 * s * c.t ≤ a.col r i + active c r * (9 * s) + c.p
  z : ∀ r, 2 * s * c.t ≤ a.z r + zCapacity s c r + c.p

/-- A choice of enough distinct unused columns, with enough voters in each
part to realize the prescribed supporter set at this cutoff. -/
def Fits (s : ℕ) (U : Finset Column) (a : Remaining) (r : Cut) : Prop :=
  29 * s ≤ a.pool r ∧ special s r ≤ a.z r ∧
    ∃ I : Finset Column, I ⊆ U ∧ I.card = width r ∧ ∀ i ∈ I, ordinary s r ≤ a.col r i

/-- Conditional interface to the common-candidate rule at the three cutoffs. -/
def Safe (s : ℕ) (α : ℝ) (U : Finset Column) (a : Remaining) : Prop :=
  ∀ r, Fits s U a r → (support s r : ℝ) < α * (quota s : ℝ)

/-- Outside the strip t ≤ 10 no profile information is needed. -/
def Valid (s : ℕ) (α : ℝ) (c : Counts) : Prop :=
  c.t ≤ 10 → ∃ (U : Finset Column) (a : Remaining),
    9 ≤ U.card + c.b ∧ Coverage s c U a ∧ Safe s α U a

variable {s : ℕ} {α : ℝ} {c : Counts} {U : Finset Column} {a : Remaining}

private theorem quota_pos (s : ℕ) : 0 < (quota s : ℝ) := by
  exact_mod_cast (show 0 < quota s by unfold quota; omega)

theorem pool_reserve (h : Coverage s c U a) (ht : c.t ≤ 10) (r : Cut) :
    34 * s ≤ a.pool r := by
  have hp := h.pool r
  unfold seats at hp
  have := Nat.mul_le_mul_right (29 * s) ht
  omega

private theorem choose_columns {n : ℕ} (h : n ≤ U.card) :
    ∃ I : Finset Column, I ⊆ U ∧ I.card = n := by
  induction n generalizing U with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    have hsmall : n ≤ (U.erase i).card := by rw [Finset.card_erase_of_mem hi]; omega
    obtain ⟨I, hI, hcard⟩ := ih hsmall
    have hnot : i ∉ I := fun hm => (Finset.mem_erase.mp (hI hm)).1 rfl
    refine ⟨insert i I, Finset.insert_subset hi (hI.trans (Finset.erase_subset i U)), ?_⟩
    rw [Finset.card_insert_of_notMem hnot, hcard]

private theorem impossible (hs : 12 ≤ s) (hα : α ≤ ratio s)
    (h : Coverage s c U a) (safe : Safe s α U a) (ht : c.t ≤ 10)
    (r : Cut) (hw : width r ≤ U.card)
    (ho : ∀ i ∈ U, ordinary s r ≤ a.col r i) (hz : special s r ≤ a.z r) : False := by
  obtain ⟨I, hI, hi⟩ := choose_columns hw
  have hp := pool_reserve h ht r
  have bad := safe r ⟨by omega, hz, I, hI, hi, fun i hmem => ho i (hI hmem)⟩
  rw [support_eq hs r] at bad
  exact (not_lt_of_ge ((le_div_iff₀ (quota_pos s)).mp hα)) bad

theorem first_cut (hs : 12 ≤ s) (hα : α ≤ ratio s) (h : Valid s α c)
    (ht : c.t = 10) : 9 ≤ c.b := by
  by_contra hb
  obtain ⟨U, a, hu, cov, safe⟩ := h ht.le
  apply impossible hs hα cov safe ht.le .B
  · change 1 ≤ U.card
    omega
  · intro i hi
    have hcol := cov.col .B i hi
    have hp : c.p ≤ 10 := by unfold Counts.t at ht; omega
    simp only [ht, active, zero_mul, add_zero] at hcol
    change 30 * s - 10 ≤ a.col .B i
    omega
  · exact Nat.zero_le _

/-- The two later cuts both discard at least seven non-row seats from the
coverage budget. The remaining seats allow these simultaneous lower bounds. -/
theorem late_reserve (hs : 12 ≤ s) (h : Coverage s c U a) (ht : c.t ≤ 9)
    (r : Cut) (ha : active c r + c.p + 7 ≤ c.t)
    (hz : zCapacity s c r ≤ active c r * (3 * s)) :
    (∀ i ∈ U, 9 * s ≤ a.col r i) ∧ 12 * s ≤ a.z r := by
  have budget := Nat.mul_le_mul_left s ha
  have cap := Nat.mul_le_mul_left s ht
  have priv : c.p ≤ s * c.p := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · intro i hi
    nlinarith only [h.col r i hi, budget, cap, priv, hs]
  · nlinarith only [h.z r, hz, budget, cap, priv, hs]

theorem second_cut (hs : 12 ≤ s) (hα : α ≤ ratio s) (h : Valid s α c)
    (ht : c.t ≤ 9) (hb : c.b = 6) : c.e = 0 := by
  by_contra he
  obtain ⟨U, a, hu, cov, safe⟩ := h (by omega)
  have ha : active c .D + c.p + 7 ≤ c.t := by simp only [active, Counts.t]; omega
  obtain ⟨ho, hz⟩ := late_reserve hs cov ht .D ha le_rfl
  apply impossible hs hα cov safe (by omega) .D _ ho
  · change 3 * s - 10 ≤ a.z .D
    omega
  · change 3 ≤ U.card
    omega

theorem third_cut (hs : 12 ≤ s) (hα : α ≤ ratio s) (h : Valid s α c)
    (ht : c.t ≤ 9) (hb : c.b = 7) : 1 ≤ c.e := by
  by_contra he
  have he0 : c.e = 0 := by omega
  obtain ⟨U, a, hu, cov, safe⟩ := h (by omega)
  have ha : active c .E + c.p + 7 ≤ c.t := by simp only [active, Counts.t]; omega
  have hcap : zCapacity s c .E ≤ active c .E * (3 * s) := by
    simp [zCapacity, active, he0]
  obtain ⟨ho, hz⟩ := late_reserve hs cov ht .E ha hcap
  apply impossible hs hα cov safe (by omega) .E _ ho
  · change 12 * s - 10 ≤ a.z .E
    omega
  · change 2 ≤ U.card
    omega

/-! ## The path invariant -/

/-- Only the increases have to be controlled. The last inequality prevents
one step from adding both a B and an E. -/
structure Step (x y : Counts) : Prop where
  total : y.t ≤ x.t + 1
  b : y.b ≤ x.b + 1
  be : y.b + y.e ≤ x.b + x.e + 1

def Inside (x : Counts) : Prop := x.t ≤ 9 ∧ x.b ≤ 6 ∧ (x.b = 6 → x.e = 0)

theorem stays_inside (hs : 12 ≤ s) (hα : α ≤ ratio s) {x y : Counts}
    (hx : Inside x) (step : Step x y) (hy : Valid s α y) : Inside y := by
  obtain ⟨hxt, hxb, hxe⟩ := hx
  obtain ⟨t, b, be⟩ := step
  have hyt : y.t ≤ 9 := by
    by_contra h
    have := first_cut hs hα hy (by omega)
    omega
  have hyb : y.b ≤ 6 := by
    by_contra h
    have := third_cut hs hα hy hyt (by omega)
    have := hxe (by omega)
    omega
  exact ⟨hyt, hyb, second_cut hs hα hy hyt⟩

/-- The start is unconstrained by Valid. All arrivals must pass the test. -/
def Walk (s : ℕ) (α : ℝ) : Counts → Counts → Prop :=
  Relation.ReflTransGen (fun x y => Step x y ∧ Valid s α y)

theorem walk_inside (hs : 12 ≤ s) (hα : α ≤ ratio s) {x y : Counts}
    (hx : x.t = 0) (walk : Walk s α x y) : Inside y := by
  induction walk with
  | refl =>
    unfold Counts.t at hx
    unfold Inside Counts.t
    omega
  | tail _ h ih => exact stays_inside hs hα ih h.1 h.2

theorem no_walk (hs : 12 ≤ s) (hα : α ≤ ratio s) {x y : Counts}
    (hx : x.t = 0) (hy : 7 ≤ y.b) : ¬ Walk s α x y := by
  intro h
  exact (Nat.not_succ_le_self 6) (hy.trans (walk_inside hs hα hx h).2.1)

/-! ## Projection of single-candidate exchanges -/

inductive Family where
  | row
  | B (i : Column)
  | D
  | E
  | pad
  deriving DecidableEq

def Family.isB : Family → Bool
  | .B _ => true
  | _ => false

/-- The fallback value is never used on the filtered set of B candidates. -/
private def Family.column : Family → Column
  | .B i => i
  | _ => 0

variable {C : Type*}

def project (f : C → Family) (W : Finset C) : Counts :=
  ⟨(W.filter fun x => (f x).isB).card, (W.filter fun x => f x = .D).card,
    (W.filter fun x => f x = .E).card, (W.filter fun x => f x = .pad).card⟩

def unused (f : C → Family) (W : Finset C) : Finset Column :=
  Finset.univ \ ((W.filter fun x => (f x).isB).image fun x => (f x).column)

theorem unused_bound (f : C → Family) (W : Finset C) :
    9 ≤ (unused f W).card + (project f W).b := by
  let B := W.filter fun x => (f x).isB
  let I := B.image fun x => (f x).column
  have hI : I.card ≤ B.card := Finset.card_image_le
  have hu : (Finset.univ \ I).card + I.card = 9 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)]
    simp [Column]
  change 9 ≤ (Finset.univ \ I).card + B.card
  omega

variable [DecidableEq C]

/-- Literal exchange of distinct candidates, with a common unchanged part. -/
def Swap (W V : Finset C) : Prop :=
  ∃ (S : Finset C) (x y : C), x ≠ y ∧ x ∉ S ∧ y ∉ S ∧ W = insert x S ∧ V = insert y S

private theorem insertion (f : C → Family) (S : Finset C) (x : C) (hx : x ∉ S) :
    let u := project f S
    let v := project f (insert x S)
    (u.t ≤ v.t ∧ v.t ≤ u.t + 1) ∧ (u.b ≤ v.b ∧ v.b ≤ u.b + 1) ∧
      (u.b + u.e ≤ v.b + v.e ∧ v.b + v.e ≤ u.b + u.e + 1) := by
  have count (p : C → Prop) [DecidablePred p] :
      ((insert x S).filter p).card = (S.filter p).card + (if p x then 1 else 0) := by
    have hnot : x ∉ S.filter p := fun hm => hx (Finset.mem_filter.mp hm).1
    rw [Finset.filter_insert]
    by_cases hp : p x
    · rw [ite_eq_left hp, ite_eq_left hp, Finset.card_insert_of_notMem hnot]
    · rw [ite_eq_right hp, ite_eq_right hp, Nat.add_zero]
  simp only [Counts.t, project, count]
  cases h : f x <;> simp [Family.isB] <;> omega

theorem project_swap (f : C → Family) {W V : Finset C} (h : Swap W V) :
    Step (project f W) (project f V) := by
  obtain ⟨S, x, y, _, hx, hy, rfl, rfl⟩ := h
  obtain ⟨⟨xt, _⟩, ⟨xb, _⟩, xbe, _⟩ := insertion f S x hx
  obtain ⟨⟨_, yt⟩, ⟨_, yb⟩, _, ybe⟩ := insertion f S y hy
  constructor <;> omega

def CommitteeValid (s : ℕ) (α : ℝ) (f : C → Family) (W : Finset C) : Prop :=
  (project f W).t ≤ 10 → ∃ a : Remaining,
    Coverage s (project f W) (unused f W) a ∧ Safe s α (unused f W) a

def CommitteeWalk (s : ℕ) (α : ℝ) (f : C → Family) : Finset C → Finset C → Prop :=
  Relation.ReflTransGen (fun W V => Swap W V ∧ CommitteeValid s α f V)

theorem project_walk {f : C → Family} {W V : Finset C} (h : CommitteeWalk s α f W V) :
    Walk s α (project f W) (project f V) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail X Y _ edge ih =>
    refine Relation.ReflTransGen.tail ih ⟨project_swap f edge.1, ?_⟩
    intro ht
    obtain ⟨a, cov, safe⟩ := edge.2 ht
    exact ⟨unused f Y, a, unused_bound f Y, cov, safe⟩

/-- No finite sequence of exchanges from a row-only committee to k B members
can satisfy the given coverage and common-candidate conditions on arrival. -/
theorem no_committee_walk (hs : 12 ≤ s) (hα : α ≤ ratio s)
    {f : C → Family} {W V : Finset C} (rows : ∀ x ∈ W, f x = .row)
    (size : V.card = seats s) (allB : ∀ x ∈ V, (f x).isB = true) :
    ¬ CommitteeWalk s α f W V := by
  have hx : (project f W).t = 0 := by
    simp only [Counts.t, project, Nat.add_eq_zero_iff, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> intro x h <;> simp [rows x h, Family.isB]
  have hy : 7 ≤ (project f V).b := by
    change 7 ≤ (V.filter fun x => (f x).isB).card
    rw [Finset.filter_true_of_mem allB, size]
    unfold seats
    omega
  exact fun h => no_walk hs hα hx hy (project_walk h)

/-! ## Sharp arithmetic range for this construction -/

private theorem ratio_eq (hs : 12 ≤ s) :
    ratio s = (59 * (s : ℝ) - 10) / (29 * (s : ℝ) + 1) := by
  have h : 10 ≤ 59 * s := by omega
  unfold ratio quota
  rw [Nat.cast_sub h]
  push_cast
  rfl

theorem ratio_lt (hs : 12 ≤ s) : ratio s < 59 / 29 := by
  rw [ratio_eq hs]
  have hp : 0 < 29 * (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  apply (div_lt_div_iff₀ hp (by norm_num : (0 : ℝ) < 29)).mpr
  linarith

theorem ratio_twelve : ratio 12 = 2 := by
  norm_num [ratio, quota]

theorem ratio_thirteen : 2 < ratio 13 := by
  norm_num [ratio, quota]

/-- All sufficiently large scales work, including all scales above the
explicit real threshold (α + 10) / (59 - 29α). -/
theorem ratio_above (hα : α < 59 / 29) (hs : 12 ≤ s)
    (h : (α + 10) / (59 - 29 * α) < (s : ℝ)) : α < ratio s := by
  have hd : 0 < 59 - 29 * α := by linarith
  have hp : 0 < 29 * (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  rw [ratio_eq hs, lt_div_iff₀ hp]
  linarith [(div_lt_iff₀ hd).mp h]

/-- The count obstruction is uniform over both endpoints. -/
def Obstructed (α : ℝ) (s : ℕ) : Prop :=
  12 ≤ s ∧ α ≤ ratio s ∧ ratio s < 59 / 29 ∧
    ∀ x y : Counts, x.t = 0 → 7 ≤ y.b → ¬ Walk s α x y

theorem unbounded_obstruction (hα : α < 59 / 29) (n : ℕ) :
    ∃ s : ℕ, n < s ∧ Obstructed α s := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((α + 10) / (59 - 29 * α))
  let s := n + m + 12
  have hs : 12 ≤ s := by unfold s; omega
  have hms : (m : ℝ) ≤ s := by exact_mod_cast (show m ≤ s by unfold s; omega)
  have ha := (ratio_above hα hs (hm.trans_le hms)).le
  exact ⟨s, by unfold s; omega, hs, ha, ratio_lt hs, fun _ _ => no_walk hs ha⟩

theorem infinitely_many (hα : α < 59 / 29) :
    Set.Infinite {s : ℕ | Obstructed α s} := by
  intro hf
  obtain ⟨n, hn⟩ := hf.bddAbove
  obtain ⟨s, hns, hs⟩ := unbounded_obstruction hα n
  exact (not_le_of_gt hns) (hn hs)

theorem infinitely_many_rat (β : ℚ) (hβ : β < 59 / 29) :
    Set.Infinite {s : ℕ | Obstructed (β : ℝ) s} := by
  apply infinitely_many
  have h : (β : ℝ) < ((59 / 29 : ℚ) : ℝ) := Rat.cast_lt.mpr hβ
  push_cast at h
  exact h

theorem factor_two {f : C → Family} {W V : Finset C} (rows : ∀ x ∈ W, f x = .row)
    (size : V.card = seats 12) (allB : ∀ x ∈ V, (f x).isB = true) :
    ¬ CommitteeWalk 12 2 f W V :=
  no_committee_walk le_rfl ratio_twelve.ge rows size allB

end RankCuts
