import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Decisions after the first success in a three-trial turn game.
Each atom has an integer multiplicity. Conditional probabilities at the
first decision all have the same positive denominator. -/

set_option autoImplicit false
set_option warningAsError true

namespace TurnGame

abbrev Law := Bool → Bool → Bool → ℕ

def pair (P : Law) (x y : Bool) := P x y false + P x y true
def row (P : Law) (x : Bool) := pair P x false + pair P x true
def total (P : Law) := row P false + row P true

def StationaryDependent (P : Law) : Prop :=
  (∀ x y z : Bool, 0 < P x y z) ∧
  (∀ x y : Bool, pair P x y = P false x y + P true x y) ∧
  (∀ x y z : Bool, P x y z * row P y = pair P x y * pair P y z) ∧
  pair P false true * row P true ≠ pair P true true * row P false

/-- Clear the common denominator P(I₁=1) in the two conditional probabilities. -/
def ForecastPass (P : Law) : Prop :=
  2 * pair P true true < row P true ∧
  2 * (P true false true + P true true true) < row P true

/-- A player's win on a final one requires that player to hold the turn.
A second pass is possible only at a second success. -/
def wins (firstPass secondPass y z : Bool) : Bool :=
  if firstPass == (y && secondPass) then z else !z

def winsOn (P : Law) (a b y z : Bool) := if wins a b y z then P true y z else 0

def score (P : Law) (a b : Bool) :=
  winsOn P a b false false + winsOn P a b false true +
    winsOn P a b true false + winsOn P a b true true

/-- The second decision belongs to the original player after keeping,
and to the opponent after passing. -/
def keep (P : Law) := max (score P false false) (score P false true)
def pass (P : Law) := min (score P true false) (score P true true)

theorem complementary (P : Law) : keep P + pass P = row P true := by
  simp [keep, pass, score, winsOn, wins, row, pair]
  omega

/-- Each transition uses numerator a after a zero, b after a one
and common denominator d. The first step uses stationary weights d-b,a. -/
def chain (d a b : ℕ) : Law := fun x y z =>
  let w (u v : Bool) :=
    let p := if u then b else a
    if v then p else d-p
  (if x then a else d-b) * w x y * w y z

def first : Law := chain 20 9 8
def second : Law := chain 10 1 6

theorem predicts_pass :
    StationaryDependent first ∧ total first = 8400 ∧ row first true = 3600 ∧
    pair first true true = 1440 ∧ first true false true + first true true true = 1548 ∧
    ForecastPass first ∧ keep first = 1836 ∧ pass first = 1764 ∧
    pass first < keep first := by
  unfold StationaryDependent ForecastPass
  decide +kernel

theorem predicts_keep :
    StationaryDependent second ∧ total second = 500 ∧ row second true = 100 ∧
    pair second true true = 60 ∧ second true false true + second true true true = 40 ∧
    2 * pair second true true > row second true ∧ ¬ ForecastPass second ∧
    keep second = 40 ∧ pass second = 60 ∧ keep second < pass second := by
  unfold StationaryDependent ForecastPass
  decide +kernel

theorem neither_direction :
    (∃ P, StationaryDependent P ∧ ForecastPass P ∧ pass P < keep P) ∧
    (∃ P, StationaryDependent P ∧ ¬ ForecastPass P ∧ keep P < pass P) := by
  obtain ⟨hf,_,_,_,_,ht,_,_,hl⟩ := predicts_pass
  obtain ⟨hs,_,_,_,_,_,hn,_,_,hh⟩ := predicts_keep
  exact ⟨⟨first,hf,ht,hl⟩,⟨second,hs,hn,hh⟩⟩

noncomputable section

/-- Expected first-player winning mass, conditional on a first success and
scaled by its multiplicity. The three arguments are pass probabilities at
the first decision, then after a second success in each of the two roles. -/
def mix (x y r : ℝ) := x + r * (y-x)

def payoff (P : Law) (r u v : ℝ) : ℝ :=
  mix (mix (score P false false) (score P false true) u)
      (mix (score P true false) (score P true true) v) r

theorem first_strict :
    (∀ v : ℝ, payoff first 0 1 v = 1836) ∧
    (∀ r u : ℝ, 0 < r → r ≤ 1 → u ≤ 1 → payoff first r u 1 < 1836) := by
  have scores : score first false false = 1548 ∧ score first false true = 1836 ∧
      score first true false = 2052 ∧ score first true true = 1764 := by decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := scores
  simp only [payoff,ha,hb,hc,hd]
  constructor
  · intro v
    norm_num [mix]
  intro r u hr hr' hu
  norm_num [mix]
  linarith only [hr, mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hu)]

theorem second_strict :
    (∀ v : ℝ, 0 ≤ v → 60 ≤ payoff second 1 0 v) ∧
    (∀ r u : ℝ, r < 1 → 0 ≤ u → payoff second r u 0 < 60) := by
  have scores : score second false false = 40 ∧ score second false true = 28 ∧
      score second true false = 60 ∧ score second true true = 72 := by decide +kernel
  obtain ⟨ha,hb,hc,hd⟩ := scores
  simp only [payoff,ha,hb,hc,hd]
  constructor
  · intro v hv
    norm_num [mix]
    linarith only [hv]
  intro r u hr hu
  norm_num [mix]
  linarith only [hr, mul_nonneg (sub_nonneg.mpr hr.le) hu]

end

#print axioms complementary
#print axioms predicts_pass
#print axioms predicts_keep
#print axioms neither_direction
#print axioms first_strict
#print axioms second_strict

end TurnGame

#print axioms TurnGame.Law
#print axioms TurnGame.pair
#print axioms TurnGame.row
#print axioms TurnGame.total
#print axioms TurnGame.StationaryDependent
#print axioms TurnGame.ForecastPass
#print axioms TurnGame.wins
#print axioms TurnGame.winsOn
#print axioms TurnGame.score
#print axioms TurnGame.keep
#print axioms TurnGame.pass
#print axioms TurnGame.chain
#print axioms TurnGame.first
#print axioms TurnGame.second
#print axioms TurnGame.mix
#print axioms TurnGame.payoff
