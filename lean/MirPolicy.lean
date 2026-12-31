import Init

set_option autoImplicit false

namespace MirPolicy

/- The coordinates are P, B, C. A state bit means "unobserved", an
   outcome bit means "high". The negative arms are indexed by a Bool,
   false for B and true for C. -/

abbrev State := Bool × Bool × Bool
abbrev Outcome := Bool × Bool × Bool
abbrev Portfolio := Rat × Rat × Rat

def full : State := (true, true, true)

def fair (_ : Bool) : Rat := 1 / 2

def biased (b : Bool) : Rat := if b then 1 / 4 else 3 / 4

def mass (w : Outcome) : Rat := fair w.1 * biased w.2.1 * fair w.2.2

def sumBits (g : Bool → Rat) : Rat := g false + g true

def expect (g : Outcome → Rat) : Rat :=
  sumBits fun p => sumBits fun b => sumBits fun c =>
    mass (p, b, c) * g (p, b, c)

def xP (w : Outcome) : Rat := if w.1 then 5 else -3
def xB (w : Outcome) : Rat := if w.2.1 then 5 else -3
def xC (w : Outcome) : Rat := if w.2.2 then 1 else -3

def risk (j : Bool) : Outcome → Rat := if j then xC else xB

def present (s : State) (j : Bool) : Bool := if j then s.2.2 else s.2.1

theorem productLaw :
    sumBits fair = 1 ∧ sumBits biased = 1 ∧
    (∀ w : Outcome, 0 < mass w ∧
      mass w = fair w.1 * biased w.2.1 * fair w.2.2) ∧
    expect (fun _ => 1) = 1 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro w
  rcases w with ⟨p, b, c⟩
  cases p <;> cases b <;> cases c <;> decide +kernel

theorem meanP : expect xP = 1 := by decide +kernel
theorem meanB : expect xB = -1 := by decide +kernel
theorem meanC : expect xC = -1 := by decide +kernel

theorem meanRisk (j : Bool) : expect (risk j) = -1 := by
  cases j
  · exact meanB
  · exact meanC

/- The empty-set convention is immaterial for the index, whose domain
   requires j in s. For a nonempty set take its actual maximum, even
   when all the entries are negative. -/
def remainingMax (s : State) (w : Outcome) : Rat :=
  match s with
  | (false, false, false) => 0
  | (false, false, true)  => xC w
  | (false, true, false)  => xB w
  | (false, true, true)   => max (xB w) (xC w)
  | (true, false, false)  => xP w
  | (true, false, true)   => max (xP w) (xC w)
  | (true, true, false)   => max (xP w) (xB w)
  | (true, true, true)    => max (xP w) (max (xB w) (xC w))

def positiveProb (j : Bool) : Rat :=
  expect fun w => if 0 < risk j w then 1 else 0

def positiveMoment (s : State) (j : Bool) : Rat :=
  expect fun w => if 0 < risk j w then remainingMax s w else 0

def conditionalMax (s : State) (j : Bool) : Rat :=
  positiveMoment s j / positiveProb j

def index (s : State) (j : Bool) : Rat :=
  positiveProb j * conditionalMax s j / (expect (risk j)).abs

theorem probB : positiveProb false = 1 / 4 := by decide +kernel
theorem probC : positiveProb true = 1 / 2 := by decide +kernel

theorem denominators (j : Bool) :
    0 < positiveProb j ∧ 0 < (expect (risk j)).abs := by
  rw [meanRisk]
  cases j
  · rw [probB]
    decide +kernel
  · rw [probC]
    decide +kernel

theorem momentB : positiveMoment full false = 5 / 4 := by decide +kernel
theorem momentC : positiveMoment full true = 7 / 4 := by decide +kernel

theorem conditionalB : conditionalMax full false = 5 := by
  unfold conditionalMax
  rw [momentB, probB]
  decide +kernel

theorem conditionalC : conditionalMax full true = 7 / 2 := by
  unfold conditionalMax
  rw [momentC, probC]
  decide +kernel

theorem indexB : index full false = 5 / 4 := by
  unfold index
  rw [probB, conditionalB, meanRisk]
  decide +kernel

theorem indexC : index full true = 7 / 4 := by
  unfold index
  rw [probC, conditionalC, meanRisk]
  decide +kernel

theorem strictIndex : index full false < index full true := by
  rw [indexB, indexC]
  decide +kernel

/- A portfolio is an unrestricted rational triple. At a terminal state
   the zero triple denotes the absence of an action. -/
def priorPay (q : Portfolio) : Rat :=
  q.1 * expect xP + q.2.1 * expect xB + q.2.2 * expect xC

def feasible (s : State) (q : Portfolio) : Prop :=
  0 ≤ q.1 ∧ 0 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧
  q.1 + q.2.1 + q.2.2 = 1 ∧
  (s.1 = false → q.1 = 0) ∧
  (s.2.1 = false → q.2.1 = 0) ∧
  (s.2.2 = false → q.2.2 = 0) ∧
  0 ≤ priorPay q

def noAction : Portfolio := (0, 0, 0)
def pureP : Portfolio := (1, 0, 0)

def mix (j : Bool) : Portfolio :=
  let m := expect (risk j)
  let d := expect xP - m
  let a := -m / d
  let b := expect xP / d
  if j then (a, 0, b) else (a, b, 0)

theorem mixB : mix false = (1 / 2, 1 / 2, 0) := by
  unfold mix
  rw [meanRisk, meanP]
  decide +kernel

theorem mixC : mix true = (1 / 2, 0, 1 / 2) := by
  unfold mix
  rw [meanRisk, meanP]
  decide +kernel

theorem payFormula (q : Portfolio) : priorPay q = q.1 + -q.2.1 + -q.2.2 := by
  unfold priorPay
  rw [meanP, meanB, meanC, Rat.mul_one, Rat.mul_neg, Rat.mul_one,
      Rat.mul_neg, Rat.mul_one]

theorem zeroMean (j : Bool) : priorPay (mix j) = 0 := by
  rw [payFormula]
  cases j
  · rw [mixB]
    decide +kernel
  · rw [mixC]
    decide +kernel

theorem terminalIff (s : State) :
    (¬ ∃ q, feasible s q) ↔ s.1 = false := by
  constructor
  · intro h
    cases hp : s.1 with
    | false => rfl
    | true =>
      apply False.elim
      apply h
      refine ⟨pureP, ?_⟩
      unfold feasible
      rw [hp, payFormula]
      exact ⟨by decide, by decide, by decide, by decide +kernel,
        by decide, fun _ => rfl, fun _ => rfl, by decide +kernel⟩
  · intro hp hex
    obtain ⟨q, _, _, _, hsum, hs, _, _, hpay⟩ := hex
    have hzero := hs hp
    rw [hzero, Rat.zero_add] at hsum
    rw [payFormula, hzero, Rat.zero_add, ← Rat.neg_add, hsum] at hpay
    exact (show ¬ (0 : Rat) ≤ -1 by decide) hpay

/- With one positive-mean arm, a single bit specifies which negative
   arm to use when both are available. Else the two policies coincide. -/
def policy (preferC : Bool) (s : State) : Portfolio :=
  if s.1 then
    if s.2.1 then
      if s.2.2 then mix preferC else mix false
    else if s.2.2 then mix true else pureP
  else noAction

def legal (π : State → Portfolio) : Prop :=
  ∀ s : State, (s.1 = false → π s = noAction) ∧ (s.1 = true → feasible s (π s))

theorem legalPolicy (t : Bool) : legal (policy t) := by
  intro s
  rcases s with ⟨p, b, c⟩
  constructor
  · intro hp
    change p = false at hp
    subst p
    rfl
  · intro hp
    change p = true at hp
    subst p
    unfold feasible
    rw [payFormula]
    cases t <;> cases b <;> cases c <;>
      simp only [policy, mixB, mixC, pureP] <;>
      decide +kernel

def followsIndex (π : State → Portfolio) : Prop :=
  ∀ s : State, s.1 = true →
    ((s.2.1 = false ∧ s.2.2 = false ∧ π s = pureP) ∨
      ∃ j : Bool, present s j = true ∧ π s = mix j ∧
        ∀ k : Bool, present s k = true → k ≠ j → index s k < index s j)

theorem selection : followsIndex (policy true) := by
  intro s hp
  rcases s with ⟨p, b, c⟩
  change p = true at hp
  subst p
  cases b <;> cases c
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · refine Or.inr ⟨true, rfl, rfl, ?_⟩
    intro k hk hne
    cases k
    · cases hk
    · exact False.elim (hne rfl)
  · refine Or.inr ⟨false, rfl, rfl, ?_⟩
    intro k hk hne
    cases k
    · exact False.elim (hne rfl)
    · cases hk
  · refine Or.inr ⟨true, rfl, rfl, ?_⟩
    intro k _ hne
    cases k
    · exact strictIndex
    · exact False.elim (hne rfl)

/- Section 3.2 samples a fresh outcome at the terminal state. The
   trigger uses the complement, while the payoff uses the full set. -/
def seenPositive (s : State) (w : Outcome) : Bool :=
  (!s.1 && decide (0 < xP w)) ||
  (!s.2.1 && decide (0 < xB w)) ||
  (!s.2.2 && decide (0 < xC w))

def reward (s : State) (w : Outcome) : Rat :=
  if !s.1 && seenPositive s w then remainingMax full w else 0

def terminalPay (s : State) : Rat := expect (reward s)

theorem payEmpty : terminalPay (false, false, false) = 53 / 16 := by decide +kernel
theorem payB : terminalPay (false, true, false) = 3 := by decide +kernel
theorem payC : terminalPay (false, false, true) = 25 / 8 := by decide +kernel
theorem payBC : terminalPay (false, true, true) = 5 / 2 := by decide +kernel

/- Equation (3). Each summand removes exactly its sampled arm. A path
   has at most three transitions. The fixed point equation below also
   checks the unrolling at every state, including unreachable states. -/
def step (π : State → Portfolio) (v : State → Rat) (s : State) : Rat :=
  if s.1 then
    (π s).1 * v (false, s.2.1, s.2.2) +
    (if s.2.1 then (π s).2.1 * v (true, false, s.2.2) else 0) +
    (if s.2.2 then (π s).2.2 * v (true, s.2.1, false) else 0)
  else terminalPay s

def value (π : State → Portfolio) : State → Rat :=
  step π (step π (step π terminalPay))

theorem bellman (π : State → Portfolio) (s : State) :
    value π s = step π (value π) s := by
  rcases s with ⟨p, b, c⟩
  cases p <;> cases b <;> cases c <;> rfl

theorem valueP (t : Bool) : value (policy t) (true, false, false) = 53 / 16 := by
  calc
    _ = 1 * terminalPay (false, false, false) + 0 + 0 := rfl
    _ = 53 / 16 := by rw [payEmpty, Rat.one_mul, Rat.add_zero, Rat.add_zero]

theorem valuePB (t : Bool) : value (policy t) (true, true, false) = 101 / 32 := by
  calc
    _ = (mix false).1 * terminalPay (false, true, false) +
        (mix false).2.1 * value (policy t) (true, false, false) + 0 :=
      bellman (policy t) (true, true, false)
    _ = 101 / 32 := by
      rw [mixB, payB, valueP]
      decide +kernel

theorem valuePC (t : Bool) : value (policy t) (true, false, true) = 103 / 32 := by
  calc
    _ = (mix true).1 * terminalPay (false, false, true) + 0 +
        (mix true).2.2 * value (policy t) (true, false, false) :=
      bellman (policy t) (true, false, true)
    _ = 103 / 32 := by
      rw [mixC, payC, valueP]
      decide +kernel

theorem atFull (t : Bool) :
    value (policy t) full =
      (mix t).1 * (5 / 2) + (mix t).2.1 * (103 / 32) + (mix t).2.2 * (101 / 32) := by
  calc
    _ = (mix t).1 * terminalPay (false, true, true) +
        (mix t).2.1 * value (policy t) (true, false, true) +
        (mix t).2.2 * value (policy t) (true, true, false) :=
      bellman (policy t) full
    _ = _ := by rw [payBC, valuePC, valuePB]

theorem indexValue : value (policy true) full = 181 / 64 := by
  rw [atFull, mixC]
  decide +kernel

theorem alternativeValue : value (policy false) full = 183 / 64 := by
  rw [atFull, mixB]
  decide +kernel

theorem gap : value (policy false) full - value (policy true) full = 1 / 32 := by
  rw [alternativeValue, indexValue]
  decide +kernel

theorem domination : value (policy true) full < value (policy false) full := by
  rw [alternativeValue, indexValue]
  decide +kernel

def optimal (π : State → Portfolio) : Prop :=
  legal π ∧ ∀ ρ : State → Portfolio, legal ρ → value ρ full ≤ value π full

theorem notOptimal : ¬ optimal (policy true) := by
  intro h
  exact (Rat.not_le.mpr domination) (h.2 (policy false) (legalPolicy false))

/-- Counterexample to the policy proposed in Section 6.1, Conjecture 1.
    The alternative needs only to be feasible and strictly better. -/
theorem counterexample :
    (sumBits fair = 1 ∧ sumBits biased = 1 ∧
      (∀ w : Outcome, 0 < mass w ∧
        mass w = fair w.1 * biased w.2.1 * fair w.2.2) ∧
      expect (fun _ => 1) = 1) ∧
    expect xP = 1 ∧ expect xB = -1 ∧ expect xC = -1 ∧
    (∀ j : Bool, 0 < positiveProb j ∧ 0 < (expect (risk j)).abs) ∧
    positiveProb false = 1 / 4 ∧ positiveProb true = 1 / 2 ∧
    conditionalMax full false = 5 ∧ conditionalMax full true = 7 / 2 ∧
    index full false = 5 / 4 ∧ index full true = 7 / 4 ∧
    index full false < index full true ∧
    (∀ s : State, (¬ ∃ q, feasible s q) ↔ s.1 = false) ∧
    mix false = (1 / 2, 1 / 2, 0) ∧ mix true = (1 / 2, 0, 1 / 2) ∧
    (∀ j : Bool, priorPay (mix j) = 0) ∧
    legal (policy true) ∧ legal (policy false) ∧ followsIndex (policy true) ∧
    policy true full = mix true ∧ policy false full = mix false ∧
    terminalPay (false, false, false) = 53 / 16 ∧
    terminalPay (false, true, false) = 3 ∧
    terminalPay (false, false, true) = 25 / 8 ∧
    terminalPay (false, true, true) = 5 / 2 ∧
    (∀ (π : State → Portfolio) (s : State), value π s = step π (value π) s) ∧
    value (policy true) full = 181 / 64 ∧ value (policy false) full = 183 / 64 ∧
    value (policy false) full - value (policy true) full = 1 / 32 ∧
    value (policy true) full < value (policy false) full ∧
    ¬ optimal (policy true) :=
  ⟨productLaw, meanP, meanB, meanC, denominators, probB, probC,
   conditionalB, conditionalC, indexB, indexC, strictIndex, terminalIff,
   mixB, mixC, zeroMean, legalPolicy true, legalPolicy false, selection, rfl, rfl,
   payEmpty, payB, payC, payBC, bellman, indexValue, alternativeValue, gap,
   domination, notOptimal⟩

end MirPolicy
