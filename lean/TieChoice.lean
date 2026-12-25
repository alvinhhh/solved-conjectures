/-!
# TieChoice: correlated vs. independent tie-breaking in a 3-student / 2-school DA market

Students `a b c`, unit-capacity schools `A B`.  School `A` ranks its owner `a` strictly first and
is indifferent between `b, c`; school `B` ranks its owner `b` first and is indifferent between
`a, c`.  Every student has a complete strict list over `{A, B}` (both schools acceptable), so
there are `2^3 = 8` profiles.  A *draw* at a school is one of the two strict orders
(permutations) of its tied class; `fav` = the other school's owner beats `c`.

Regime 1 (`indep`): the two draws are independent uniform (4 equally likely `Ties`).
Regime 2 (`coin`):  one fair coin, both draws `fav` or both `unfav` (2 equally likely `Ties`).

`step` is one round of student-proposing deferred acceptance; `run` iterates it; `DA` reads the
matching after 6 rounds (at most `3 * 2 = 6` applications exist).  Everything is checked by the
kernel (`decide +kernel`); only Lean core is imported.
-/

namespace TieChoice

/-! ## Agents, strict lists, finite quantifiers -/

inductive Student | a | b | c
  deriving DecidableEq

inductive School | A | B
  deriving DecidableEq

/-- A complete strict preference list over the two schools. -/
inductive Pref | AB | BA
  deriving DecidableEq

/-- One of the two strict orders of a two-element tied class. -/
inductive Draw | fav | unfav
  deriving DecidableEq

def schools : List School := [.A, .B]

/-- The explicit ranked list (most preferred first); both schools are listed, i.e. acceptable. -/
def Pref.list : Pref → List School
  | .AB => [.A, .B]
  | .BA => [.B, .A]

structure Profile where
  pa : Pref
  pb : Pref
  pc : Pref
  deriving DecidableEq

def Profile.pref (P : Profile) : Student → List School
  | .a => P.pa.list
  | .b => P.pb.list
  | .c => P.pc.list

/-- A tie choice: one strict order of the tied class at each school. -/
structure Ties where
  atA : Draw
  atB : Draw
  deriving DecidableEq

def Ties.draw (T : Ties) : School → Draw
  | .A => T.atA
  | .B => T.atB

instance {p : Student → Prop} [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p .a ∧ p .b ∧ p .c)
    ⟨fun h x => by cases x <;> simp [h.1, h.2.1, h.2.2], fun h => ⟨h _, h _, h _⟩⟩

instance {p : School → Prop} [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p .A ∧ p .B)
    ⟨fun h x => by cases x <;> simp [h.1, h.2], fun h => ⟨h _, h _⟩⟩

instance {p : Pref → Prop} [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p .AB ∧ p .BA)
    ⟨fun h x => by cases x <;> simp [h.1, h.2], fun h => ⟨h _, h _⟩⟩

instance {p : Draw → Prop} [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p .fav ∧ p .unfav)
    ⟨fun h x => by cases x <;> simp [h.1, h.2], fun h => ⟨h _, h _⟩⟩

instance {p : Profile → Prop} [DecidablePred p] : Decidable (∀ P, p P) :=
  decidable_of_iff (∀ x y z, p ⟨x, y, z⟩) ⟨fun h P => h P.pa P.pb P.pc, fun h _ _ _ => h _⟩

instance {p : Ties → Prop} [DecidablePred p] : Decidable (∀ T, p T) :=
  decidable_of_iff (∀ x y, p ⟨x, y⟩) ⟨fun h T => h T.atA T.atB, fun h _ _ => h _⟩

/-- Position of `x` in a ranked list (`length` if absent). -/
def pos {α : Type} [DecidableEq α] (l : List α) (x : α) : Nat :=
  match l with
  | [] => 0
  | y :: ys => if x = y then 0 else pos ys x + 1

/-- `x` is ranked strictly ahead of `y` in the strict list `l`. -/
def before {α : Type} [DecidableEq α] (l : List α) (x y : α) : Prop := pos l x < pos l y

instance {α : Type} [DecidableEq α] (l : List α) (x y : α) : Decidable (before l x y) :=
  Nat.decLt _ _

/-! ## Priorities: strict owner, then the tied class ordered by the draw -/

def owner : School → Student
  | .A => .a
  | .B => .b

/-- Tied class at each school, listed with the other school's owner first. -/
def tied : School → List Student
  | .A => [.b, .c]
  | .B => [.a, .c]

/-- The permutation of the tied class selected by a draw (identity or transposition). -/
def Draw.arrange : Draw → List Student → List Student
  | .fav, l => l
  | .unfav, l => l.reverse

/-- Strict priority list of school `s` after tie-breaking. -/
def prio (T : Ties) (s : School) : List Student := owner s :: (T.draw s).arrange (tied s)

/-! ## Student-proposing deferred acceptance, round by round -/

/-- `na nb nc`: number of applications each student has already made (a prefix of the own list);
`hA hB`: the applicant tentatively held by each school. -/
structure State where
  na : Nat
  nb : Nat
  nc : Nat
  hA : Option Student
  hB : Option Student
  deriving DecidableEq

def State.applied (σ : State) : Student → Nat
  | .a => σ.na
  | .b => σ.nb
  | .c => σ.nc

def State.held (σ : State) : School → Option Student
  | .A => σ.hA
  | .B => σ.hB

def State.isHeld (σ : State) (x : Student) : Bool := schools.any fun s => σ.held s == some x

/-- The school `x` applies to this round: the next untried school on the own list, provided `x`
is currently not held anywhere; `none` if `x` is held or has exhausted the list. -/
def target (P : Profile) (σ : State) (x : Student) : Option School :=
  if σ.isHeld x then none else (P.pref x)[σ.applied x]?

/-- Application counter after the round. -/
def bump (P : Profile) (σ : State) (x : Student) : Nat :=
  match target P σ x with
  | some _ => σ.applied x + 1
  | none => σ.applied x

/-- School `s` keeps its highest-priority candidate among the currently held applicant and this
round's new applicants; all other candidates are rejected (held nowhere, counters kept). -/
def choose (P : Profile) (T : Ties) (σ : State) (s : School) : Option Student :=
  (prio T s).find? fun x => σ.held s == some x || target P σ x == some s

/-- One simultaneous round of student-proposing DA. -/
def step (P : Profile) (T : Ties) (σ : State) : State :=
  { na := bump P σ .a, nb := bump P σ .b, nc := bump P σ .c,
    hA := choose P T σ .A, hB := choose P T σ .B }

def init : State := ⟨0, 0, 0, none, none⟩

def run (P : Profile) (T : Ties) : Nat → State
  | 0 => init
  | n + 1 => step P T (run P T n)

def assigned (σ : State) (x : Student) : Option School := schools.find? fun s => σ.held s == some x

/-- The DA matching: assignment after 6 rounds. -/
def DA (P : Profile) (T : Ties) (x : Student) : Option School := assigned (run P T 6) x

/-- The holder of `s` strictly outranks `x` at `s`. -/
def heldOutranks (T : Ties) (σ : State) (s : School) (x : Student) : Bool :=
  match σ.held s with
  | some y => decide (before (prio T s) y x)
  | none => false

/-- `x` with list `l` strictly prefers school `s` to the current outcome `cur`. -/
def wants (l : List School) (s : School) (cur : Option School) : Bool :=
  match cur with
  | some t => decide (before l s t)
  | none => l.contains s

/-! ## Semantics checks -/

theorem pref_strict_complete :
    ∀ (p : Pref) (s : School), s ∈ p.list ∧ p.list.length = 2 := by decide +kernel

theorem prio_strict_complete :
    ∀ (T : Ties) (s : School) (x : Student),
      x ∈ prio T s ∧ (prio T s).length = 3 ∧ pos (prio T s) (owner s) = 0 := by decide +kernel

/-- The draws are exactly the two strict orders of each tied class. -/
theorem tie_semantics :
    ∀ T : Ties,
      (before (prio T .A) .b .c ↔ T.atA = .fav) ∧ (before (prio T .A) .c .b ↔ T.atA = .unfav) ∧
      (before (prio T .B) .a .c ↔ T.atB = .fav) ∧ (before (prio T .B) .c .a ↔ T.atB = .unfav) := by
  decide +kernel

/-! ## DA: invariants, termination, stability -/

/-- At every round `n ≤ 6`: counters stay within the list; a held student is held by the school
of the latest application; every school already applied to either holds the student or holds
someone of strictly higher priority (rejections are justified and never undone). -/
theorem round_invariants :
    ∀ (P : Profile) (T : Ties) (n : Nat), n < 7 → ∀ (x : Student) (s : School),
      (run P T n).applied x ≤ (P.pref x).length ∧
      ((run P T n).held s = some x →
        1 ≤ (run P T n).applied x ∧ (P.pref x)[(run P T n).applied x - 1]? = some s) ∧
      (s ∈ (P.pref x).take ((run P T n).applied x) →
        (run P T n).held s = some x ∨ heldOutranks T (run P T n) s x = true) := by
  decide +kernel

theorem at_most_six_applications :
    ∀ (P : Profile) (T : Ties),
      (run P T 6).na + (run P T 6).nb + (run P T 6).nc ≤ 6 := by decide +kernel

/-- After 6 rounds nobody proposes any more. -/
theorem terminates :
    ∀ (P : Profile) (T : Ties) (x : Student), target P (run P T 6) x = none := by decide +kernel

theorem step_final :
    ∀ (P : Profile) (T : Ties), step P T (run P T 6) = run P T 6 := by decide +kernel

/-- The state after 6 rounds is the limit of the round process. -/
theorem run_stable (P : Profile) (T : Ties) (k : Nat) : run P T (6 + k) = run P T 6 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show step P T (run P T (6 + k)) = run P T 6
    rw [ih]
    exact step_final P T

/-- An unmatched student has applied to every school on the list. -/
theorem no_untried_unmatched :
    ∀ (P : Profile) (T : Ties) (x : Student),
      DA P T x = none → (run P T 6).applied x = (P.pref x).length := by decide +kernel

theorem DA_feasible :
    ∀ (P : Profile) (T : Ties) (x : Student) (s : School),
      (DA P T x = some s ↔ (run P T 6).held s = some x) ∧ (DA P T x = some s → s ∈ P.pref x) := by
  decide +kernel

/-- No blocking pair and no waste: whenever `x` prefers `s` to the own outcome, `s` holds a
student of strictly higher (tie-broken) priority. -/
theorem DA_stable :
    ∀ (P : Profile) (T : Ties) (x : Student) (s : School),
      wants (P.pref x) s (DA P T x) = true → heldOutranks T (run P T 6) s x = true := by
  decide +kernel

/-! ## The matching in closed form -/

/-- The owners swap schools exactly when both prefer trading and both draws are favourable. -/
theorem swap_iff :
    ∀ (P : Profile) (T : Ties),
      (DA P T .a = some .B ∧ DA P T .b = some .A) ↔
        (P.pa = .BA ∧ P.pb = .AB ∧ T.atA = .fav ∧ T.atB = .fav) := by decide +kernel

/-- Otherwise both owners keep their own school; `c` is unmatched in every case. -/
theorem DA_closed_form :
    ∀ (P : Profile) (T : Ties),
      DA P T .c = none ∧
      ((DA P T .a = some .B ∧ DA P T .b = some .A) ∨ (DA P T .a = some .A ∧ DA P T .b = some .B)) := by
  decide +kernel

/-! ## The two lotteries -/

def draws : List Draw := [.fav, .unfav]

/-- Regime 1: two independent uniform draws (uniform on this 4-element list). -/
def indep : List Ties := draws.flatMap fun dA => draws.map fun dB => ⟨dA, dB⟩

/-- Regime 2: one fair coin used at both schools (uniform on this 2-element list). -/
def coin : List Ties := draws.map fun d => ⟨d, d⟩

/-- Number of equally likely tie choices in `L` satisfying `E`; probability is
`count L E / L.length`. -/
def count (L : List Ties) (E : Ties → Bool) : Nat := (L.filter E).length

theorem lottery_sizes : indep.length = 4 ∧ coin.length = 2 := by decide +kernel

theorem indep_is_product : ∀ T : Ties, T ∈ indep := by decide +kernel

theorem coin_support : ∀ T : Ties, T ∈ coin ↔ T.atA = T.atB := by decide +kernel

/-- Both regimes have the same marginal at each school: each strict order of the tied class has
probability 1/2, and so does every pairwise priority comparison. -/
theorem marginals_preserved :
    ∀ (s : School) (d : Draw) (x y : Student),
      count indep (fun T => T.draw s == d) = 2 ∧ count coin (fun T => T.draw s == d) = 1 ∧
      count indep (fun T => decide (before (prio T s) x y)) * coin.length =
        count coin (fun T => decide (before (prio T s) x y)) * indep.length := by decide +kernel

/-! ## Stochastic welfare -/

def top (P : Profile) (x : Student) : Option School := (P.pref x).head?

def getsTop (P : Profile) (x : Student) (T : Ties) : Bool := DA P T x == top P x

def getsSeat (P : Profile) (x : Student) (T : Ties) : Bool := (DA P T x).isSome

def getsSchool (P : Profile) (x : Student) (s : School) (T : Ties) : Bool := DA P T x == some s

/-- Access is deterministic and identical in every profile and tie choice: exactly the two
owners are seated. -/
theorem access_deterministic :
    ∀ (P : Profile) (T : Ties) (x : Student), getsSeat P x T = (x != .c) := by decide +kernel

/-- Equal probability of receiving either seat under both regimes, for every profile and
student. -/
theorem access_equal :
    ∀ (P : Profile) (x : Student),
      count indep (getsSeat P x) * coin.length = count coin (getsSeat P x) * indep.length := by
  decide +kernel

/-- The coin weakly raises everyone's probability of the top choice in every profile. -/
theorem top_weakly_better :
    ∀ (P : Profile) (x : Student),
      count indep (getsTop P x) * coin.length ≤ count coin (getsTop P x) * indep.length := by
  decide +kernel

/-- The gain is strict exactly for the two owners in the profiles where both prefer trading. -/
theorem top_strictly_better_iff :
    ∀ (P : Profile) (x : Student),
      count indep (getsTop P x) * coin.length < count coin (getsTop P x) * indep.length ↔
        (P.pa = .BA ∧ P.pb = .AB ∧ x ≠ .c) := by decide +kernel

/-- Exact top-choice probabilities for each profile and student:
trading profiles give owners 1/4 (independent) versus 1/2 (coin); an owner whose top choice is
the own school gets it with probability 1; an owner who wants to trade with an unwilling partner
gets it with probability 0; `c` never gets a top choice. -/
theorem top_probabilities :
    ∀ (P : Profile) (x : Student),
      (P.pa = .BA ∧ P.pb = .AB ∧ x ≠ .c →
        count indep (getsTop P x) = 1 ∧ count coin (getsTop P x) = 1) ∧
      (¬ (P.pa = .BA ∧ P.pb = .AB) ∧ x ≠ .c ∧ top P x = some (if x = .a then .A else .B) →
        count indep (getsTop P x) = 4 ∧ count coin (getsTop P x) = 2) ∧
      (¬ (P.pa = .BA ∧ P.pb = .AB) ∧ x ≠ .c ∧ top P x ≠ some (if x = .a then .A else .B) →
        count indep (getsTop P x) = 0 ∧ count coin (getsTop P x) = 0) ∧
      (x = .c → count indep (getsTop P x) = 0 ∧ count coin (getsTop P x) = 0) := by
  decide +kernel

/-- A concrete strict-gain witness. -/
theorem strict_gain_witness :
    ∃ (P : Profile) (x : Student),
      count indep (getsTop P x) * coin.length < count coin (getsTop P x) * indep.length :=
  ⟨⟨.BA, .AB, .AB⟩, .a, by decide +kernel⟩

/-- Per-school assignment probabilities: outside the trading profiles the regimes coincide
school by school; in them only the owners' split between the two seats moves (1/4 to 1/2). -/
theorem school_probabilities :
    ∀ (P : Profile) (x : Student) (s : School),
      (¬ (P.pa = .BA ∧ P.pb = .AB ∧ x ≠ .c) →
        count indep (getsSchool P x s) * coin.length =
          count coin (getsSchool P x s) * indep.length) ∧
      (P.pa = .BA ∧ P.pb = .AB ∧ x ≠ .c →
        count indep (getsSchool P x s) = (if x = owner s then 3 else 1) ∧
        count coin (getsSchool P x s) = 1) := by
  decide +kernel

/-- The report of one student changes, leaving both other reports in place. -/
def revise (P : Profile) (x : Student) (r : Pref) : Profile :=
  match x with
  | .a => {P with pa := r}
  | .b => {P with pb := r}
  | .c => {P with pc := r}

/-- Truth-telling is optimal for each fixed choice of the two strict refinements. -/
theorem truthful :
    ∀ (P : Profile) (x : Student) (r : Pref) (T : Ties) (s : School),
      DA (revise P x r) T x = some s → wants (P.pref x) s (DA P T x) = false := by
  decide +kernel

/-- Restrictions of one common permutation to the two tied pairs. -/
def restrictOrder (l : List Student) : Ties :=
  ⟨if before l .b .c then .fav else .unfav, if before l .a .c then .fav else .unfav⟩

def single : List Ties :=
  [[Student.a, .b, .c], [.a, .c, .b], [.b, .a, .c], [.b, .c, .a],
   [.c, .a, .b], [.c, .b, .a]].map restrictOrder

/-- A single student lottery gives an intermediate probability, two out of six. -/
theorem common_order :
    ∀ (P : Profile) (x : Student),
      (P.pa = .BA ∧ P.pb = .AB ∧ x ≠ .c →
        count single (getsTop P x) = 2 ∧ single.length = 6) ∧
      count indep (getsTop P x) * single.length ≤ count single (getsTop P x) * indep.length ∧
      count single (getsTop P x) * coin.length ≤ count coin (getsTop P x) * single.length := by
  decide +kernel

end TieChoice

#print axioms TieChoice.Student
#print axioms TieChoice.School
#print axioms TieChoice.Pref
#print axioms TieChoice.Draw
#print axioms TieChoice.schools
#print axioms TieChoice.Pref.list
#print axioms TieChoice.Profile
#print axioms TieChoice.Profile.pref
#print axioms TieChoice.Ties
#print axioms TieChoice.Ties.draw
#print axioms TieChoice.pos
#print axioms TieChoice.before
#print axioms TieChoice.owner
#print axioms TieChoice.tied
#print axioms TieChoice.Draw.arrange
#print axioms TieChoice.prio
#print axioms TieChoice.State
#print axioms TieChoice.State.applied
#print axioms TieChoice.State.held
#print axioms TieChoice.State.isHeld
#print axioms TieChoice.target
#print axioms TieChoice.bump
#print axioms TieChoice.choose
#print axioms TieChoice.step
#print axioms TieChoice.init
#print axioms TieChoice.run
#print axioms TieChoice.assigned
#print axioms TieChoice.DA
#print axioms TieChoice.heldOutranks
#print axioms TieChoice.wants
#print axioms TieChoice.pref_strict_complete
#print axioms TieChoice.prio_strict_complete
#print axioms TieChoice.tie_semantics
#print axioms TieChoice.round_invariants
#print axioms TieChoice.at_most_six_applications
#print axioms TieChoice.terminates
#print axioms TieChoice.step_final
#print axioms TieChoice.run_stable
#print axioms TieChoice.no_untried_unmatched
#print axioms TieChoice.DA_feasible
#print axioms TieChoice.DA_stable
#print axioms TieChoice.swap_iff
#print axioms TieChoice.DA_closed_form
#print axioms TieChoice.draws
#print axioms TieChoice.indep
#print axioms TieChoice.coin
#print axioms TieChoice.count
#print axioms TieChoice.lottery_sizes
#print axioms TieChoice.indep_is_product
#print axioms TieChoice.coin_support
#print axioms TieChoice.marginals_preserved
#print axioms TieChoice.top
#print axioms TieChoice.getsTop
#print axioms TieChoice.getsSeat
#print axioms TieChoice.getsSchool
#print axioms TieChoice.access_deterministic
#print axioms TieChoice.access_equal
#print axioms TieChoice.top_weakly_better
#print axioms TieChoice.top_strictly_better_iff
#print axioms TieChoice.top_probabilities
#print axioms TieChoice.strict_gain_witness
#print axioms TieChoice.school_probabilities
#print axioms TieChoice.revise
#print axioms TieChoice.truthful
#print axioms TieChoice.restrictOrder
#print axioms TieChoice.single
#print axioms TieChoice.common_order
