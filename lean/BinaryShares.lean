import Init

namespace BinaryShares

/-- The price domain can contain arbitrary intermediate prices. Only these
order and minimum laws and the order embedding of natural amounts are used. -/
structure Scale (α : Type) [LE α] [Min α] where
  amount : Nat → α
  reflects : ∀ {m n}, amount m ≤ amount n ↔ m ≤ n
  trans : ∀ {x y z : α}, x ≤ y → y ≤ z → x ≤ z
  left : ∀ x y : α, min x y ≤ x
  right : ∀ x y : α, min x y ≤ y
  pay : ∀ {x y : α}, y ≤ x → min x y = y

variable {α : Type} [LE α] [Min α] (s : Scale α)

/-- One voter approves every project and starts with the whole budget.
The balance stays integral since every payment equals the funded cost. -/
def Affordable (balance cost : Nat) (ρ : α) : Prop :=
  s.amount 0 ≤ ρ ∧ min (s.amount balance) ρ = s.amount cost

theorem bounds {b c : Nat} {ρ : α} (h : Affordable s b c ρ) :
    c ≤ b ∧ s.amount c ≤ ρ := by
  constructor
  · apply s.reflects.mp
    rw [← h.2]
    exact s.left _ _
  · rw [← h.2]
    exact s.right _ _

theorem atCost {b c : Nat} (h : c ≤ b) : Affordable s b c (s.amount c) :=
  ⟨s.reflects.mpr (Nat.zero_le _), s.pay (s.reflects.mpr h)⟩

inductive Project where
  | a₁ | a₂ | b₁ | b₂
  deriving DecidableEq

open Project

structure Game where
  cost : Project → Nat
  budget : Nat
  exactlyOne : Bool

variable (g : Game)

/-- A globally least affordable parameter, comparing all remaining projects. -/
def Chosen (b : Nat) (xs : List Project) (p : Project) : Prop :=
  ∃ ρ, Affordable s b (g.cost p) ρ ∧
    ∀ q ∈ xs, ∀ τ, Affordable s b (g.cost q) τ → ρ ≤ τ

theorem chosen_iff (b : Nat) (xs : List Project) (p : Project) :
    Chosen s g b xs p ↔ g.cost p ≤ b ∧ ∀ q ∈ xs, g.cost p ≤ g.cost q := by
  constructor
  · rintro ⟨ρ, hp, least⟩
    obtain ⟨hb, hr⟩ := bounds s hp
    refine ⟨hb, fun q hq => ?_⟩
    cases Nat.le_total (g.cost q) b with
    | inl h => exact s.reflects.mp (s.trans hr (least q hq _ (atCost s h)))
    | inr h => exact Nat.le_trans hb h
  · rintro ⟨hb, least⟩
    exact ⟨_, atCost s hb, fun q hq _ hq' =>
      s.trans (s.reflects.mpr (least q hq)) (bounds s hq').2⟩

/-- Complete MES runs. At a step, the equality in Affordable identifies
the payment with g.cost p. Stopping requires every price to fail. -/
def MES (b : Nat) (xs : List Project) : List Project → Prop
  | [] => ∀ p ∈ xs, ∀ ρ, ¬ Affordable s b (g.cost p) ρ
  | p :: ps => p ∈ xs ∧ Chosen s g b xs p ∧
      MES (b - g.cost p) (xs.erase p) ps

def fund (b : Nat) : List Project → List Project
  | [] => []
  | p :: ps => if g.cost p ≤ b then p :: fund (b - g.cost p) ps else []

/-- In strictly increasing cost order this scan realizes MES uniquely,
including its terminal balance test. -/
theorem fund_iff (xs : List Project)
    (sorted : xs.Pairwise (fun p q => g.cost p < g.cost q)) (b : Nat)
    (ys : List Project) : MES s g b xs ys ↔ ys = fund g b xs := by
  induction xs generalizing b ys with
  | nil => cases ys <;> simp [MES, fund]
  | cons p ps ih =>
    obtain ⟨lt, tail⟩ := List.pairwise_cons.mp sorted
    have low : ∀ q ∈ p :: ps, g.cost p ≤ g.cost q := by
      intro q h
      rcases List.mem_cons.mp h with rfl | h'
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (lt q h')
    by_cases fits : g.cost p ≤ b
    · have first (q : Project) :
          q ∈ p :: ps ∧ Chosen s g b (p :: ps) q ↔ q = p := by
        rw [chosen_iff]
        constructor
        · rintro ⟨hq, _, best⟩
          rcases List.mem_cons.mp hq with eq | h
          · exact eq
          · exact False.elim (Nat.not_le_of_lt (lt q h) (best p (by simp)))
        · rintro rfl
          exact ⟨by simp, fits, low⟩
      cases ys with
      | nil =>
        rw [fund, ite_eq_left fits, MES]
        constructor
        · intro stop
          exact False.elim (stop p (by simp) _ (atCost s fits))
        · intro h
          cases h
      | cons q qs =>
        rw [MES, ← and_assoc, first, fund, ite_eq_left fits, List.cons.injEq]
        exact and_congr_right fun eq => by
          subst q
          simpa using ih tail (b - g.cost p) qs
    · have fail : ∀ q ∈ p :: ps, ¬ g.cost q ≤ b :=
        fun q h le => fits (Nat.le_trans (low q h) le)
      cases ys with
      | nil =>
        simp only [fund, ite_eq_right fits, eq_self, iff_true, MES]
        exact fun q h _ a => fail q h (bounds s a).1
      | cons q qs =>
        simp only [fund, ite_eq_right fits, List.cons_ne_nil, iff_false, MES, chosen_iff]
        exact fun h => fail q h.1 h.2.1.1

/-- Each owner's two bits are the membership indicators of their projects. -/
abbrev Action := Bool × Bool

abbrev Legal (a : Action) : Prop :=
  (a.1 = true ∨ a.2 = true) ∧ (g.exactlyOne = true → a.1 ≠ a.2)

def projects := [a₁, b₁, a₂, b₂]

def submitted (a b : Action) : Project → Bool
  | a₁ => a.1
  | a₂ => a.2
  | b₁ => b.1
  | b₂ => b.2

def pool (a b : Action) := projects.filter (submitted a b)

theorem membership (a b : Action) (p : Project) :
    p ∈ pool a b ↔ submitted a b p = true := by
  have h : p ∈ projects := by cases p <;> decide
  simp [pool, h]

def outcome (a b : Action) := fund g g.budget (pool a b)

inductive Owner where
  | alice | bob
  deriving DecidableEq

open Owner

def owner : Project → Owner
  | a₁ | a₂ => alice
  | b₁ | b₂ => bob

def payoff (i : Owner) (a b : Action) : Nat :=
  ((outcome g a b).filter (fun p => decide (owner p = i))).map g.cost |>.sum

def Nash (a b : Action) : Prop :=
  Legal g a ∧ Legal g b ∧
  (∀ a', Legal g a' → payoff g alice a' b ≤ payoff g alice a b) ∧
  (∀ b', Legal g b' → payoff g bob a b' ≤ payoff g bob a b)

def moves : List Action := [(true, false), (false, true), (true, true)]

abbrev Escape (a b : Action) : Prop :=
  (∃ a' ∈ moves, Legal g a' ∧ payoff g alice a b < payoff g alice a' b) ∨
  (∃ b' ∈ moves, Legal g b' ∧ payoff g bob a b < payoff g bob a b')

def Solved : Prop :=
  (∀ p ∈ projects, 0 < g.cost p ∧ g.cost p ≤ g.budget) ∧
  projects.Pairwise (fun p q => g.cost p < g.cost q) ∧
  (∀ {β : Type} [LE β] [Min β] (prices : Scale β) (a b : Action) (ys : List Project),
    MES prices g g.budget (pool a b) ys ↔ ys = outcome g a b) ∧
  (∀ a b, Legal g a → Legal g b → Escape g a b) ∧
  ¬ ∃ a b, Nash g a b

theorem solve (positive : ∀ p ∈ projects, 0 < g.cost p ∧ g.cost p ≤ g.budget)
    (sorted : projects.Pairwise (fun p q => g.cost p < g.cost q))
    (escape : ∀ a b, Legal g a → Legal g b → Escape g a b) : Solved g := by
  refine ⟨positive, sorted, ?_, escape, ?_⟩
  · intro β _ _ prices a b ys
    exact fund_iff prices g (pool a b) (sorted.filter _) g.budget ys
  rintro ⟨a, b, ha, hb, na, nb⟩
  rcases escape a b ha hb with ⟨a', _, h, win⟩ | ⟨b', _, h, win⟩
  · exact Nat.not_le_of_lt win (na a' h)
  · exact Nat.not_le_of_lt win (nb b' h)

def unrestricted : Game :=
  ⟨fun | a₁ => 3 | a₂ => 5 | b₁ => 4 | b₂ => 6, 11, false⟩

def singleton : Game :=
  ⟨fun | a₁ => 1 | a₂ => 4 | b₁ => 3 | b₂ => 5, 6, true⟩

theorem unrestricted_solved : Solved unrestricted := by
  apply solve
  · decide
  · decide
  · rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> decide

theorem singleton_solved : Solved singleton := by
  apply solve
  · decide
  · decide
  · rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ <;> decide

end BinaryShares

#print axioms BinaryShares.Scale
#print axioms BinaryShares.Affordable
#print axioms BinaryShares.Project
#print axioms BinaryShares.Game
#print axioms BinaryShares.Chosen
#print axioms BinaryShares.MES
#print axioms BinaryShares.fund
#print axioms BinaryShares.Action
#print axioms BinaryShares.Legal
#print axioms BinaryShares.projects
#print axioms BinaryShares.submitted
#print axioms BinaryShares.pool
#print axioms BinaryShares.outcome
#print axioms BinaryShares.Owner
#print axioms BinaryShares.owner
#print axioms BinaryShares.payoff
#print axioms BinaryShares.Nash
#print axioms BinaryShares.moves
#print axioms BinaryShares.Escape
#print axioms BinaryShares.Solved
#print axioms BinaryShares.unrestricted
#print axioms BinaryShares.singleton
