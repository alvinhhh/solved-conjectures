import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A counterexample to MES completability

Chandak, Goel and Peters, *Proportional Aggregation of Preferences for Sequential
Decision Making*, JAIR 85 (2026), article 17. The example is their Figure 7.
https://dominik-peters.de/publications/perpetual-proportional-jair.pdf#page=27

Round indices start at zero. Menus and approval sets are finite subsets of a
common label type. Balances and caps are real. No tie-breaking order is fixed.
-/

namespace Temporal
open Finset
noncomputable section

variable {V C : Type} {T : ℕ}

structure Profile (V C : Type) (T : ℕ) where
  menu : Fin T → Finset C
  ballot : Fin T → V → Finset C

/-- §3.1 with the additional nonempty-ballot condition in §7. -/
def Valid (P : Profile V C T) : Prop :=
  Nonempty V ∧ 0 < T ∧ (∀ t, (P.menu t).Nonempty) ∧
    ∀ t i, (P.ballot t i).Nonempty ∧ P.ballot t i ⊆ P.menu t

variable [Fintype V] [DecidableEq C] (P : Profile V C T)

def price (V : Type) [Fintype V] (T : ℕ) : ℝ := (Fintype.card V : ℝ) / T

def payment (t : Fin T) (b : V → ℝ) (c : C) (ρ : ℝ) (i : V) : ℝ :=
  if c ∈ P.ballot t i then min (b i) ρ else 0

def raised (t : Fin T) (b : V → ℝ) (c : C) (ρ : ℝ) : ℝ :=
  ∑ i, payment P t b c ρ i

/-- §3.3.2. Minimize over all affordable alternative/cap pairs. -/
def Affordable (t : Fin T) (b : V → ℝ) (c : C) (ρ : ℝ) : Prop :=
  c ∈ P.menu t ∧ 0 ≤ ρ ∧ price V T ≤ raised P t b c ρ

def Step (t : Fin T) (b : V → ℝ) (c : C) (ρ : ℝ) (next : V → ℝ) : Prop :=
  Affordable P t b c ρ ∧
  (∀ d σ, Affordable P t b d σ → ρ ≤ σ) ∧
  ∀ i, next i = b i - payment P t b c ρ i

/-- Only indices strictly below stop store decisions and caps. Balance j
is the balance after j decisions. Unused entries are unconstrained. -/
structure Trace (V C : Type) (T : ℕ) where
  stop : ℕ
  decision : Fin T → C
  cap : Fin T → ℝ
  balance : ℕ → V → ℝ

def Run (r : Trace V C T) : Prop :=
  r.stop ≤ T ∧ r.balance 0 = (fun _ => 1) ∧
  (∀ t : Fin T, t.val < r.stop →
    Step P t (r.balance t.val) (r.decision t) (r.cap t) (r.balance (t.val + 1))) ∧
  (∀ t : Fin T, t.val = r.stop → ∀ c ρ, ¬ Affordable P t (r.balance r.stop) c ρ)

def Completes (r : Trace V C T) (D : Fin T → C) : Prop :=
  (∀ t, D t ∈ P.menu t) ∧ ∀ t, t.val < r.stop → D t = r.decision t

/-- Definitions 3.2 and 3.6. K witnesses k distinct rounds of agreement.
Cross-multiplication avoids rounding the group-size threshold. -/
def Cohesive (S : Finset V) (K : Finset (Fin T)) (ℓ : ℕ) : Prop :=
  S.Nonempty ∧ K.Nonempty ∧ ℓ * Fintype.card V ≤ K.card * S.card ∧
  ∀ t ∈ K, ∃ c ∈ P.menu t, ∀ i ∈ S, c ∈ P.ballot t i

open scoped Classical in
def hits (D : Fin T → C) (S : Finset V) : Finset (Fin T) :=
  univ.filter fun t => ∃ i ∈ S, D t ∈ P.ballot t i

def PJR (D : Fin T → C) : Prop :=
  ∀ S K ℓ, Cohesive P S K ℓ → ℓ ≤ (hits P D S).card

def JR (D : Fin T → C) : Prop :=
  ∀ S K, Cohesive P S K 1 → ∃ i ∈ S, ∃ t, D t ∈ P.ballot t i

theorem PJR.jr {D : Fin T → C} (h : PJR P D) : JR P D := by
  classical
  intro S K hSK
  obtain ⟨t, ht⟩ := card_pos.mp (h S K 1 hSK)
  obtain ⟨i, hi, hv⟩ := (mem_filter.mp ht).2
  exact ⟨i, hi, t, hv⟩

/-- Even the choice of an MES run (including all tie breaks) is existential. -/
def AlwaysCompletable : Prop :=
  ∀ (V C : Type) [Fintype V] [DecidableEq C] (T : ℕ) (P : Profile V C T),
    Valid P → ∃ r D, Run P r ∧ Completes P r D ∧ PJR P D

namespace Figure7
abbrev Voter := Fin 70 ⊕ Fin 30

inductive Alt where
  | a | b | c | personal (j : Fin 30)
  deriving DecidableEq

open Alt

def vote (t : Fin 10) : Voter → Alt
  | .inl _ => if t.val < 7 then a else c
  | .inr j => if t.val < 7 then b else personal j

def profile : Profile Voter Alt 10 where
  menu t := if t.val < 7 then {a, b} else insert c (univ.image personal)
  ballot t i := {vote t i}

theorem valid : Valid profile := by
  refine ⟨⟨.inl 0⟩, by decide, ?_, ?_⟩
  · intro t
    by_cases ht : t.val < 7
    · exact ⟨a, by simp [profile, ht]⟩
    · exact ⟨c, by simp [profile, ht]⟩
  · intro t i
    refine ⟨singleton_nonempty _, singleton_subset_iff.mpr ?_⟩
    cases i <;> by_cases ht : t.val < 7 <;> simp [profile, vote, ht]

theorem voters : Fintype.card Voter = 100 := by
  simp [Voter, Fintype.card_sum]

theorem cost : price Voter 10 = 10 := by
  norm_num [price, voters]

def funds (k : ℕ) : Voter → ℝ
  | .inl _ => 1 - (k : ℝ) / 7
  | .inr _ => 1

theorem raised_a (t : Fin 10) (ht : t.val < 7) (ρ : ℝ) :
    raised profile t (funds t.val) a ρ = 70 * min (1 - (t.val : ℝ) / 7) ρ := by
  simp [raised, Fintype.sum_sum_type, payment, profile, vote, ht, funds, nsmul_eq_mul]

theorem raised_b (t : Fin 10) (ht : t.val < 7) (ρ : ℝ) :
    raised profile t (funds t.val) b ρ = 30 * min 1 ρ := by
  simp [raised, Fintype.sum_sum_type, payment, profile, vote, ht, funds, nsmul_eq_mul]

theorem remaining (t : Fin 10) (ht : t.val < 7) :
    (1 : ℝ) / 7 ≤ 1 - (t.val : ℝ) / 7 := by
  have h : (t.val : ℝ) ≤ 6 := by exact_mod_cast (show t.val ≤ 6 by omega)
  linarith

theorem exact_price (t : Fin 10) (ht : t.val < 7) :
    raised profile t (funds t.val) a (1/7) = price Voter 10 := by
  rw [raised_a t ht, min_eq_right (remaining t ht), cost]
  norm_num

theorem affordable_a (t : Fin 10) (ht : t.val < 7) :
    Affordable profile t (funds t.val) a (1/7) :=
  ⟨by simp [profile, ht], by norm_num, (exact_price t ht).ge⟩

theorem cap_bound (t : Fin 10) (ht : t.val < 7) {d : Alt} {ρ : ℝ}
    (h : Affordable profile t (funds t.val) d ρ) :
    (1 : ℝ)/7 ≤ ρ ∧ (ρ ≤ 1/7 → d = a) := by
  obtain ⟨hm, _, hp⟩ := h
  rw [cost] at hp
  simp [profile, ht] at hm
  rcases hm with rfl | rfl
  · rw [raised_a t ht] at hp
    exact ⟨by linarith [min_le_right (1 - (t.val : ℝ) / 7) ρ], fun _ => rfl⟩
  · rw [raised_b t ht] at hp
    have hb : 1/3 ≤ ρ := by linarith [min_le_right (1 : ℝ) ρ]
    exact ⟨by linarith, fun hρ => by exfalso; linarith⟩

theorem step (t : Fin 10) (ht : t.val < 7) :
    Step profile t (funds t.val) a (1/7) (funds (t.val + 1)) := by
  refine ⟨affordable_a t ht, fun _ _ h => (cap_bound t ht h).1, ?_⟩
  rintro (i | j)
  · have hmin := min_eq_right (remaining t ht)
    simp only [one_div] at hmin
    simp [funds, payment, profile, vote, ht, hmin]
    linarith
  · simp [funds, payment, profile, vote, ht]

theorem forced_step (t : Fin 10) (ht : t.val < 7) {d : Alt} {ρ : ℝ} {next : Voter → ℝ}
    (h : Step profile t (funds t.val) d ρ next) :
    d = a ∧ ρ = 1/7 ∧ next = funds (t.val + 1) := by
  have upper := h.2.1 a _ (affordable_a t ht)
  obtain ⟨lower, ha⟩ := cap_bound t ht h.1
  obtain rfl := ha upper
  obtain rfl := le_antisymm upper lower
  exact ⟨rfl, rfl, funext fun i => (h.2.2 i).trans ((step t ht).2.2 i).symm⟩

/-- In every late round c has only exhausted supporters. Each private
alternative has one supporter, with at most one unit to spend. -/
theorem blocked (t : Fin 10) (ht : ¬ t.val < 7) (d : Alt) (ρ : ℝ) :
    ¬ Affordable profile t (funds 7) d ρ := by
  rintro ⟨hm, hρ, hp⟩
  rw [cost] at hp
  simp [profile, ht] at hm
  rcases hm with rfl | ⟨j, rfl⟩
  · norm_num [raised, Fintype.sum_sum_type, payment, profile, vote, ht, funds,
      min_eq_left hρ] at hp
  · simp [raised, Fintype.sum_sum_type, payment, profile, vote, ht, funds] at hp

theorem initial : funds 0 = fun _ => 1 := by
  funext i
  cases i <;> simp [funds]

def trace : Trace Voter Alt 10 where
  stop := 7
  decision _ := a
  cap _ := 1/7
  balance := funds

theorem run : Run profile trace := by
  refine ⟨by decide, initial, fun t ht => step t ht, ?_⟩
  intro t ht
  change t.val = 7 at ht
  exact blocked t (by omega)

variable {r : Trace Voter Alt 10}

theorem balance_eq (h : Run profile r) (k : ℕ) (hk : k ≤ 7) (hr : k ≤ r.stop) :
    r.balance k = funds k := by
  induction k with
  | zero => exact h.2.1.trans initial.symm
  | succ k ih =>
    have s := h.2.2.1 ⟨k, by omega⟩ hr
    change Step profile _ (r.balance k) _ _ (r.balance (k+1)) at s
    rw [ih (by omega) (by omega)] at s
    exact (forced_step ⟨k, by omega⟩ (by simp; omega) s).2.2

theorem stop_eq (h : Run profile r) : r.stop = 7 := by
  rcases lt_trichotomy r.stop 7 with he | he | he
  · have hn := h.2.2.2 ⟨r.stop, by omega⟩ rfl a (1/7)
    rw [balance_eq h _ he.le le_rfl] at hn
    exact (hn (affordable_a _ he)).elim
  · exact he
  · have hs := (h.2.2.1 ⟨7, by decide⟩ he).1
    change Affordable profile _ (r.balance 7) _ _ at hs
    rw [balance_eq h 7 le_rfl he.le] at hs
    exact (blocked ⟨7, by decide⟩ (by decide) _ _ hs).elim

theorem forced (h : Run profile r) (t : Fin 10) (ht : t.val < 7) :
    r.decision t = a ∧ r.cap t = 1/7 ∧ r.balance (t.val + 1) = funds (t.val + 1) := by
  have hr : t.val < r.stop := by rw [stop_eq h]; exact ht
  have s := h.2.2.1 t hr
  rw [balance_eq h _ ht.le hr.le] at s
  exact forced_step t ht s

theorem completion_exists (h : Run profile r) : ∃ D, Completes profile r D := by
  refine ⟨fun t => if t.val < 7 then a else c, ?_, ?_⟩
  · intro t
    by_cases ht : t.val < 7 <;> simp [profile, ht]
  · intro t ht
    rw [stop_eq h] at ht
    simp [ht, (forced h t ht).1]

def early : Finset (Fin 10) := univ.filter fun t => t.val < 7
def late : Finset (Fin 10) := univ.filter fun t => ¬ t.val < 7

theorem early_card : early.card = 7 := by decide
theorem late_card : late.card = 3 := by decide

/-- Index the last 30 voters by their private alternatives. -/
def served (D : Fin 10 → Alt) : Finset (Fin 30) :=
  univ.filter fun j => personal j ∈ late.image D

def missed (D : Fin 10 → Alt) : Finset Voter :=
  (univ \ served D).image Sum.inr

theorem served_le (D : Fin 10 → Alt) : (served D).card ≤ 3 := by
  have hinj : Function.Injective personal := by
    intro i j hij
    exact Alt.personal.inj hij
  have sub : (served D).image personal ⊆ late.image D := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    exact (mem_filter.mp hj).2
  calc
    (served D).card = ((served D).image personal).card :=
      (card_image_of_injective _ hinj).symm
    _ ≤ (late.image D).card := card_le_card sub
    _ ≤ late.card := card_image_le
    _ = 3 := late_card

theorem missed_size (D : Fin 10 → Alt) : 27 ≤ (missed D).card := by
  rw [missed, card_image_of_injective _ Sum.inr_injective,
      card_sdiff_of_subset (subset_univ _), card_fin]
  have := served_le D
  omega

theorem agreement (D : Fin 10 → Alt) : Cohesive profile (missed D) early 1 := by
  have hs := missed_size D
  refine ⟨card_pos.mp (by omega), card_pos.mp (by rw [early_card]; decide), ?_, ?_⟩
  · rw [early_card, voters]
    omega
  · intro t ht
    have he : t.val < 7 := (mem_filter.mp ht).2
    refine ⟨b, by simp [profile, he], ?_⟩
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    simp [profile, vote, he]

variable {D : Fin 10 → Alt}

theorem rejected (h : Run profile r) (hd : Completes profile r D) :
    ∀ i ∈ missed D, ∀ t, D t ∉ profile.ballot t i := by
  intro i hi t
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  by_cases ht : t.val < 7
  · have hw := hd.2 t (by rw [stop_eq h]; exact ht)
    simp [profile, vote, ht, hw, (forced h t ht).1]
  · intro hw
    have heq : D t = personal j := by simpa [profile, vote, ht] using hw
    apply (mem_sdiff.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr
      ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩, heq⟩⟩

/-- The group is chosen *after* the entire decision sequence. -/
theorem missed_coalition (h : Run profile r) (hd : Completes profile r D) :
    ∃ S : Finset Voter, 27 ≤ S.card ∧ Cohesive profile S early 1 ∧
      ∀ i ∈ S, ∀ t, D t ∉ profile.ballot t i :=
  ⟨missed D, missed_size D, agreement D, rejected h hd⟩

theorem failure (h : Run profile r) (hd : Completes profile r D) :
    ¬ JR profile D ∧ ¬ PJR profile D := by
  obtain ⟨S, _, hagree, hmiss⟩ := missed_coalition h hd
  have noJR : ¬ JR profile D := by
    intro hj
    obtain ⟨i, hi, t, hv⟩ := hj S early hagree
    exact hmiss i hi t hv
  exact ⟨noJR, fun hp => noJR (PJR.jr profile hp)⟩

/-- A nonvacuous counterexample, independent of how any ties are resolved. -/
theorem counterexample :
    Valid profile ∧ (∃ r, Run profile r) ∧
    ∀ r, Run profile r → r.stop = 7 ∧ (∃ D, Completes profile r D) ∧
      ∀ D, Completes profile r D → ¬ JR profile D ∧ ¬ PJR profile D :=
  ⟨valid, ⟨trace, run⟩, fun _ h => ⟨stop_eq h, completion_exists h, fun _ hd => failure h hd⟩⟩

end Figure7

/-- Negative answer to the second open problem in §7 (p. 17:27). -/
theorem not_always_completable : ¬ AlwaysCompletable := by
  intro h
  obtain ⟨r, D, hr, hd, hp⟩ :=
    h Figure7.Voter Figure7.Alt 10 Figure7.profile Figure7.valid
  exact (Figure7.failure hr hd).2 hp

end
end Temporal

#print axioms Temporal.Figure7.counterexample
#print axioms Temporal.not_always_completable
