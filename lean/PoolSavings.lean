import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum

/-!
# Alice's savings strategy in the pool game

The position has `a` unopened singletons, a multiset `M` of unopened non-singleton parts, and a
pool of `T` uncoloured vertices in opened parts.  A move eats one pool vertex, opens a singleton,
or opens a part of size `s` (adding `s - 1` to the pool).  Alice starts; play ends when every part
is open.  Bob may make every legal move.  Alice is restricted to the strategy `tau`.

The main result is `alice_saving`: every finished play has
`(Bob's eats) + delta A (oddCount M) ≤ hsum M`.
Both phases are proved here, so no second phase estimate is assumed.

Not formalized: the reduction identifying the game chromatic number of a complete multipartite
graph with the number of parts plus Bob's eats in this pool game.
-/

namespace PoolSavings

/-- `ceil(s/2) - 1`. -/
def h (s : ℕ) : ℕ := (s + 1) / 2 - 1

def hsum (M : Multiset ℕ) : ℕ := (M.map h).sum

/-- The number of odd parts. -/
def oddCount (M : Multiset ℕ) : ℕ := M.countP (fun s => s % 2 = 1)

/-- The claimed saving: two if `A ≤ odd - 1`, one if `A` is `odd` or `odd + 1`, else zero. -/
def delta (A odd : ℕ) : ℕ := if A + 1 ≤ odd then 2 else if A ≤ odd + 1 then 1 else 0

/-- A position with move counters.  The last five fields never influence which moves are allowed.
`x`, `y` count singletons opened by Alice and Bob, `o` odd parts opened by Bob, `lam` the
tokens (singletons or odd parts) opened by Bob while the pool is odd, and `b` Bob's eats. -/
structure State where
  alice : Bool
  a : ℕ
  M : Multiset ℕ
  T : ℕ
  x : ℕ
  y : ℕ
  o : ℕ
  lam : ℕ
  b : ℕ

inductive Move where
  | eat : Move
  | single : Move
  | part : ℕ → Move

def Finished (p : State) : Prop := p.a = 0 ∧ p.M = 0

/-- The rules, the same for both players. -/
def Legal (p : State) : Move → Prop
  | .eat => 0 < p.T ∧ ¬ Finished p
  | .single => 0 < p.a
  | .part s => s ∈ p.M

/-- Alice's strategy: open the last unopened part; otherwise, while singletons remain, eat if the
pool is nonempty and open a singleton if it is empty; once they are gone, open any part if
`T ≥ 2`, eat if `T = 1`, and if `T = 0` open a smallest odd part, or any part if none is odd. -/
def Tau (p : State) : Move → Prop
  | .eat => 2 ≤ p.a + p.M.card ∧ (0 < p.a ∨ p.T = 1)
  | .single => p.a + p.M.card = 1 ∨ p.T = 0
  | .part s => p.a = 0 ∧ (p.M.card = 1 ∨ 2 ≤ p.T ∨
      (p.T = 0 ∧ ((∀ r ∈ p.M, r % 2 = 0) ∨ (s % 2 = 1 ∧ ∀ r ∈ p.M, r % 2 = 1 → s ≤ r))))

def next (p : State) : Move → State
  | .eat => { p with alice := !p.alice, T := p.T - 1, b := p.b + if p.alice then 0 else 1 }
  | .single => { p with
      alice := !p.alice, a := p.a - 1
      x := p.x + if p.alice then 1 else 0
      y := p.y + if p.alice then 0 else 1
      lam := p.lam + if p.alice then 0 else p.T % 2 }
  | .part s => { p with
      alice := !p.alice, M := p.M.erase s, T := p.T + (s - 1)
      o := p.o + if p.alice then 0 else s % 2
      lam := p.lam + if p.alice then 0 else (if s % 2 = 1 then p.T % 2 else 0) }

/-- One move: any legal move for Bob, a legal move following `Tau` for Alice. -/
def Step (p q : State) : Prop :=
  ∃ mv, Legal p mv ∧ (p.alice = true → Tau p mv) ∧ q = next p mv

def Reach : State → State → Prop := Relation.ReflTransGen Step

def start (A : ℕ) (M : Multiset ℕ) : State := ⟨true, A, M, 0, 0, 0, 0, 0, 0⟩

/-- The pool part of the potential: `floor(T/2)` before Alice, `ceil(T/2)` before Bob. -/
def poolTerm (p : State) : ℕ := if p.alice then p.T / 2 else (p.T + 1) / 2

/-- One in class X (Bob to move and `T` even, or Alice to move and `T` odd), zero in class Y. -/
def classX (p : State) : ℕ := if p.alice then p.T % 2 else 1 - p.T % 2

/-- First phase invariants. -/
structure PhaseOne (A odd H : ℕ) (p : State) : Prop where
  sizes : ∀ s ∈ p.M, 3 ≤ s
  singles : p.x + p.y + p.a = A
  odds : p.o + oddCount p.M = odd
  /-- Lemma A: eats plus potential plus losses is constant. -/
  potential : p.b + (hsum p.M + poolTerm p) + p.lam = H
  /-- Lemma B: the token switch balance. -/
  balance : p.o + p.y + classX p = p.x + 2 * p.lam
  /-- Fact (2), in the form preserved by every move. -/
  tail : 0 < p.a → p.M = 0 → p.y = 0 →
    2 ≤ p.a ∨ (if p.alice then 2 ≤ p.T else p.T = 0)

/-- Bound for Bob's future eats once all singletons are open. -/
def future (p : State) : ℕ :=
  if p.M.card = 0 then 0
  else if p.alice then
    if 2 ≤ p.T then p.M.card - 1
    else if p.T = 1 then p.M.card - 2
    else if 3 ≤ p.M.card ∧ 3 ∈ p.M then p.M.card - 2
    else p.M.card - 1
  else if p.T = 0 then p.M.card - 2
  else if p.T = 2 then max (p.M.card - 1) 1
  else p.M.card

theorem hsum_cons (s : ℕ) (N : Multiset ℕ) : hsum (s ::ₘ N) = h s + hsum N := by
  simp [hsum]

theorem oddCount_cons (s : ℕ) (N : Multiset ℕ) :
    oddCount (s ::ₘ N) = oddCount N + s % 2 := by
  unfold oddCount
  rw [Multiset.countP_cons]
  split_ifs <;> omega

theorem card_le_hsum (M : Multiset ℕ) (hM : ∀ s ∈ M, 3 ≤ s) : M.card ≤ hsum M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s N ih =>
    have h1 := hM s (Multiset.mem_cons_self s N)
    have h2 := ih (fun r hr => hM r (Multiset.mem_cons_of_mem hr))
    rw [hsum_cons, Multiset.card_cons]
    unfold h
    omega

theorem oddCount_le_card (M : Multiset ℕ) : oddCount M ≤ M.card := Multiset.countP_le_card _ _

/-- If an odd part is present and none is a triple, there is one extra unit of potential. -/
theorem card_lt_hsum (M : Multiset ℕ) (hM : ∀ s ∈ M, 3 ≤ s) (h3 : 3 ∉ M)
    (ho : 0 < oddCount M) : M.card + 1 ≤ hsum M := by
  obtain ⟨s, hs, hodd⟩ := Multiset.countP_pos.mp ho
  obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hs
  have h1 := hM s hs
  have h2 := card_le_hsum N (fun r hr => hM r (Multiset.mem_cons_of_mem hr))
  have h4 : s ≠ 3 := fun e => h3 (e ▸ hs)
  rw [hsum_cons, Multiset.card_cons]
  unfold h
  omega

theorem phaseOne_start (A : ℕ) (M : Multiset ℕ) (hM : ∀ s ∈ M, 3 ≤ s) (h0 : M ≠ 0) :
    PhaseOne A (oddCount M) (hsum M) (start A M) := by
  constructor <;> simp_all [start, poolTerm, classX]

/-- Every first phase move preserves the invariants, including the move opening the last
singleton.  The sole exclusion is Alice finishing the game by rule 1 (ending E3). -/
theorem phaseOne_step {A odd H : ℕ} {p q : State} (hp : PhaseOne A odd H p) (ha : 0 < p.a)
    (hE3 : ¬ (p.alice = true ∧ p.a = 1 ∧ p.M = 0)) (hs : Step p q) : PhaseOne A odd H q := by
  obtain ⟨mv, hl, ht, rfl⟩ := hs
  obtain ⟨al, a, M, T, x, y, o, lam, b⟩ := p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  simp only at h1 h2 h3 h4 h5 h6 ha hE3
  cases mv with
  | eat =>
    have hT : 0 < T := hl.1
    cases al
    · simp only [poolTerm, classX, Bool.false_eq_true, ite_false] at h4 h5 h6
      constructor <;> simp only [next, poolTerm, classX, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false]
      · exact h1
      · omega
      · exact h3
      · omega
      · omega
      · intro u v w
        have := h6 u v w
        omega
    · have hc := (ht rfl).1
      simp only at hc
      simp only [poolTerm, classX, ite_true] at h4 h5 h6
      constructor <;> simp only [next, poolTerm, classX, Bool.not_true, Bool.false_eq_true,
        ite_true, ite_false]
      · exact h1
      · omega
      · exact h3
      · omega
      · omega
      · intro u v w
        subst v
        simp only [Multiset.card_zero] at hc
        omega
  | single =>
    cases al
    · simp only [poolTerm, classX, Bool.false_eq_true, ite_false] at h4 h5 h6
      constructor <;> simp only [next, poolTerm, classX, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false]
      · exact h1
      · omega
      · omega
      · omega
      · omega
      · intro u v w
        omega
    · have hc := ht rfl
      simp only [Tau] at hc
      have hT : T = 0 := by
        rcases hc with hc | hc
        · exact absurd ⟨rfl, by omega, Multiset.card_eq_zero.mp (by omega)⟩ hE3
        · exact hc
      subst T
      simp only [poolTerm, classX, ite_true] at h4 h5 h6
      constructor <;> simp only [next, poolTerm, classX, Bool.not_true, Bool.false_eq_true,
        ite_true, ite_false]
      · exact h1
      · omega
      · omega
      · omega
      · omega
      · intro u v w
        exact Or.inr trivial
  | part s =>
    cases al
    · have hm : s ∈ M := hl
      have hs3 := h1 s hm
      obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hm
      rw [oddCount_cons] at h3
      simp only [hsum_cons, h, poolTerm, classX, Bool.false_eq_true, ite_false] at h4 h5 h6
      constructor <;> simp only [next, poolTerm, classX, Bool.not_false, Bool.false_eq_true,
        ite_true, ite_false, Multiset.erase_cons_head]
      · exact fun r hr => h1 r (Multiset.mem_cons_of_mem hr)
      · omega
      · omega
      · split_ifs <;> omega
      · split_ifs <;> omega
      · intro u v w
        omega
    · have hc := (ht rfl).1
      simp only at hc
      omega

/-- Endings E1 and E2 with parts left, and E2 with none left: the remaining potential plus the
losses pays for Bob's future eats and the claimed saving. -/
theorem ending_saving {A odd H : ℕ} {q : State} (hq : PhaseOne A odd H q) (ha : q.a = 0)
    (hB : q.alice = false → q.T = 0 ∧ q.M ≠ 0)
    (hA : q.alice = true → 1 ≤ q.y ∧ (q.T % 2 = 1 → 1 ≤ q.lam)) :
    q.b + future q + delta A odd ≤ H := by
  obtain ⟨al, a, M, T, x, y, o, lam, b⟩ := q
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hq
  simp only at h1 h2 h3 h4 h5 ha hB hA
  have hh := card_le_hsum M h1
  have ho := oddCount_le_card M
  cases al
  · obtain ⟨hT, hM⟩ := hB rfl
    have hc : M.card ≠ 0 := fun e => hM (Multiset.card_eq_zero.mp e)
    subst hT
    simp only [poolTerm, classX, Bool.false_eq_true, ite_false] at h4 h5
    simp only [future, delta, Bool.false_eq_true, ite_false, ite_true, hc]
    split_ifs <;> omega
  · obtain ⟨hy, hlam⟩ := hA rfl
    simp only [poolTerm, classX, ite_true] at h4 h5
    simp only [future, delta, ite_true]
    by_cases h33 : 3 ∈ M
    · simp only [h33, and_true]
      split_ifs <;> omega
    · simp only [h33, and_false, ite_false]
      by_cases hodd : 0 < oddCount M
      · have := card_lt_hsum M h1 h33 hodd
        split_ifs <;> omega
      · split_ifs <;> omega

/-- Ending E3: Alice opens the final singleton with nothing else unopened. -/
theorem final_singleton_saving {A odd H : ℕ} {p : State} (hp : PhaseOne A odd H p)
    (ht : p.alice = true) (ha : p.a = 1) (hM : p.M = 0) : p.b + delta A odd ≤ H := by
  obtain ⟨al, a, M, T, x, y, o, lam, b⟩ := p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  simp only at h1 h2 h3 h4 h5 h6 ht ha hM
  subst ht ha hM
  simp only [poolTerm, classX, ite_true, hsum, oddCount, Multiset.map_zero, Multiset.sum_zero,
    Multiset.countP_zero] at h3 h4 h5 h6
  have h7 : y = 0 → 2 ≤ T := fun hy => by
    have := h6 (by omega) trivial hy
    omega
  change b + delta A odd ≤ H
  unfold delta
  split_ifs <;> omega

/-- Lemma C: in the second phase, Bob's eats plus `future` never increases. -/
theorem future_step {p q : State} (hp : ∀ s ∈ p.M, 3 ≤ s) (ha : p.a = 0) (hs : Step p q) :
    q.b + future q ≤ p.b + future p := by
  obtain ⟨mv, hl, ht, rfl⟩ := hs
  obtain ⟨al, a, M, T, x, y, o, lam, b⟩ := p
  simp only at hp ha
  subst ha
  cases mv with
  | eat =>
    obtain ⟨hT, hf⟩ := hl
    simp only at hT
    have hc : M.card ≠ 0 := fun e => hf ⟨rfl, Multiset.card_eq_zero.mp e⟩
    cases al
    · simp only [next, future, hc, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
      split_ifs <;> omega
    · have hc2 := ht rfl
      simp only [Tau] at hc2
      have hT1 : T = 1 := by omega
      subst hT1
      simp [next, future, hc]
  | single => exact absurd hl (lt_irrefl 0)
  | part s =>
    have hm : s ∈ M := hl
    have hs3 := hp s hm
    cases al
    · obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem hm
      have e1 : future (next ⟨false, 0, s ::ₘ N, T, x, y, o, lam, b⟩ (.part s)) ≤
          N.card - 1 := by
        have h2 : 2 ≤ T + (s - 1) := by omega
        by_cases hk : N.card = 0
        · simp [next, future, hk]
        · simp only [next, future, Multiset.erase_cons_head, hk, h2, Bool.not_false,
            ite_true, ite_false, le_refl]
      have e2 : N.card - 1 ≤ future ⟨false, 0, s ::ₘ N, T, x, y, o, lam, b⟩ := by
        by_cases h0 : T = 0
        · simp [future, h0]
        · by_cases h2 : T = 2
          · simp [future, h2]
          · simp [future, h0, h2]; omega
      change b + _ ≤ b + _
      omega
    · have hc := (ht rfl).2
      simp only at hc
      have key : T = 0 → 3 ≤ M.card → 3 ∈ M → s = 3 := by
        intro h0 h1 h2
        rcases hc with hc | hc | ⟨-, hc | hc⟩
        · omega
        · omega
        · have := hc 3 h2
          omega
        · have := hc.2 3 h2 (by norm_num)
          omega
      have hcard : M.card = (M.erase s).card + 1 := (Multiset.card_erase_add_one hm).symm
      have hc1 : M.card = 1 ∨ 2 ≤ T ∨ T = 0 := by tauto
      simp only [next, future, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      split_ifs <;> first | omega | (have := key (by omega) (by tauto) (by tauto); omega)

theorem sizes_step {p q : State} (hp : ∀ s ∈ p.M, 3 ≤ s) (hs : Step p q) :
    ∀ s ∈ q.M, 3 ≤ s := by
  obtain ⟨mv, -, -, rfl⟩ := hs
  cases mv with
  | eat => exact hp
  | single => exact hp
  | part r => exact fun s hs => hp s (Multiset.mem_of_mem_erase hs)

theorem second_phase_step_a {p q : State} (ha : p.a = 0) (hs : Step p q) : q.a = 0 := by
  obtain ⟨mv, -, -, rfl⟩ := hs
  cases mv <;> simp [next, ha]

/-- The second phase estimate along an arbitrary play.  `future p` specializes to C0-C3. -/
theorem second_phase_estimate {p q : State} (hp : ∀ s ∈ p.M, 3 ≤ s) (ha : p.a = 0)
    (hr : Reach p q) : q.b ≤ p.b + future p := by
  have key : (∀ s ∈ q.M, 3 ≤ s) ∧ q.a = 0 ∧ q.b + future q ≤ p.b + future p := by
    induction hr with
    | refl => exact ⟨hp, ha, le_rfl⟩
    | tail _ hs ih =>
      exact ⟨sizes_step ih.1 hs, second_phase_step_a ih.2.1 hs,
        (future_step ih.1 ih.2.1 hs).trans ih.2.2⟩
  omega

/-- The move leaving the first phase, in all three endings. -/
theorem exit_saving {A odd H : ℕ} {p q : State} (hp : PhaseOne A odd H p) (ha : 0 < p.a)
    (hs : Step p q) (hq : q.a = 0) : q.b + future q + delta A odd ≤ H := by
  by_cases hE3 : p.alice = true ∧ p.a = 1 ∧ p.M = 0
  · have h1 := final_singleton_saving hp hE3.1 hE3.2.1 hE3.2.2
    obtain ⟨mv, hl, ht, rfl⟩ := hs
    cases mv with
    | eat => simp only [next] at hq; omega
    | single => simpa [next, future, hE3.1, hE3.2.2] using h1
    | part s => simp only [next] at hq; omega
  · have hinv := phaseOne_step hp ha hE3 hs
    obtain ⟨mv, hl, ht, rfl⟩ := hs
    obtain ⟨al, a, M, T, x, y, o, lam, b⟩ := p
    simp only at ha hE3
    cases mv with
    | eat => simp only [next] at hq; omega
    | part s => simp only [next] at hq; omega
    | single =>
      apply ending_saving hinv hq
      · intro hal
        cases al
        · simp [next] at hal
        · have hc := ht rfl
          simp only [Tau] at hc
          simp only [next] at hq ⊢
          have hM : M ≠ 0 := fun e => hE3 ⟨rfl, by omega, e⟩
          have : M.card ≠ 0 := fun e => hM (Multiset.card_eq_zero.mp e)
          exact ⟨by omega, hM⟩
      · intro hal
        cases al
        · simp only [next, Bool.false_eq_true, ite_false]
          omega
        · simp [next] at hal

/-- First phase invariants under arbitrary play: they hold at every reachable position with an
unopened singleton; afterwards the saving has been secured. -/
theorem reach_invariant (A : ℕ) (M : Multiset ℕ) (hA : 1 ≤ A) (hM : ∀ s ∈ M, 3 ≤ s)
    (h0 : M ≠ 0) {q : State} (hr : Reach (start A M) q) :
    (0 < q.a → PhaseOne A (oddCount M) (hsum M) q) ∧
    (q.a = 0 → q.b + future q + delta A (oddCount M) ≤ hsum M) := by
  have key : (∀ s ∈ q.M, 3 ≤ s) ∧ (0 < q.a → PhaseOne A (oddCount M) (hsum M) q) ∧
      (q.a = 0 → q.b + future q + delta A (oddCount M) ≤ hsum M) := by
    induction hr with
    | refl =>
      refine ⟨hM, fun _ => phaseOne_start A M hM h0, fun e => ?_⟩
      simp only [start] at e
      omega
    | @tail p q _ hs ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      refine ⟨sizes_step i1 hs, fun hq => ?_, fun hq => ?_⟩
      · have hp : 0 < p.a := by
          by_contra hn
          have := second_phase_step_a (by omega) hs
          omega
        refine phaseOne_step (i2 hp) hp ?_ hs
        rintro ⟨e1, e2, e3⟩
        obtain ⟨mv, hl, ht, rfl⟩ := hs
        cases mv with
        | eat =>
          have := (ht e1).1
          simp [e2, e3] at this
        | single => simp only [next] at hq; omega
        | part s =>
          have := (ht e1).1
          omega
      · by_cases hp : p.a = 0
        · have h1 := i3 hp
          have h2 := future_step i1 hp hs
          omega
        · exact exit_saving (i2 (by omega)) (by omega) hs hq
  exact key.2

/-- Main theorem: in every finished play against `Tau`, Bob eats at most `H - delta` times. -/
theorem alice_saving (A : ℕ) (M : Multiset ℕ) (hA : 1 ≤ A) (hM : ∀ s ∈ M, 3 ≤ s) (h0 : M ≠ 0)
    {q : State} (hr : Reach (start A M) q) (hq : Finished q) :
    q.b + delta A (oddCount M) ≤ hsum M := by
  have := (reach_invariant A M hA hM h0 hr).2 hq.1
  omega

/-- `P = K + H`, with `P = A + sum ceil(s/2)` and `K = A + (number of non-singletons)`. -/
theorem parts_add_hsum (A : ℕ) (M : Multiset ℕ) (hM : ∀ s ∈ M, 3 ≤ s) :
    A + M.card + hsum M = A + (M.map (fun s => (s + 1) / 2)).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [hsum]
  | cons s N ih =>
    have h1 := hM s (Multiset.mem_cons_self s N)
    have h2 := ih (fun r hr => hM r (Multiset.mem_cons_of_mem hr))
    rw [hsum_cons, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    unfold h
    omega

/-- The colour count `K + (Bob's eats)` is at most `P - delta`. -/
theorem colour_count_bound (A : ℕ) (M : Multiset ℕ) (hA : 1 ≤ A) (hM : ∀ s ∈ M, 3 ≤ s)
    (h0 : M ≠ 0) {q : State} (hr : Reach (start A M) q) (hq : Finished q) :
    (A + M.card + q.b) + delta A (oddCount M) ≤ A + (M.map (fun s => (s + 1) / 2)).sum := by
  have h1 := alice_saving A M hA hM h0 hr hq
  have h2 := parts_add_hsum A M hM
  omega

/-- Neither player is ever stuck: `Tau` always offers Alice a legal move, and Bob has one too. -/
theorem exists_step (p : State) (hp : ¬ Finished p) : ∃ q, Step p q := by
  suffices ∃ mv, Legal p mv ∧ (p.alice = true → Tau p mv) by
    obtain ⟨mv, h1, h2⟩ := this
    exact ⟨_, mv, h1, h2, rfl⟩
  by_cases ha : p.a = 0
  · have hM : p.M ≠ 0 := fun e => hp ⟨ha, e⟩
    have hc : 0 < p.M.card := Multiset.card_pos.mpr hM
    obtain ⟨s, hs⟩ := Multiset.exists_mem_of_ne_zero hM
    by_cases h1 : p.M.card = 1 ∨ 2 ≤ p.T
    · exact ⟨.part s, hs, fun _ => ⟨ha, by tauto⟩⟩
    · by_cases hT : p.T = 1
      · exact ⟨.eat, ⟨by omega, hp⟩, fun _ => ⟨by omega, Or.inr hT⟩⟩
      · have hT0 : p.T = 0 := by omega
        by_cases he : ∀ r ∈ p.M, r % 2 = 0
        · exact ⟨.part s, hs, fun _ => ⟨ha, Or.inr (Or.inr ⟨hT0, Or.inl he⟩)⟩⟩
        · push Not at he
          have hex : ∃ r, r ∈ p.M ∧ r % 2 = 1 := by
            obtain ⟨r, h2, h3⟩ := he
            exact ⟨r, h2, by omega⟩
          classical
          have hf := Nat.find_spec hex
          exact ⟨.part (Nat.find hex), hf.1, fun _ => ⟨ha, Or.inr (Or.inr ⟨hT0,
            Or.inr ⟨hf.2, fun r h4 h5 => Nat.find_min' hex ⟨h4, h5⟩⟩⟩)⟩⟩
  · by_cases h1 : p.a + p.M.card = 1 ∨ p.T = 0
    · exact ⟨.single, Nat.pos_of_ne_zero ha, fun _ => h1⟩
    · exact ⟨.eat, ⟨by omega, hp⟩, fun _ => ⟨by omega, Or.inl (by omega)⟩⟩

/-- Uncoloured vertices. -/
def remaining (p : State) : ℕ := p.a + p.M.sum + p.T

/-- Every move colours one vertex, so all plays are finite. -/
theorem remaining_step {p q : State} (hp : ∀ s ∈ p.M, 3 ≤ s) (hs : Step p q) :
    remaining q + 1 = remaining p := by
  obtain ⟨mv, hl, -, rfl⟩ := hs
  cases mv with
  | eat =>
    have : 0 < p.T := hl.1
    simp only [remaining, next]
    omega
  | single =>
    have : 0 < p.a := hl
    simp only [remaining, next]
    omega
  | part s =>
    have hm : s ∈ p.M := hl
    have h1 := hp s hm
    have h2 := Multiset.sum_erase hm
    simp only [remaining, next]
    omega

end PoolSavings

#print axioms PoolSavings.h
#print axioms PoolSavings.hsum
#print axioms PoolSavings.oddCount
#print axioms PoolSavings.delta
#print axioms PoolSavings.State
#print axioms PoolSavings.Move
#print axioms PoolSavings.Finished
#print axioms PoolSavings.Legal
#print axioms PoolSavings.Tau
#print axioms PoolSavings.next
#print axioms PoolSavings.Step
#print axioms PoolSavings.Reach
#print axioms PoolSavings.start
#print axioms PoolSavings.poolTerm
#print axioms PoolSavings.classX
#print axioms PoolSavings.PhaseOne
#print axioms PoolSavings.future
#print axioms PoolSavings.hsum_cons
#print axioms PoolSavings.oddCount_cons
#print axioms PoolSavings.card_le_hsum
#print axioms PoolSavings.oddCount_le_card
#print axioms PoolSavings.card_lt_hsum
#print axioms PoolSavings.phaseOne_start
#print axioms PoolSavings.phaseOne_step
#print axioms PoolSavings.ending_saving
#print axioms PoolSavings.final_singleton_saving
#print axioms PoolSavings.future_step
#print axioms PoolSavings.sizes_step
#print axioms PoolSavings.second_phase_step_a
#print axioms PoolSavings.second_phase_estimate
#print axioms PoolSavings.exit_saving
#print axioms PoolSavings.reach_invariant
#print axioms PoolSavings.alice_saving
#print axioms PoolSavings.parts_add_hsum
#print axioms PoolSavings.colour_count_bound
#print axioms PoolSavings.exists_step
#print axioms PoolSavings.remaining
#print axioms PoolSavings.remaining_step
