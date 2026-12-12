import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Range

/-! Two copies of the metric. All lengths are doubled. -/
noncomputable section
namespace FiveCenters

inductive Pt
  | b
  | o (a : Bool)
  | z (a : Bool) (j : ℕ)
  | x (a : Bool) (i : ℕ)
  deriving DecidableEq

open Pt

def Valid (m : ℕ) : Pt → Prop
  | b | o _ => True
  | z _ j => j ≤ m + 1
  | x _ i => i ≤ m

def Site (m : ℕ) : Pt → Prop
  | b | o _ => True
  | z _ j => j ≤ m + 1
  | x _ _ => False

def far (m : ℕ) := 200 * (m + 2)

def rad (j : ℕ) := 2 * j + 2

def xz (i j : ℕ) := rad j + if j < i then 3 else 0

def d (m : ℕ) : Pt → Pt → ℕ
  | b, b => 0
  | b, _ | _, b => far m
  | o a, o c => if a = c then 0 else far m
  | o a, z c j | z c j, o a => if a = c then rad j + 2 else far m
  | o a, x c _ | x c _, o a => if a = c then 2 else far m
  | z a j, z c l => if a = c then (if j = l then 0 else rad j + rad l) else far m
  | x a i, x c l => if a = c then (if i = l then 0 else 4) else far m
  | x a i, z c j | z c j, x a i => if a = c then xz i j else far m

end FiveCenters
end

noncomputable section
namespace FiveCenters
open Pt

theorem d_zero {m : ℕ} (p q : Pt) : d m p q = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [d, far, xz, rad] <;>
    split_ifs <;> simp_all [eq_comm]

theorem d_symm {m : ℕ} (p q : Pt) : d m p q = d m q p := by
  cases p <;> cases q <;> simp [d, eq_comm, Nat.add_comm]

private def branch : Pt → Option Bool
  | b => none
  | o a | z a _ | x a _ => some a

private theorem different {m : ℕ} {p q : Pt} (h : branch p ≠ branch q) :
    d m p q = far m := by
  cases p <;> cases q <;> simp_all [branch, d, eq_comm]

-- Each choice of costs bounds distances from above within a branch.
-- At a given midpoint, one choice also bounds each incident leg from below.
private def cost (t : Bool) : Pt → ℕ
  | b => 0
  | o _ => 2
  | z _ j => if t then rad j else rad j + 2
  | x _ _ => if t then 4 else 2

private def atX : Pt → Bool
  | x _ _ => true
  | _ => false

private theorem upper {m : ℕ} {p q : Pt} (h : branch p = branch q) (t : Bool) :
    d m p q ≤ cost t p + cost t q := by
  cases p <;> cases q <;> simp_all [branch, d, cost, xz] <;>
    split_ifs <;> omega

private theorem lower {m : ℕ} {p q : Pt} (h : branch p = branch q) (hne : p ≠ q) :
    cost (atX q) p ≤ d m p q := by
  cases p <;> cases q <;> simp_all [branch, d, cost, atX, xz, rad]
  split_ifs <;> omega

private theorem bounded {m : ℕ} {p : Pt} (hp : Valid m p) :
    cost false p ≤ 100 * (m + 2) := by
  cases p <;> simp [Valid, cost, rad] at * <;> omega

private theorem le_far {m : ℕ} {p q : Pt} (hp : Valid m p) (hq : Valid m q) :
    d m p q ≤ far m := by
  by_cases h : branch p = branch q
  · apply (upper h false).trans
    have := bounded hp
    have := bounded hq
    unfold far
    omega
  · exact le_of_eq (different h)

theorem d_triangle {m : ℕ} {p q r : Pt} (hp : Valid m p) (hq : Valid m q)
    (hr : Valid m r) : d m p r ≤ d m p q + d m q r := by
  -- Only the endpoints need bounds on their indices.
  have _midpoint := hq
  by_cases h : branch p = branch q
  · by_cases k : branch r = branch q
    · by_cases e : p = q
      · subst p
        exact Nat.le_add_left _ _
      by_cases f : r = q
      · subst r
        exact Nat.le_add_right _ _
      rw [d_symm q r]
      exact (upper (h.trans k.symm) (atX q)).trans (Nat.add_le_add (lower h e) (lower k f))
    · rw [d_symm q r, different k]
      exact (le_far hp hr).trans (Nat.le_add_left _ _)
  · rw [different h]
    exact (le_far hp hr).trans (Nat.le_add_right _ _)

private theorem paired_range (f : Bool → ℕ → Pt) (n : ℕ) :
    Set.Finite {p : Pt | ∃ a i, i ≤ n ∧ f a i = p} := by
  refine ((Set.finite_range (fun i : Fin (n + 1) => f false i.val)).union
    (Set.finite_range (fun i : Fin (n + 1) => f true i.val))).subset ?_
  rintro p ⟨a, i, hi, rfl⟩
  cases a
  · exact Or.inl ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  · exact Or.inr ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩

theorem valid_finite (m : ℕ) : Set.Finite {p : Pt | Valid m p} := by
  refine (((Set.finite_singleton b).union (Set.finite_range o)).union
    ((paired_range z (m + 1)).union (paired_range x m))).subset ?_
  intro p hp
  cases p with
  | b => exact Or.inl (Or.inl rfl)
  | o a => exact Or.inl (Or.inr ⟨a, rfl⟩)
  | z a j => exact Or.inr (Or.inl ⟨a, j, hp, rfl⟩)
  | x a i => exact Or.inr (Or.inr ⟨a, i, hp, rfl⟩)

#print axioms d_zero
#print axioms d_symm
#print axioms d_triangle
#print axioms valid_finite

end FiveCenters
end

/-! A population is a list of individual arrivals, newest first. A winning
relation may record any collection of possible histories. At each history
there only needs to exist one acceptable continuation for each arrival. -/
noncomputable section
namespace FiveCenters
open Pt
open scoped Classical

def cnt (V : List Pt) (P : Pt → Prop) : ℕ :=
  (V.filter (fun p => decide (P p))).length

def atPt (V : List Pt) (p : Pt) := cnt V (· = p)

def Core (a : Bool) (p : Pt) := ∃ i, p = x a i

def Wants (m : ℕ) (A : ℝ) (C : Finset Pt) (y p : Pt) :=
  ∀ t ∈ C, A * (d m p y : ℝ) < d m p t

def Fair (m : ℕ) (A : ℝ) (V : List Pt) (C : Finset Pt) :=
  ∀ y, Site m y → 5 * cnt V (Wants m A C y) < V.length

def Inside (m : ℕ) (T : Finset Pt) (y : Pt) (r : ℕ) (p : Pt) :=
  d m p y ≤ r ∧ ∀ t ∈ T, t ≠ y → r < d m p t

def Protected (m : ℕ) (V : List Pt) (T : Finset Pt) (y : Pt) :=
  ∃ r, V.length ≤ 5 * cnt V (Inside m T y r)

def Retains (m : ℕ) (V : List Pt) (T C : Finset Pt) :=
  ∀ y ∈ T, Protected m V T y → y ∈ C

def Update (m : ℕ) (A : ℝ) (V : List Pt) (C D : Finset Pt) :=
  D = C ∨ (¬ Fair m A V C ∧ ∃ y, Site m y ∧ D ⊆ insert y C ∧ Retains m V (insert y C) D)

structure Winning (m : ℕ) (A : ℝ) (S : List Pt → Finset Pt → Prop) : Prop where
  fair : ∀ {V C}, S V C → Fair m A V C
  size : ∀ {V C}, S V C → C.card = 5
  sites : ∀ {V C}, S V C → ∀ y ∈ C, Site m y
  react : ∀ {V C}, S V C → ∀ p, Valid m p →
    ∃ D, S (p :: V) D ∧ Update m A (p :: V) C D

def mainZ (u : Bool → ℕ) (a : Bool) := z a (u a)
def nextZ (u : Bool → ℕ) (a : Bool) := z a (u a + 1)
def extra (u : Bool → ℕ) : Option Bool → Pt
  | none => b
  | some a => z a (u a - 1)

def four (u : Bool → ℕ) : Finset Pt :=
  {mainZ u false, nextZ u false, mainZ u true, nextZ u true}

def team (u : Bool → ℕ) (e : Option Bool) := insert (extra u e) (four u)

def inc (u : Bool → ℕ) (a c : Bool) := if c = a then u c + 1 else u c

def Ready (e : Option Bool) (a : Bool) := e ≠ some a

structure Layout (m : ℕ) (u : Bool → ℕ) (e : Option Bool) : Prop where
  bound : ∀ c, u c ≤ m
  pred : ∀ c, e = some c → 0 < u c

def Moving (m : ℕ) (u : Bool → ℕ) (e : Option Bool) :=
  ∀ c, Ready e c → u c < m

structure Good (m g : ℕ) (u : Bool → ℕ) (e : Option Bool) (V : List Pt) : Prop where
  layout : Layout m u e
  positive : 0 < g
  total : V.length = 5 * g
  valid : ∀ p ∈ V, Valid m p
  origin : ∀ c, o c ∉ V
  core : ∀ c, cnt V (Core c) = g
  fixed : ∀ c, x c 0 ∈ V
  small : ∀ t, Site m t → t ∉ team u e → atPt V t < g
  future : ∀ c j, u c + 1 < j → z c j ∉ V

def seeds : List Pt := [b, z false 0, z false 1, z true 0, z true 1]

end FiveCenters
end

/-! Counting labelled voters, including coincident locations. -/
noncomputable section
namespace FiveCenters
open Pt
open scoped Classical

variable {V W : List Pt} {P Q : Pt → Prop} {p : Pt}

@[simp] theorem cnt_nil (P : Pt → Prop) : cnt [] P = 0 := rfl

theorem cnt_cons (p : Pt) (V : List Pt) (P : Pt → Prop) :
    cnt (p :: V) P = cnt V P + if P p then 1 else 0 := by
  by_cases hp : P p <;> simp [cnt, hp]

theorem cnt_append (V W : List Pt) (P : Pt → Prop) :
    cnt (V ++ W) P = cnt V P + cnt W P := by
  simp [cnt]

theorem cnt_repeat (n : ℕ) (p : Pt) (P : Pt → Prop) :
    cnt (List.replicate n p) P = if P p then n else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, cnt_cons, ih]
    split <;> omega

theorem cnt_le (V : List Pt) (P : Pt → Prop) : cnt V P ≤ V.length :=
  List.length_filter_le _ _

theorem cnt_mono (h : ∀ p ∈ V, P p → Q p) : cnt V P ≤ cnt V Q := by
  induction V with
  | nil => simp
  | cons p V ih =>
    have h1 := h p (by simp)
    have h2 := ih (fun q hq => h q (by simp [hq]))
    rw [cnt_cons, cnt_cons]
    split_ifs <;> first | omega | tauto

theorem cnt_lt (h : ∀ p ∈ V, P p → Q p) (hp : p ∈ V) (hp' : ¬ P p) (hq : Q p) :
    cnt V P < cnt V Q := by
  induction V with
  | nil => simp at hp
  | cons q V ih =>
    have h1 := h q (by simp)
    have h2 : ∀ x ∈ V, P x → Q x := fun x hx => h x (by simp [hx])
    rw [cnt_cons, cnt_cons]
    rcases List.mem_cons.mp hp with hq'|hp
    · subst q
      have := cnt_mono h2
      simp [hp', hq, Nat.lt_succ_of_le this]
    · have := ih h2 hp
      split_ifs <;> first | omega | tauto

theorem atPt_zero (hp : p ∉ V) : atPt V p = 0 := by
  have := cnt_mono (V := V) (P := (· = p)) (Q := fun _ => False) (by
    intro y hy h
    exact hp (h ▸ hy))
  simpa [atPt, cnt] using this

theorem cnt_pos (hp : p ∈ V) (hq : P p) : 0 < cnt V P := by
  have := cnt_lt (P := fun _ => False) (Q := P) (V := V) (by simp) hp (by simp) hq
  exact Nat.zero_lt_of_lt this

theorem Winning.quiet {m : ℕ} {A : ℝ} {C : Finset Pt} {S : List Pt → Finset Pt → Prop}
    (w : Winning m A S) (hs : S V C) (hv : Valid m p)
    (hf : Fair m A (p :: V) C) : S (p :: V) C := by
  obtain ⟨D, hd, rfl | ⟨hn, _⟩⟩ := w.react hs p hv
  · exact hd
  · exact (hn hf).elim

#print axioms cnt_mono
#print axioms cnt_lt
#print axioms Winning.quiet

end FiveCenters
end

/-! Sufficient conditions for preserving protected sites under deletion and
greedy capture. Voters at the same point may be assigned or captured separately. -/
noncomputable section
namespace FiveCenters
open Pt

variable {m n : ℕ} {V W : List Pt} {T D : Finset Pt} {y : Pt}

private theorem perm_count (h : V.Perm W) (P : Pt → Prop) : cnt V P = cnt W P :=
  (h.filter _).length_eq

/-- Each pair records a voter and a nearest site, with arbitrary tie breaking. -/
def NearestAssignment (m : ℕ) (V : List Pt) (T : Finset Pt) (A : List (Pt × Pt)) :=
  V.Perm (A.map Prod.fst) ∧
  ∀ e ∈ A, e.2 ∈ T ∧ ∀ t ∈ T, d m e.1 e.2 ≤ d m e.1 t

theorem inside_le_load {A : List (Pt × Pt)} (h : NearestAssignment m V T A)
    (hy : y ∈ T) (s : ℕ) :
    cnt V (Inside m T y s) ≤ atPt (A.map Prod.snd) y := by
  obtain ⟨hV, hA⟩ := h
  rw [perm_count hV, atPt]
  clear hV
  induction A with
  | nil => simp
  | cons e A ih =>
    obtain ⟨he, hnear⟩ := hA e List.mem_cons_self
    have forced : Inside m T y s e.1 → e.2 = y := by
      intro hp
      by_contra hne
      exact (hp.2 _ he hne).not_ge ((hnear y hy).trans hp.1)
    rw [List.map_cons, List.map_cons, cnt_cons, cnt_cons]
    apply Nat.add_le_add (ih (fun f hf => hA f (List.mem_cons_of_mem _ hf)))
    split_ifs <;> first | omega | tauto

/-- A deletion may use any assignment in which the dropped site is below quota. -/
theorem retains_lsc
    (drop : ∀ y ∈ T, y ∉ D → ∃ A, NearestAssignment m V T A ∧
      5 * atPt (A.map Prod.snd) y < V.length) :
    Retains m V T D := by
  rintro y hy ⟨s, hs⟩
  by_contra hmiss
  obtain ⟨A, hA, hsmall⟩ := drop y hy hmiss
  exact hsmall.not_ge (hs.trans (Nat.mul_le_mul_left 5 (inside_le_load hA hy s)))

/-- The quota uses the original population n. Only sites omitted from the
final result need a bound at smaller radii. This allows ties at the capture
radius, repeated captures at an open site, and arbitrary completion. -/
inductive GCTrace (m n : ℕ) (T D : Finset Pt) : List Pt → Prop where
  | stop {W : List Pt} (small : 5 * W.length < n) : GCTrace m n T D W
  | capture {W R L : List Pt} {a : Pt} {r : ℕ}
      (split : W.Perm (R ++ L)) (ha : a ∈ T) (kept : a ∈ D)
      (taken : ∀ p ∈ R, d m p a ≤ r)
      (earlier : ∀ y ∈ T, y ∉ D → ∀ s < r, 5 * cnt W (fun p => d m p y ≤ s) < n)
      (rest : GCTrace m n T D L) : GCTrace m n T D W

theorem GCTrace.omitted (h : GCTrace m n T D W) (hy : y ∈ T) (hmiss : y ∉ D) (s : ℕ) :
    5 * cnt W (Inside m T y s) < n := by
  induction h with
  | @stop W small =>
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 5 (cnt_le W _)) small
  | @capture W R L a r split ha kept taken earlier _ ih =>
    by_cases hsr : s < r
    · have sub : cnt W (Inside m T y s) ≤ cnt W (fun p => d m p y ≤ s) :=
        cnt_mono (fun _ _ hp => hp.1)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 5 sub) (earlier y hy hmiss s hsr)
    · have hne : a ≠ y := fun h => hmiss (h ▸ kept)
      have zero : cnt R (Inside m T y s) ≤ cnt R (fun _ => False) := by
        apply cnt_mono
        intro p hp hi
        exact (hi.2 a ha hne).not_ge ((taken p hp).trans (le_of_not_gt hsr))
      have empty : cnt R (Inside m T y s) = 0 := by
        simpa [cnt] using zero
      rwa [perm_count split, cnt_append, empty, zero_add]

theorem retains_gc (h : GCTrace m V.length T D V) : Retains m V T D := by
  rintro y hy ⟨s, hs⟩
  by_contra hmiss
  exact (h.omitted hy hmiss s).not_ge hs

#print axioms inside_le_load
#print axioms retains_lsc
#print axioms GCTrace.omitted
#print axioms retains_gc

end FiveCenters
end

noncomputable section
namespace FiveCenters
open Pt

variable {m : ℕ} {u : Bool → ℕ} {e : Option Bool} {a c : Bool} {D : Finset Pt}

theorem main_mem (u : Bool → ℕ) (e : Option Bool) (c : Bool) : mainZ u c ∈ team u e := by
  cases c <;> simp [team, four]

theorem next_mem (u : Bool → ℕ) (e : Option Bool) (c : Bool) : nextZ u c ∈ team u e := by
  cases c <;> simp [team, four]

private theorem four_card (u : Bool → ℕ) : (four u).card = 4 := by
  rw [four, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals simp [mainZ, nextZ]

theorem team_card (l : Layout m u e) : (team u e).card = 5 := by
  rw [team, Finset.card_insert_of_notMem, four_card]
  cases e with
  | none => simp [extra, four, mainZ, nextZ]
  | some c =>
    have hc := l.pred c rfl
    cases c <;> simp [extra, four, mainZ, nextZ] <;> omega

theorem inc_bound (l : Layout m u e) (h : Moving m u e) (r : Ready e a) (c : Bool) :
    inc u a c ≤ m := by
  by_cases hc : c = a
  · subst c
    simpa [inc] using Nat.succ_le_of_lt (h a r)
  · simpa [inc, hc] using l.bound c

theorem inc_main (u : Bool → ℕ) (e : Option Bool) (a c : Bool) :
    mainZ (inc u a) c ∈ team u e := by
  by_cases hc : c = a
  · subst c
    simpa [mainZ, nextZ, inc] using next_mem u e a
  · simpa [mainZ, inc, hc] using main_mem u e c

theorem inc_wait (u : Bool → ℕ) (e : Option Bool) (a : Bool) :
    nextZ (inc u a) (!a) ∈ team u e := by
  simpa [nextZ, inc] using next_mem u e (!a)

private theorem extra_wait (u : Bool → ℕ) (r : Ready e a) :
    extra (inc u a) e = extra u e := by
  cases e with
  | none => rfl
  | some c =>
    have hc : c ≠ a := fun h => r (congrArg some h)
    simp [extra, inc, hc]

theorem pending_new (l : Layout m u e) (r : Ready e a) :
    nextZ (inc u a) a ∉ team u e := by
  rw [team, ← extra_wait u r, Finset.mem_insert]
  have hne : nextZ (inc u a) a ≠ extra (inc u a) e := by
    cases e with
    | none => simp [nextZ, extra]
    | some c =>
      have hc := l.pred c rfl
      simp [nextZ, extra, inc]
      intro he
      subst c
      simp
      omega
  intro h
  have hm := h.resolve_left hne
  cases a <;> simp [four, mainZ, nextZ, inc] at hm <;> omega

theorem advance_layout (l : Layout m u e) (h : Moving m u e) (r : Ready e a)
    (hc : D.card = 5) (hd : D ⊆ insert (nextZ (inc u a) a) (team u e))
    (hm : ∀ c, mainZ (inc u a) c ∈ D) (hn : ∀ c, nextZ (inc u a) c ∈ D) :
    ∃ f, Layout m (inc u a) f ∧ D = team (inc u a) f := by
  have finish (f : Option Bool) (lf : Layout m (inc u a) f) (hf : extra (inc u a) f ∈ D) :
      D = team (inc u a) f := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · simp [team, four, Finset.insert_subset_iff, hf, hm, hn]
    · rw [team_card lf, hc]
  by_cases he : extra u e ∈ D
  · have le : Layout m (inc u a) e := by
      refine ⟨inc_bound l h r, fun c ec => ?_⟩
      have hc' := l.pred c ec
      unfold inc
      split <;> omega
    exact ⟨e, le, finish e le (by rwa [extra_wait u r])⟩
  by_cases ha : mainZ u a ∈ D
  · have la : Layout m (inc u a) (some a) := by
      refine ⟨inc_bound l h r, fun c ac => ?_⟩
      cases Option.some.inj ac
      simp [inc]
    exact ⟨some a, la, finish _ la (by simpa [extra, inc, mainZ] using ha)⟩
  -- Without either old point, only the four required positions remain.
  have pool : D ⊆ insert (extra u e) (insert (mainZ u a) (four (inc u a))) := by
    apply hd.trans
    cases a <;> simp [team, four, Finset.insert_subset_iff, mainZ, nextZ, inc]
  have sub : D ⊆ four (inc u a) := by
    intro p hp
    rcases Finset.mem_insert.mp (pool hp) with rfl | hp'
    · contradiction
    rcases Finset.mem_insert.mp hp' with rfl | hp''
    · contradiction
    exact hp''
  have card := Finset.card_le_card sub
  rw [hc, four_card] at card
  omega

#print axioms main_mem
#print axioms next_mem
#print axioms team_card
#print axioms inc_bound
#print axioms inc_main
#print axioms inc_wait
#print axioms pending_new
#print axioms advance_layout

end FiveCenters
end

/-! An order-free description of the arrivals during one stage. -/
noncomputable section
namespace FiveCenters
open Pt
open scoped Classical

def Book (V W : List Pt) (w : Bool → ℕ) (a : Bool) (f t l p i j : ℕ) : Prop :=
  ∀ P, cnt W P = cnt V P +
    (if P (mainZ w false) then f else 0) +
    (if P (mainZ w true) then t else 0) +
    (if P (nextZ w (!a)) then l else 0) +
    (if P (nextZ w a) then p else 0) +
    (if P (x false (w false)) then i else 0) +
    (if P (x true (w true)) then j else 0)

def Full (g : ℕ) (V W : List Pt) (w : Bool → ℕ) (a : Bool) : Prop :=
  Book V W w a g g (15*g) (10*g) (9*g) (9*g)

theorem Book.size {V W : List Pt} {w : Bool → ℕ} {a : Bool} {f t l p i j : ℕ}
    (h : Book V W w a f t l p i j) :
    W.length = V.length + f + t + l + p + i + j := by
  simpa [cnt] using h (fun _ => True)

theorem Book.old {V W : List Pt} {w : Bool → ℕ} {a : Bool} {f t l p i j : ℕ}
    (h : Book V W w a f t l p i j) {q : Pt} (hq : q ∈ V) : q ∈ W := by
  by_contra hn
  have hp := cnt_pos (P := (· = q)) hq rfl
  have he := atPt_zero hn
  unfold atPt at he
  rw [h _] at he
  omega

theorem Book.mem {V W : List Pt} {w : Bool → ℕ} {a : Bool} {f t l p i j : ℕ}
    (h : Book V W w a f t l p i j) {q : Pt} (hq : q ∈ W) :
    q ∈ V ∨ (∃ c, q = mainZ w c) ∨ (∃ c, q = nextZ w c) ∨ (∃ c, q = x c (w c)) := by
  by_contra! hn
  have hp := cnt_pos (P := (· = q)) hq rfl
  have he := atPt_zero hn.1
  unfold atPt at he
  rw [h _, he] at hp
  rcases hn with ⟨_, hf, ht, hx⟩
  simp [Ne.symm (hf false), Ne.symm (hf true), Ne.symm (ht (!a)), Ne.symm (ht a),
    Ne.symm (hx false), Ne.symm (hx true)] at hp

theorem Book.core {V W : List Pt} {w : Bool → ℕ} {a : Bool} {f t l p i j : ℕ}
    (h : Book V W w a f t l p i j) (c : Bool) :
    cnt W (Core c) = cnt V (Core c) + if c then j else i := by
  cases c <;> simp [h _, Core, mainZ, nextZ]

#print axioms Book.mem
#print axioms Book.core

end FiveCenters
end

noncomputable section
namespace FiveCenters
open Pt

private theorem neighbors {u : Bool → ℕ} {e : Option Bool} {a : Bool}
    (r : Ready e a) {t : Pt} (ht : t ∈ insert (nextZ (inc u a) a) (team u e)) :
    t = b ∨ ∃ k j, t = z k j ∧ inc u a k ≤ j + 1 ∧ j ≤ inc u a k + 1 := by
  simp only [team, four, Finset.mem_insert, Finset.mem_singleton, mainZ, nextZ] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨_, _, rfl, by omega, le_rfl⟩
  · cases e with
    | none => exact Or.inl rfl
    | some k =>
      have hka : k ≠ a := fun h => r (congrArg some h)
      refine Or.inr ⟨k, u k - 1, rfl, ?_⟩
      simp only [inc, hka, ite_false]
      omega
  all_goals
    refine Or.inr ⟨_, _, rfl, ?_⟩
    unfold inc
    split <;> omega

theorem balls {m : ℕ} {u : Bool → ℕ} {e : Option Bool} {a : Bool}
    (l : Layout m u e) (h : Moving m u e) (r : Ready e a) (c : Bool) :
    let w := inc u a
    let T := insert (nextZ w a) (team u e)
    Inside m T (mainZ w c) (rad (w c)) (mainZ w c) ∧
    Inside m T (mainZ w c) (rad (w c)) (x c (w c)) ∧
    Inside m T (nextZ w c) 0 (nextZ w c) := by
  intro w T
  have hw : w c ≤ m := by
    by_cases hc : c = a
    · subst c
      have ha := h a r
      simp only [w, inc, ite_true]
      omega
    · simpa [w, inc, hc] using l.bound c
  have hf : rad (w c) < far m := by unfold rad far; omega
  have sep : ∀ t ∈ T,
      (t ≠ mainZ w c → rad (w c) < d m (mainZ w c) t ∧ rad (w c) < d m (x c (w c)) t) ∧
      (t ≠ nextZ w c → 0 < d m (nextZ w c) t) := by
    intro t ht
    rcases neighbors r ht with rfl | ⟨k, j, rfl, hlo, hhi⟩
    · simp [mainZ, nextZ, d, hf, show 0 < far m by omega]
    by_cases hk : k = c
    · subst k
      change w c ≤ j + 1 at hlo
      change j ≤ w c + 1 at hhi
      simp only [mainZ, nextZ, d, ite_true, xz, rad]
      constructor
      · intro hj
        split
        · subst j
          exact False.elim (hj rfl)
        · split <;> omega
      · intro hj
        split
        · subst j
          exact False.elim (hj rfl)
        · omega
    · simp [mainZ, nextZ, d, hk, Ne.symm hk, hf, show 0 < far m by omega]
  refine ⟨⟨?_, fun t ht hn => ((sep t ht).1 hn).1⟩,
    ⟨?_, fun t ht hn => ((sep t ht).1 hn).2⟩, ⟨?_, fun t ht => (sep t ht).2⟩⟩
  · simp [mainZ, d]
  · simp [mainZ, d, xz]
  · simp [nextZ, d]

#print axioms balls

end FiveCenters
end

noncomputable section
namespace FiveCenters
open Pt

private theorem selected_pair {m : ℕ} {u : Bool → ℕ} {e : Option Bool}
    (l : Layout m u e) (h : Moving m u e) (c : Bool) :
    ∃ j < m, z c j ∈ team u e ∧ z c (j + 1) ∈ team u e := by
  have main : z c (u c) ∈ team u e := by
    cases c <;> simp [team, four, mainZ]
  by_cases he : e = some c
  · have hu := l.pred c he
    have hb := l.bound c
    refine ⟨u c - 1, by omega, ?_, ?_⟩
    · simp [team, he, extra]
    · rwa [Nat.sub_add_cancel hu]
  · refine ⟨u c, h c he, main, ?_⟩
    cases c <;> simp [team, four, nextZ]

private theorem wants_lt {m r : ℕ} {A : ℝ} {C : Finset Pt} {p t y : Pt}
    (hA : (m : ℝ) ≤ A) (hw : Wants m A C y p) (ht : t ∈ C)
    (hcost : d m p t ≤ m * r) : d m p y < r := by
  have hlt : m * d m p y < d m p t := by
    have hle := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (d m p y))
    exact_mod_cast lt_of_le_of_lt hle (hw t ht)
  exact lt_of_not_ge fun hge => Nat.not_lt_of_ge
    (hcost.trans (Nat.mul_le_mul_left m hge)) hlt

private theorem x_cost {m i j : ℕ} (c : Bool) (hi : i ≤ m) (hj : j < m)
    {C : Finset Pt} (ht : z c j ∈ C) (ht' : z c (j + 1) ∈ C) :
    ∃ t ∈ C, d m (x c i) t ≤ m * (if i = 0 then 2 else 4) := by
  by_cases hzero : i = 0
  · refine ⟨_, ht, ?_⟩
    simp [d, xz, rad, hzero]
    omega
  by_cases hone : m = 1
  · refine ⟨_, ht', ?_⟩
    have hji : ¬ j + 1 < i := by omega
    simp [d, xz, rad, hzero, hji]
    omega
  · refine ⟨_, ht, ?_⟩
    simp [d, xz, rad, hzero]
    split <;> omega

theorem wants_cases {m : ℕ} {A : ℝ} {u : Bool → ℕ} {e : Option Bool} {y p : Pt}
    (hm : 0 < m) (hA : (m : ℝ) ≤ A) (l : Layout m u e) (h : Moving m u e)
    (hy : Site m y) (hp : Valid m p) (ho : ∀ c, p ≠ o c)
    (hw : Wants m A (team u e) y p) :
    p = y ∨ ∃ c i, y = o c ∧ p = x c i ∧ 0 < i := by
  cases p with
  | b =>
    obtain ⟨j, _, ht, _⟩ := selected_pair l h false
    have hlt := wants_lt (r := far m) hA hw ht (by
      simpa [d] using Nat.mul_le_mul_right (far m) hm)
    left
    cases y <;> simp [d] at hlt ⊢
  | o c => exact (ho c rfl).elim
  | z c i =>
    change i ≤ m + 1 at hp
    obtain ⟨j, hj, ht, _⟩ := selected_pair l h c
    have hlt := wants_lt (r := rad i + 2) hA hw ht (by
      have hi : rad i ≤ m * rad i := by simpa using Nat.mul_le_mul_right (rad i) hm
      rw [Nat.mul_add]
      simp [d]
      split
      · exact Nat.zero_le _
      · exact Nat.add_le_add hi (by unfold rad; omega))
    left
    cases y with
    | b => simp [d, far, rad] at hlt; omega
    | o a => simp [d, far, rad] at hlt; split at hlt <;> omega
    | z a k =>
      by_cases hca : c = a
      · by_cases hik : i = k
        · rw [hca, hik]
        · simp [d, hca, hik, rad] at hlt
      · simp [d, hca, far, rad] at hlt
        omega
    | x a k => exact hy.elim
  | x c i =>
    change i ≤ m at hp
    obtain ⟨j, hj, ht, ht'⟩ := selected_pair l h c
    obtain ⟨t, ht, hcost⟩ := x_cost c hp hj ht ht'
    have hlt := wants_lt hA hw ht hcost
    right
    cases y with
    | b => simp [d, far] at hlt; split at hlt <;> omega
    | o a =>
      by_cases hca : c = a
      · refine ⟨c, i, by rw [hca], rfl, ?_⟩
        simp [d, hca] at hlt
        split at hlt <;> omega
      · simp [d, Ne.symm hca, far] at hlt
        split at hlt <;> omega
    | z a k =>
      by_cases hca : c = a
      · simp [d, hca, xz, rad] at hlt
        split at hlt <;> split at hlt <;> omega
      · simp [d, hca, far] at hlt
        split at hlt <;> omega
    | x a k => exact hy.elim

#print axioms wants_cases
end FiveCenters
end
