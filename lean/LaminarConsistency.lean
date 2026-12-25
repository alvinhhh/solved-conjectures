import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Choose
import Mathlib.Data.Set.Insert

/-!
# Consistency on labelled subelectorates

Each label is a ballot type paired with a slot. A profile records which
slots are occupied, so the rule is free to depend on voter identities.
A blank electorate can be assigned no winners.
-/

noncomputable section
namespace LaminarConsistency
open Finset
open scoped Classical

abbrev Slot := Fin 5 × ℕ
abbrev Profile (B : Type) := B → Finset Slot
abbrev Rule (B W : Type) := Profile B → Set W

variable {B W : Type}

def mass (p : Profile B) (b : B) : ℕ := (p b).card
def joinP (p q : Profile B) (b : B) : Finset Slot := p b ∪ q b
def Apart (p q : Profile B) : Prop := ∀ b, Disjoint (p b) (q b)
def Consistent (R : Rule B W) : Prop :=
  ∀ p q, Apart p q → ∀ w, w ∈ R p → w ∈ R q → R (joinP p q) = R p ∩ R q

/-- A ballot count vector forces the indicated winner on every assignment of labels. -/
def Forces (R : Rule B W) (w : W) (n : B → ℕ) : Prop :=
  ∀ p, mass p = n → R p = {w}

theorem mass_join {p q : Profile B} (h : Apart p q) :
    mass (joinP p q) = mass p + mass q := by
  funext b
  exact card_union_of_disjoint (h b)

private theorem complete {R : Rule B W} (hc : Consistent R) {w : W}
    {p t : Profile B} (hp : w ∈ R p) (ht : ∀ b, p b ⊆ t b)
    {n : B → ℕ} (hn : Forces R w n) (hm : mass t = mass p + n) :
    R t = {w} := by
  let q : Profile B := fun b => t b \ p b
  have hq : R q = {w} := by
    apply hn
    funext b
    change (t b \ p b).card = n b
    rw [card_sdiff_of_subset (ht b)]
    have e := congrFun hm b
    change (t b).card = (p b).card + n b at e
    omega
  have hj : joinP p q = t := funext fun b => union_sdiff_of_subset (ht b)
  have h := hc p q (fun _ => disjoint_sdiff) w hp (by rw [hq]; exact Set.mem_singleton _)
  rw [hj, hq] at h
  exact h.trans (Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hp))

theorem Forces.add {R : Rule B W} (hc : Consistent R) {w : W} {u v : B → ℕ}
    (hu : Forces R w u) (hv : Forces R w v) : Forces R w (u + v) := by
  intro t ht
  have hsub (b : B) : ∃ s ⊆ t b, s.card = u b := by
    apply exists_subset_card_eq
    have hm := congrFun ht b
    change (t b).card = u b + v b at hm
    omega
  choose p hle hp using hsub
  have he : mass p = u := funext hp
  have hw : w ∈ R p := by rw [hu p he]; exact Set.mem_singleton _
  exact complete hc hw hle hv (by rw [he, ht])

theorem Forces.sum {R : Rule B W} (hc : Consistent R) {w : W} {I : Type}
    (s : Finset I) (hs : s.Nonempty) (f : I → B → ℕ)
    (hf : ∀ i ∈ s, Forces R w (f i)) : Forces R w (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h := hf a (mem_insert_self a s)
    by_cases hne : s.Nonempty
    · exact Forces.add hc h (ih hne fun i hi => hf i (mem_insert_of_mem hi))
    · rw [not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, add_zero]
      exact h

/-- Two distinct unique winners would be forced on a single labelled election. -/
theorem clash {R : Rule B W} (hc : Consistent R) {w z : W}
    {p q : Profile B} (hp : w ∈ R p) (hq : z ∈ R q)
    (nested : ∀ b, p b ⊆ q b ∨ q b ⊆ p b)
    {u v : B → ℕ} (hu : Forces R w u) (hv : Forces R z v)
    (bal : mass p + u = mass q + v) : w = z := by
  have fits (b : B) : (p b ∪ q b).card ≤ (mass p + u) b := by
    rcases nested b with h | h
    · rw [union_eq_right.mpr h, bal]
      exact Nat.le_add_right _ _
    · rw [union_eq_left.mpr h]
      exact Nat.le_add_right _ _
  choose t hsub ht using fun b => Infinite.exists_superset_card_eq _ _ (fits b)
  have e : mass t = mass p + u := funext ht
  have a := complete hc hp (t := t) (fun b => subset_union_left.trans (hsub b)) hu e
  have c := complete hc hq (t := t) (fun b => subset_union_right.trans (hsub b)) hv (e.trans bal)
  exact Set.singleton_injective (a.symm.trans c)

/-- Five pairs of two-way choices suffice, even when every tie is resolved differently. -/
theorem obstruction {R : Rule B W} (hc : Consistent R)
    (p q : Fin 5 → Profile B) (x y : Bool → W)
    (hne : ∀ a b, x a ≠ y b)
    (hp : ∀ i, ∃ a, x a ∈ R (p i)) (hq : ∀ i, ∃ b, y b ∈ R (q i))
    (dp : ∀ i j, i ≠ j → Apart (p i) (p j))
    (dq : ∀ i j, i ≠ j → Apart (q i) (q j))
    (nest : ∀ i j, i ≠ j → ∀ d, joinP (p i) (p j) d ⊆ joinP (q i) (q j) d ∨
                              joinP (q i) (q j) d ⊆ joinP (p i) (p j) d)
    (f : ∀ i j, i ≠ j → ∀ a b, ∃ u v, Forces R (x a) u ∧ Forces R (y b) v ∧
        mass (p i) + mass (p j) + u = mass (q i) + mass (q j) + v) : False := by
  choose g hg using hp
  choose h hh using hq
  obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (g i, h i))
    (by simp [Fintype.card_prod])
  obtain ⟨eg,eh⟩ := Prod.mk.inj e
  have hx : x (g i) ∈ R (p j) := eg.symm ▸ hg j
  have hy : y (h i) ∈ R (q j) := eh.symm ▸ hh j
  have hx' : x (g i) ∈ R (joinP (p i) (p j)) := by
    rw [hc _ _ (dp i j hij) _ (hg i) hx]
    exact ⟨hg i,hx⟩
  have hy' : y (h i) ∈ R (joinP (q i) (q j)) := by
    rw [hc _ _ (dq i j hij) _ (hh i) hy]
    exact ⟨hh i,hy⟩
  obtain ⟨u,v,hu,hv,hbal⟩ := f i j hij (g i) (h i)
  exact hne _ _ (clash hc hx' hy' (nest i j hij) hu hv
    (by rw [mass_join (dp i j hij), mass_join (dq i j hij), hbal]))

/-! ## Ballots and the five labelled pairs

A side is false for U and true for V. A core ballot adds X or Y,
an outer ballot adds one member of D, and a linked ballot adds one
member of X or Y and one of F. The remaining two types are singletons.
-/

inductive Ballot where
  | core (s : Bool)
  | outer (s : Bool) (d : Fin 19)
  | linked (s a : Bool) (f : Fin 11)
  | singleD (d : Fin 19)
  | singleF (f : Fin 11)

private def group (i : Fin 5) (n : ℕ) : Finset Slot := {i} ×ˢ range n
private def big : Finset Slot := (univ : Finset (Fin 5)) ×ˢ range 58905

private theorem group_sub {n m : ℕ} (i : Fin 5) (h : n ≤ m) :
    group i n ⊆ group i m := by
  intro z hz
  simp only [group, mem_product, mem_singleton, mem_range] at hz ⊢
  exact ⟨hz.1, lt_of_lt_of_le hz.2 h⟩

private theorem in_big (i : Fin 5) : group i 58905 ⊆ big := by
  intro z hz
  exact mem_product.mpr ⟨mem_univ _, (mem_product.mp hz).2⟩

private theorem separate {i j : Fin 5} (h : i ≠ j) (n m : ℕ) :
    Disjoint (group i n) (group j m) := by
  apply disjoint_left.mpr
  intro z hi hj
  exact h ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
    (mem_singleton.mp (mem_product.mp hj).1))

/-- The ten initial electorates. The scale for an initial mass unit is 32725. -/
def start (side : Bool) (i : Fin 5) : Profile Ballot
  | .core s => group i (if s = side then 294525 else 117810)
  | .outer s d =>
    if s = side then (if i.val = d.val then big else ∅)
    else (if i.val = d.val then ∅ else group i 58905)
  | .singleF _ => group i 32725
  | _ => ∅

theorem starts_apart (s : Bool) (i j : Fin 5) (h : i ≠ j) :
    Apart (start s i) (start s j) := by
  intro b
  cases b with
  | core t => exact separate h _ _
  | singleF f => exact separate h _ _
  | linked | singleD => simp [start]
  | outer t d =>
    have hij : i.val ≠ j.val := fun e => h (Fin.ext e)
    by_cases hi : i.val = d.val
    · have hj : j.val ≠ d.val := fun e => hij (hi.trans e.symm)
      by_cases e : t = s <;> simp [start, e, hi, hj]
    · by_cases hj : j.val = d.val
      · by_cases e : t = s <;> simp [start, e, hi, hj]
      · by_cases e : t = s <;> simp [start, e, hi, hj, separate h]

private theorem outer_comparable (i j : Fin 5) (d : Fin 19) :
    let a := (if i.val = d.val then big else ∅) ∪ (if j.val = d.val then big else ∅)
    let b := (if i.val = d.val then ∅ else group i 58905) ∪
             (if j.val = d.val then ∅ else group j 58905)
    a ⊆ b ∨ b ⊆ a := by
  by_cases hi : i.val = d.val <;> by_cases hj : j.val = d.val <;>
    simp [hi, hj, in_big]

theorem starts_nested (i j : Fin 5) (b : Ballot) :
    joinP (start false i) (start false j) b ⊆ joinP (start true i) (start true j) b ∨
    joinP (start true i) (start true j) b ⊆ joinP (start false i) (start false j) b := by
  cases b with
  | core s =>
    have h : group i 117810 ∪ group j 117810 ⊆ group i 294525 ∪ group j 294525 :=
      union_subset_union (group_sub i (by decide)) (group_sub j (by decide))
    cases s
    · exact Or.inr h
    · exact Or.inl h
  | outer s d =>
    cases s
    · exact outer_comparable i j d
    · exact (outer_comparable i j d).symm
  | linked | singleD | singleF => simp [joinP, start]

/-- The auxiliary schedule, represented by the rows containing each candidate. -/
structure Schedule (i j : Fin 5) where
  low : Fin 11 → Finset (Fin 935)
  u : Fin 19 → Finset (Fin 935)
  v : Fin 19 → Finset (Fin 935)
  low_count : ∀ f, (low f).card = 340
  u_count : ∀ d, (u d).card = if i.val = d.val ∨ j.val = d.val then 0 else 660
  v_count : ∀ d, (v d).card = if i.val = d.val ∨ j.val = d.val then 748 else 22

variable {i j : Fin 5}

/-- For each rotation, these are the actual numbers of voters (one unit is 105 voters).
    The Boolean a identifies the omitted X candidate and b the omitted Y candidate. -/
def row (m : Schedule i j) (side a b : Bool) (r : Fin 935) : Ballot → ℕ
  | .core s => if s = side then 0 else 378
  | .outer s d =>
    if s = side then (if r ∈ m.u d then 189 else 0)
    else (if r ∈ m.v d then 315 else 0)
  | .linked s c f =>
    if c = (if s then b else a) then 0
    else if s = side then (if r ∈ (m.low f)ᶜ then 216 else 0)
    else (if r ∈ m.low f then 378 else 0)
  | .singleD d => if r ∈ m.u d ∨ r ∈ m.v d then 0 else 105
  | .singleF _ => 0

private theorem sum_hits (s : Finset (Fin 935)) (n : ℕ) :
    (∑ t : Fin 935, if t ∈ s then n else 0) = s.card * n := by
  rw [← Finset.sum_filter]
  simp [Finset.sum_const]

theorem balance (h : i ≠ j) (m : Schedule i j) (a b : Bool) :
    mass (start false i) + mass (start false j) + (∑ r, row m false a b r) =
    mass (start true i) + mass (start true j) + (∑ r, row m true a b r) := by
  funext t
  simp only [Pi.add_apply, Finset.sum_apply]
  cases t with
  | core s =>
    cases s <;> simp [mass, start, group, row]
  | outer s d =>
    have hij : i.val ≠ j.val := fun e => h (Fin.ext e)
    by_cases hi : i.val = d.val
    · have hj : j.val ≠ d.val := fun e => hij (hi.trans e.symm)
      cases s <;> simp only [mass, start, row, Bool.false_eq_true, Bool.true_eq_false,
        ↓reduceIte, sum_hits, m.u_count, m.v_count] <;>
        simp [hi, hj, group, big, Finset.card_product]
    · by_cases hj : j.val = d.val <;> cases s <;>
        simp only [mass, start, row, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, sum_hits, m.u_count, m.v_count] <;>
        simp [hi, hj, group, big, Finset.card_product]
  | linked s c f =>
    have hl : ((m.low f)ᶜ).card = 595 := by simp [Finset.card_compl, m.low_count]
    by_cases hc : c = (if s then b else a)
    · simp [mass, start, row, hc]
    · simp only [mass, start, row, hc, ↓reduceIte]
      cases s <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, sum_hits, m.low_count, hl]
  | singleD | singleF => rfl

/-- The only rule-specific data needed are a winning omission on each of the ten
    elections, and the forced outcomes on the 935 rows with the given column counts. -/
theorem no_consistent_rule (R : Rule Ballot W) (hc : Consistent R)
    (x y : Bool → W) (hne : ∀ a b, x a ≠ y b)
    (hx : ∀ i, ∃ a, x a ∈ R (start false i))
    (hy : ∀ i, ∃ b, y b ∈ R (start true i))
    (aux : ∀ i j, i ≠ j → ∀ a b, ∃ m : Schedule i j,
      (∀ r, Forces R (x a) (row m false a b r)) ∧
      (∀ r, Forces R (y b) (row m true a b r))) : False := by
  apply obstruction hc (start false) (start true) x y hne hx hy (starts_apart false)
    (starts_apart true) (fun i j _ => starts_nested i j)
  intro i j hij a b
  obtain ⟨m,hl,hr⟩ := aux i j hij a b
  exact ⟨_, _, Forces.sum hc univ univ_nonempty _ (fun r _ => hl r),
    Forces.sum hc univ univ_nonempty _ (fun r _ => hr r), balance hij m a b⟩


end LaminarConsistency

#print axioms LaminarConsistency.Slot
#print axioms LaminarConsistency.Profile
#print axioms LaminarConsistency.Rule
#print axioms LaminarConsistency.mass
#print axioms LaminarConsistency.joinP
#print axioms LaminarConsistency.Apart
#print axioms LaminarConsistency.Consistent
#print axioms LaminarConsistency.Forces
#print axioms LaminarConsistency.mass_join
#print axioms LaminarConsistency.Forces.add
#print axioms LaminarConsistency.Forces.sum
#print axioms LaminarConsistency.clash
#print axioms LaminarConsistency.obstruction
#print axioms LaminarConsistency.Ballot
#print axioms LaminarConsistency.start
#print axioms LaminarConsistency.starts_apart
#print axioms LaminarConsistency.starts_nested
#print axioms LaminarConsistency.Schedule
#print axioms LaminarConsistency.row
#print axioms LaminarConsistency.balance
#print axioms LaminarConsistency.no_consistent_rule
