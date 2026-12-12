import FreshLocal

/-! Population totals are recorded for arbitrary tests on each local copy.
The two lists store the anchors and the special indices of past batches. -/
noncomputable section
namespace ThreeCenters.Fresh
open Finset
open scoped Classical

def slice (b : Bool) (P : Node → Prop) : Site → Prop
  | .side c x => c = b ∧ P x
  | .pin _ => False

def atPin (i : ℕ) (y : Site) := y = .pin i
def four (P : ℕ → Prop) := mark (P 0) + mark (P 1) + mark (P 2) + mark (P 3)
def fixedTest (P : Node → Prop) (p : ℕ) := P (.fan (.fixed p))
def helperTest (P : Node → Prop) (d p : ℕ) := P (.fan (.batch p d))
def lastTest (P : Node → Prop) (j : ℕ) := P (.fan (.last j))

def total (f : ℕ → ℕ) (l : List ℕ) := (l.map f).sum

def ledger (c t : ℕ) (ds js : List ℕ) (P : Node → Prop) :=
  mark (P (.z 0)) + c * four (fixedTest P) +
  total (fun d => four (helperTest P d)) ds +
  weight (lastTest P) js + 2*t * mark (P (.fan .far))

def agrees (V : Crowd) (b : Bool) (c t : ℕ) (ds js : List ℕ) :=
  ∀ P, tally V (slice b P) = ledger c t ds js P

def below (l : List ℕ) (t a : ℕ) := l.length = t ∧ ∀ i ∈ l, i ≤ a

structure Counts {m : ℕ} (e : ℕ) (s : Position m) (V : Crowd) : Prop where
  size : V.card = (e + 3) * quotaAt m s.turn
  pins : ∀ i, 1 ≤ i → i ≤ e → tally V (atPin i) = quotaAt m s.turn
  center : tally V (atPin 0) = multiplicity m + 1 + s.turn
  sides : ∀ b, ∃ ds js, below ds s.turn (anchor s b) ∧ below js s.turn (s.progress b) ∧
    agrees V b (multiplicity m) s.turn ds js

variable {V W : Crowd} {m e t a r : ℕ} {l : List ℕ} {x y : Site}

theorem tally_mono {P Q : Site → Prop} (h : ∀ v ∈ V, P v.1 → Q v.1) :
    tally V P ≤ tally V Q := by
  apply card_le_card
  intro v hv
  obtain ⟨hv,hp⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,h _ hv hp⟩

theorem tally_equal {P Q : Site → Prop} (h : ∀ v ∈ V, P v.1 ↔ Q v.1) :
    tally V P = tally V Q :=
  Nat.le_antisymm (tally_mono fun v hv => (h v hv).mp) (tally_mono fun v hv => (h v hv).mpr)

theorem tally_at {P : Site → Prop} {Q : Person → Prop} [DecidablePred Q]
    (h : ∀ v ∈ V, P v.1 → Q v) : tally V P ≤ (V.filter Q).card := by
  apply card_le_card
  intro v hv
  obtain ⟨hv,hp⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hv,h _ hv hp⟩

theorem below.mono (h : below l t a) (le : a ≤ r) : below l t r :=
  ⟨h.1,fun i hi => (h.2 i hi).trans le⟩

theorem below.cons (h : below l t a) {d : ℕ} (hd : d ≤ a) : below (d::l) (t+1) a := by
  rw [below,List.length_cons,h.1]
  exact ⟨rfl, by simpa using And.intro hd h.2⟩

@[simp] theorem total_cons (f : ℕ → ℕ) (d : ℕ) (l : List ℕ) :
    total f (d::l) = f d + total f l := by simp [total]

theorem below.total_eq (h : below l t a) {f : ℕ → ℕ}
    (hf : ∀ i, i ≤ a → f i = r) : total f l = t*r := by
  obtain ⟨rfl,h⟩ := h
  induction l with
  | nil => simp [total]
  | cons d l ih =>
    rw [total_cons,hf d (h _ (by simp)),ih (fun i hi => h _ (by simp [hi])),
      List.length_cons, Nat.succ_mul,Nat.add_comm]

theorem below.total_le (h : below l t a) {f : ℕ → ℕ}
    (hf : ∀ i, i ≤ a → f i ≤ r) : total f l ≤ t*r := by
  obtain ⟨rfl,h⟩ := h
  induction l with
  | nil => simp [total]
  | cons d l ih =>
    rw [total_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun i hi => h _ (by simp [hi]))) (hf d (h _ (by simp)))

theorem below.weight_full (h : below l t a) {P : ℕ → Prop}
    (hp : ∀ i, i ≤ a → P i) : weight P l = t := by
  obtain ⟨rfl,h⟩ := h
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [weight,mark_one (hp d (h _ (by simp))),ih (fun i hi => h _ (by simp [hi])),
      List.length_cons,Nat.add_comm]

theorem four_le (P : ℕ → Prop) : four P ≤ 4 := by
  unfold four
  have := mark_le (P 0)
  have := mark_le (P 1)
  have := mark_le (P 2)
  have := mark_le (P 3)
  omega

theorem four_all {P : ℕ → Prop} (h : ∀ p, p < 4 → P p) : four P = 4 := by
  rw [four,mark_one (h 0 (by decide)),mark_one (h 1 (by decide)),
    mark_one (h 2 (by decide)),mark_one (h 3 (by decide))]

theorem four_miss {P : ℕ → Prop} {u : ℕ} (hu : u < 4) (h : ¬P u) : four P ≤ 3 := by
  have h0 := mark_le (P 0)
  have h1 := mark_le (P 1)
  have h2 := mark_le (P 2)
  have h3 := mark_le (P 3)
  have hz := mark_zero h
  have hv : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  unfold four
  rcases hv with rfl|rfl|rfl|rfl <;> omega

theorem four_three {P : ℕ → Prop} {u : ℕ} (hu : u < 4) (h : ∀ p, p < 4 → (P p ↔ p ≠ u)) :
    four P = 3 := by
  simp only [four,h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  have hv : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  rcases hv with rfl|rfl|rfl|rfl <;> simp

theorem refill_at (i e : ℕ) :
    weight (atPin i) (refill e) = if 1 ≤ i ∧ i ≤ e then 1 else 0 := by
  induction e with
  | zero => rw [refill,weight]; split <;> omega
  | succ e ih =>
    rw [refill,weight,ih]
    simp only [atPin,Site.pin.injEq,mark]
    split_ifs <;> omega

@[simp] theorem refill_slice (e : ℕ) (b : Bool) (P : Node → Prop) :
    weight (slice b P) (refill e) = 0 := by
  apply weight_zero
  intro y hy
  obtain ⟨_,_,_,rfl⟩ := refill_mem.mp hy
  simp [slice]

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.slice
#print axioms ThreeCenters.Fresh.atPin
#print axioms ThreeCenters.Fresh.four
#print axioms ThreeCenters.Fresh.fixedTest
#print axioms ThreeCenters.Fresh.helperTest
#print axioms ThreeCenters.Fresh.lastTest
#print axioms ThreeCenters.Fresh.total
#print axioms ThreeCenters.Fresh.ledger
#print axioms ThreeCenters.Fresh.agrees
#print axioms ThreeCenters.Fresh.below
#print axioms ThreeCenters.Fresh.Counts
#print axioms ThreeCenters.Fresh.tally_mono
#print axioms ThreeCenters.Fresh.tally_equal
#print axioms ThreeCenters.Fresh.tally_at
#print axioms ThreeCenters.Fresh.below.mono
#print axioms ThreeCenters.Fresh.below.cons
#print axioms ThreeCenters.Fresh.total_cons
#print axioms ThreeCenters.Fresh.below.total_eq
#print axioms ThreeCenters.Fresh.below.total_le
#print axioms ThreeCenters.Fresh.below.weight_full
#print axioms ThreeCenters.Fresh.four_le
#print axioms ThreeCenters.Fresh.four_all
#print axioms ThreeCenters.Fresh.four_miss
#print axioms ThreeCenters.Fresh.four_three
#print axioms ThreeCenters.Fresh.refill_at
#print axioms ThreeCenters.Fresh.refill_slice
