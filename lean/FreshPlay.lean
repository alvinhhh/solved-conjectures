import FreshMetric

/-! A finite adversary tree with exactly one arriving voter on every edge.
A change records the unique fresh proposal and both support sizes. -/
noncomputable section
open Finset
open scoped Classical
namespace ThreeCenters.Fresh

def quota (e n : ℕ) := (n + (e+2)) / (e+3)

def panel (m e : ℕ) (C : Panel) := C.card = e + 3 ∧ ∀ y ∈ C, allowed m e y

def prefers (m : ℕ) (C : Panel) (y x : Site) := ∀ z ∈ C, baseDist m x y < baseDist m x z

def tally (V : Crowd) (P : Site → Prop) := (V.filter fun v => P v.1).card

def support (m : ℕ) (C : Panel) (y : Site) (V : Crowd) := tally V (prefers m C y)

theorem support_cost (m : ℕ) (C : Panel) (y : Site) (V : Crowd) :
    support m C y V = (V.filter fun v => ∀ z ∈ C, cost m v y < cost m v z).card := by
  unfold support tally
  apply congrArg Finset.card
  ext v
  rw [mem_filter,mem_filter]
  simp [prefers,cost_eq]

def fresh (m e : ℕ) (C : Panel) (V : Crowd) (v : Person) (y : Site) :=
  allowed m e y ∧ prefers m C y v.1 ∧ quota e V.card ≤ support m C y V

def blocked (m e : ℕ) (A : ℝ) (C : Panel) (V : Crowd) :=
  ∃ y, allowed m e y ∧ quota e V.card ≤
    (V.filter fun v => ∀ z ∈ C, A * (cost m v y : ℝ) < (cost m v z : ℝ)).card

def reply (m q : ℕ) (T D : Panel) (V : Crowd) : Prop :=
  (∃ f : Person → Site, (∀ i ∈ V, f i ∈ T ∧ ∀ z ∈ T, cost m i (f i) ≤ cost m i z) ∧
    ∀ z ∈ T, z ∉ D → (V.filter fun i => f i = z).card < q) ∨
  GCTrace (cost m) q T D ∅ V

inductive Loss (m e N : ℕ) (A : ℝ) : Crowd → Panel → Prop where
  | bad {V C} (h : blocked m e A C V) : Loss m e N A V C
  | quiet {V C v} (hp : legal m e N v) (hn : v ∉ V)
      (h : ∀ y, ¬ fresh m e C (insert v V) v y)
      (later : Loss m e N A (insert v V) C) : Loss m e N A V C
  | force {V C v y} (hp : legal m e N v) (hn : v ∉ V)
      (only : ∀ z, fresh m e C (insert v V) v z ↔ z = y)
      (same : quota e V.card = quota e (insert v V).card)
      (before : support m C y V + 1 = quota e V.card)
      (after : support m C y (insert v V) = quota e V.card)
      (all : ∀ D : Panel, D.card = e + 3 → D ⊆ insert y C →
        reply m (quota e V.card) (insert y C) D (insert v V) →
        Loss m e N A (insert v V) D) : Loss m e N A V C

/-- The two tests use only voters and distances in the current pool. -/
def protectedAt (m q : ℕ) (V : Crowd) (T : Panel) (y : Site) :=
  q ≤ (V.filter fun v => ∀ z ∈ T, z ≠ y → cost m v y < cost m v z).card ∧
  ∃ r, q ≤ (captureBall (cost m) V y r).card ∧ ∀ z ∈ T, z ≠ y →
    (captureBall (cost m) V z r).card < q ∨
    Disjoint (captureBall (cost m) V z r) (captureBall (cost m) V y r)

theorem reply.retain {m q : ℕ} {T D : Panel} {W : Crowd} {y : Site}
    (r : reply m q T D W) (hq : 0 < q) (hy : y ∈ T) (p : protectedAt m q W T y) :
    y ∈ D := by
  obtain ⟨a,s,b,c⟩ := p
  rcases r with ⟨f,f1,f2⟩|tr
  · exact assignment_forces hq f1 f2 hy a
  · exact capture_forces hq tr hy b c

def mark (P : Prop) : ℕ := if P then 1 else 0

@[simp] theorem mark_true : mark True = 1 := by simp [mark]
@[simp] theorem mark_false : mark False = 0 := by simp [mark]
theorem mark_one {P : Prop} (h : P) : mark P = 1 := by simp [mark,h]
theorem mark_zero {P : Prop} (h : ¬P) : mark P = 0 := by simp [mark,h]
theorem mark_le (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> omega

def newest (V : Crowd) (x : Site) : Person := (x,V.card+1)
def push (V : Crowd) (x : Site) := insert (newest V x) V

def regular (m e : ℕ) (V : Crowd) : Prop :=
  ∀ v ∈ V, valid m e v.1 ∧ v.2 ≤ V.card ∧
    (∀ b g, v.1 = .side b (.fan g) → v.2 ≠ 0) ∧
    (∀ b i, v.1 = .side b (.z i) → v.2 = 0)

def entry (m e : ℕ) : Site → Prop
  | .pin i => i ≤ e
  | .side _ (.fan g) => g.valid m
  | _ => False

variable {V : Crowd} {m e N : ℕ} {A : ℝ} {C : Panel} {x : Site}

theorem entry.validSite (h : entry m e x) : valid m e x := by
  cases x with
  | pin => exact h
  | side b y => cases y <;> simp_all [entry,valid,Node.valid]

theorem regular.new (h : regular m e V) (x : Site) : newest V x ∉ V :=
  fun hx => Nat.not_succ_le_self _ (h _ hx).2.1

theorem regular.inc (h : regular m e V) (x : Site) : (push V x).card = V.card+1 :=
  card_insert_of_notMem (h.new x)

theorem regular.grow (h : regular m e V) (hx : entry m e x) :
    regular m e (push V x) := by
  intro v hv
  rw [h.inc]
  rcases mem_insert.mp hv with rfl|hv
  · refine ⟨hx.validSite,le_rfl,fun _ _ _ => Nat.succ_ne_zero _,?_⟩
    intro b i he
    change x = _ at he
    subst x
    exact hx.elim
  · obtain ⟨a,b,c,d⟩ := h v hv
    exact ⟨a,Nat.le.step b,c,d⟩

theorem regular.add (h : regular m e V) (x : Site) (P : Site → Prop) :
    tally (push V x) P = tally V P + mark (P x) := by
  unfold tally push mark
  rw [filter_insert]
  by_cases hx : P x
  · rw [ite_eq_left (show P (newest V x).1 from hx),card_insert_of_notMem,ite_eq_left hx]
    exact fun hy => h.new x (mem_filter.mp hy).1
  · simp [newest,hx]

def safe (m e N : ℕ) (A : ℝ) (V : Crowd) (C : Panel) :=
  regular m e V ∧ ¬ Loss m e N A V C

theorem safe.stay (s : safe m e N A V C) (hx : entry m e x) (space : V.card < N)
    (calm : ∀ y, allowed m e y → prefers m C y x →
      support m C y (push V x) < quota e (V.card+1)) :
    safe m e N A (push V x) C := by
  refine ⟨s.1.grow hx,fun h => s.2 (.quiet (v:=newest V x) ⟨hx.validSite,space⟩ (s.1.new x) ?_ h)⟩
  intro y hy
  obtain ⟨a,b,c⟩ := hy
  have d := calm y a b
  rw [← s.1.inc x] at d
  exact d.not_ge c

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.quota
#print axioms ThreeCenters.Fresh.panel
#print axioms ThreeCenters.Fresh.prefers
#print axioms ThreeCenters.Fresh.tally
#print axioms ThreeCenters.Fresh.support
#print axioms ThreeCenters.Fresh.support_cost
#print axioms ThreeCenters.Fresh.fresh
#print axioms ThreeCenters.Fresh.blocked
#print axioms ThreeCenters.Fresh.reply
#print axioms ThreeCenters.Fresh.Loss
#print axioms ThreeCenters.Fresh.protectedAt
#print axioms ThreeCenters.Fresh.reply.retain
#print axioms ThreeCenters.Fresh.mark
#print axioms ThreeCenters.Fresh.mark_true
#print axioms ThreeCenters.Fresh.mark_false
#print axioms ThreeCenters.Fresh.mark_one
#print axioms ThreeCenters.Fresh.mark_zero
#print axioms ThreeCenters.Fresh.mark_le
#print axioms ThreeCenters.Fresh.newest
#print axioms ThreeCenters.Fresh.push
#print axioms ThreeCenters.Fresh.regular
#print axioms ThreeCenters.Fresh.entry
#print axioms ThreeCenters.Fresh.entry.validSite
#print axioms ThreeCenters.Fresh.regular.new
#print axioms ThreeCenters.Fresh.regular.inc
#print axioms ThreeCenters.Fresh.regular.grow
#print axioms ThreeCenters.Fresh.regular.add
#print axioms ThreeCenters.Fresh.safe
#print axioms ThreeCenters.Fresh.safe.stay
