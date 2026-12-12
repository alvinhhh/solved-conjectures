import FreshSupport

/-! The five groups of arrivals. A fee bounds the contribution of a
nonfinal arrival to any later index on the indicated side. -/
noncomputable section
namespace ThreeCenters.Fresh
open Finset

inductive Move where
  | hub
  | help (b : Bool) (l : ℕ)
  | rest
  | distant (b : Bool)

def slot (i l : ℕ) := (i+l)%4
def Move.place {m : ℕ} (s : Position m) (a : Bool) : Move → Site
  | .hub => .pin 0
  | .help b l => fan b (.batch (slot (s.progress b) l) (anchor s b))
  | .rest => fan (!a) (.last (s.progress (!a)))
  | .distant b => fan b .far

def row1 : List Move := [.hub,.help false 0,.help true 0]
def row2 : List Move := [.help false 1,.help true 1,.help false 2]
def row3 : List Move := [.help true 2,.help false 3,.help true 3]
def row4 : List Move := [.rest,.distant false,.distant true]
def row5 : List Move := [.distant false,.distant true]

def prefix1 := row1
def prefix2 := prefix1 ++ row2
def prefix3 := prefix2 ++ row3
def prefix4 := prefix3 ++ row4
def prefix5 := prefix4 ++ row5

def fee (b : Option Bool) : Move → ℕ
  | .hub => if b = none then 1 else 0
  | .help i n => if some i = b ∧ n ≠ 0 then 1 else 0
  | .rest => 0
  | .distant i => if some i = b then 1 else 0

def fees (b : Option Bool) (l : List Move) := (l.map (fee b)).sum

def limit (n : ℕ) (l : List Move) :=
  fees none l ≤ n ∧ fees (some false) l ≤ n ∧ fees (some true) l ≤ n

def target {m : ℕ} (s : Position m) (b : Option Bool) (y : Site) : Prop :=
  match b with
  | none => y = .pin 0
  | some i => ∃ j, j ≤ m ∧ y = z i j ∧ s.progress i < j

variable {m e : ℕ} {s : Position m} {a : Bool} {y : Site} {u : Option Bool} {v : Move}

theorem limit.get {n : ℕ} {l : List Move} (h : limit n l) (u : Option Bool) : fees u l ≤ n := by
  rcases u with _|(_|_)
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem Move.legal (s : Position m) (e : ℕ) (a : Bool) (v : Move) :
    entry m e (place s a v) := by
  cases v with
  | hub => exact Nat.zero_le e
  | help b l => exact ⟨Nat.mod_lt _ (by decide : 0 < 4),(anchor_le s b).trans (s.bound b)⟩
  | rest => exact s.bound _
  | distant => trivial

def tape (s : Position m) (a : Bool) (l : List Move) : List Site := l.map (Move.place s a)

theorem tape_good (s : Position m) (e : ℕ) (a : Bool) (l : List Move) :
    good m e (tape s a l) := by
  intro x hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  exact v.legal s e a

theorem claim (h : allowed m e y) (p : prefers m (team e s) y (v.place s a)) :
    ∃ u, target s u y ∧ fee u v = 1 := by
  cases v with
  | hub => exact ⟨none,pin_only p,rfl⟩
  | help b l =>
    obtain ⟨i,hi,hy,lt,ne⟩ := batch_later (p:=slot (s.progress b) l)
      (Nat.mod_lt _ (by decide : 0 < 4)) h p
    have hn : l ≠ 0 := by rintro rfl; exact ne (by simp [slot])
    exact ⟨some b,⟨i,hi,hy,lt⟩,by simp [fee,hn]⟩
  | rest => exact (waiting_last (s:=s) (b:=!a) h p).elim
  | distant b => exact ⟨some b,far_later (s:=s) (b:=b) h p,by simp [fee]⟩

theorem target.unique {u' : Option Bool} (h : target s u y) (h' : target s u' y) :
    u = u' := by
  cases u <;> cases u' <;> simp only [target] at h h'
  · rfl
  · obtain ⟨_,_,he,_⟩ := h'; rw [h] at he; cases he
  · obtain ⟨_,_,he,_⟩ := h; rw [h'] at he; cases he
  · obtain ⟨_,_,he,_⟩ := h
    obtain ⟨_,_,he',_⟩ := h'
    simp [z] at he he'
    exact congrArg some (Site.side.inj (he.symm.trans he')).1

theorem fees_bound (s : Position m) (e : ℕ) (a : Bool) (l : List Move)
    (h : allowed m e y) (t : target s u y) :
    weight (prefers m (team e s) y) (tape s a l) ≤ fees u l := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    change mark (prefers m (team e s) y (v.place s a)) + _ ≤ fee u v + fees u l
    apply Nat.add_le_add _ ih
    by_cases p : prefers m (team e s) y (v.place s a)
    · obtain ⟨u',hu,he⟩ := claim h p
      rw [t.unique hu,he]
      exact mark_le _
    · rw [mark_zero p]; exact Nat.zero_le _

theorem initial_budget {V : Crowd} (d : Counts e s V) (r : regular m e V)
    (t : target s u y) : support m (team e s) y V < quotaAt m s.turn := by
  cases u with
  | none =>
    have he : y = .pin 0 := t
    subst y
    apply lt_of_le_of_lt (pin_bound V s e)
    rw [d.center]
    unfold quotaAt multiplicity
    omega
  | some b =>
    obtain ⟨i,_,rfl,lt⟩ := t
    apply lt_of_le_of_lt (d.bound r lt)
    unfold quotaAt
    omega

end ThreeCenters.Fresh

#print axioms ThreeCenters.Fresh.Move
#print axioms ThreeCenters.Fresh.slot
#print axioms ThreeCenters.Fresh.Move.place
#print axioms ThreeCenters.Fresh.row1
#print axioms ThreeCenters.Fresh.row2
#print axioms ThreeCenters.Fresh.row3
#print axioms ThreeCenters.Fresh.row4
#print axioms ThreeCenters.Fresh.row5
#print axioms ThreeCenters.Fresh.prefix1
#print axioms ThreeCenters.Fresh.prefix2
#print axioms ThreeCenters.Fresh.prefix3
#print axioms ThreeCenters.Fresh.prefix4
#print axioms ThreeCenters.Fresh.prefix5
#print axioms ThreeCenters.Fresh.fee
#print axioms ThreeCenters.Fresh.fees
#print axioms ThreeCenters.Fresh.limit
#print axioms ThreeCenters.Fresh.target
#print axioms ThreeCenters.Fresh.limit.get
#print axioms ThreeCenters.Fresh.Move.legal
#print axioms ThreeCenters.Fresh.tape
#print axioms ThreeCenters.Fresh.tape_good
#print axioms ThreeCenters.Fresh.claim
#print axioms ThreeCenters.Fresh.target.unique
#print axioms ThreeCenters.Fresh.fees_bound
#print axioms ThreeCenters.Fresh.initial_budget
