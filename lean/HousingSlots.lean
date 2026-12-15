import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-! Elimination for a fixed grouping of agents with disjoint candidate houses.
Scores may be ranks in any exact linear order. -/

noncomputable section
namespace Housing

variable {I H V : Type*} [LinearOrder V]

/-- The destination's two blocking tests. The flag selects strictness
on the agent side, otherwise strictness is on the unit side. -/
def block (agentStrict : Bool) (oldAgent oldUnit newScore : V) : Prop :=
  if agentStrict then oldAgent < newScore ∧ oldUnit ≤ newScore
  else oldAgent ≤ newScore ∧ oldUnit < newScore

theorem block_down {a b c d : V} {mode : Bool} (h : a ≤ b)
    (hbad : block mode b c d) : block mode a c d := by
  cases mode
  · exact ⟨h.trans hbad.1, hbad.2⟩
  · exact ⟨lt_of_le_of_lt h hbad.1, hbad.2⟩

variable (score : I → H → V) (ok : I → H → (I → V) → Prop)

def Admissible (E : Finset (I × H)) (f : I → H) : Prop :=
  ∀ i, (i, f i) ∈ E ∧ ok i (f i) (fun j => score j (f j))

def Best (E : Finset (I × H)) (f : I → H) : Prop :=
  ∀ i, (i, f i) ∈ E ∧ ∀ y, (i,y) ∈ E → score i y ≤ score i (f i)

theorem best_exists (E : Finset (I × H)) (h : ∀ i, ∃ y, (i,y) ∈ E) :
    ∃ f, Best score E f := by
  classical
  have one : ∀ i, ∃ x, (i,x) ∈ E ∧ ∀ y, (i,y) ∈ E → score i y ≤ score i x := by
    intro i
    let choices := E.filter fun p => p.1 = i
    obtain ⟨y,hy⟩ := h i
    have hn : choices.Nonempty := ⟨(i,y), Finset.mem_filter.mpr ⟨hy,rfl⟩⟩
    obtain ⟨⟨j,x⟩, hx, hmax⟩ := Finset.exists_max_image choices
      (fun p => score i p.2) hn
    obtain ⟨he, hij⟩ := Finset.mem_filter.mp hx
    change j = i at hij
    subst j
    exact ⟨x,he,fun z hz => hmax (i,z) (Finset.mem_filter.mpr ⟨hz,rfl⟩)⟩
  exact ⟨fun i => (one i).choose, fun i => (one i).choose_spec⟩

def Increasing : Prop := ∀ i y a b, (∀ j, a j ≤ b j) → ok i y a → ok i y b

open scoped Classical

/-- A deletion is allowed only at the simultaneous upper scores. -/
inductive Eliminate : Finset (I × H) → Finset (I × H) → Prop where
  | finish (E : Finset (I × H)) : Eliminate E E
  | remove {E R : Finset (I × H)} {i : I} {x : H} {f : I → H}
      (opt : Best score E f) (mem : (i,x) ∈ E)
      (fail : ¬ok i x (fun j => score j (f j)))
      (tail : Eliminate (E.filter fun p => p ≠ (i,x)) R) : Eliminate E R

theorem deletion_iff (inc : Increasing ok) {E R : Finset (I × H)}
    (trace : Eliminate score ok E R) (g : I → H) :
    Admissible score ok E g ↔ Admissible score ok R g := by
  induction trace with
  | finish => exact Iff.rfl
  | @remove E R i x f opt _ fail _ ih =>
    rw [← ih]
    constructor
    · intro hg j
      refine ⟨Finset.mem_filter.mpr ⟨(hg j).1,?_⟩, (hg j).2⟩
      intro he
      obtain ⟨hji,hgx⟩ := Prod.mk.inj he
      subst j
      subst x
      exact fail (inc i (g i) _ _ (fun k => (opt k).2 _ (hg k).1) (hg i).2)
    · exact fun hg j => ⟨(Finset.mem_filter.mp (hg j).1).1,(hg j).2⟩

/-- Failure of a slot or local feasibility of all candidates at the maxima. -/
def Finished (E : Finset (I × H)) : Prop :=
  ¬(∀ i, ∃ y, (i,y) ∈ E) ∨
  ∃ f, Best score E f ∧ ∀ i x, (i,x) ∈ E → ok i x (fun j => score j (f j))

theorem eliminates (E : Finset (I × H)) :
    ∃ R, Eliminate score ok E R ∧ Finished score ok R := by
  classical
  by_cases done : Finished score ok E
  · exact ⟨E,.finish _,done⟩
  have total : ∀ i, ∃ y, (i,y) ∈ E := by
    by_contra h
    exact done (.inl h)
  obtain ⟨f,hf⟩ := best_exists score E total
  have bad : ∃ i x, (i,x) ∈ E ∧ ¬ok i x (fun j => score j (f j)) := by
    by_contra h
    apply done
    refine .inr ⟨f,hf,?_⟩
    intro i x hx
    by_contra hbad
    exact h ⟨i,x,hx,hbad⟩
  obtain ⟨i,x,hx,hbad⟩ := bad
  obtain ⟨R, ht, hd⟩ := eliminates (E.filter fun p => p ≠ (i,x))
  exact ⟨R,.remove hf hx hbad ht,hd⟩
termination_by E.card
decreasing_by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _,fun h => (Finset.mem_filter.mp (h hx)).2 rfl⟩

theorem pruning_correct (inc : Increasing ok) {E R : Finset (I × H)}
    (trace : Eliminate score ok E R) (done : Finished score ok R) :
    (∃ f, Admissible score ok E f) ↔ (∀ i, ∃ y, (i,y) ∈ R) := by
  constructor
  · rintro ⟨f,hf⟩ i
    exact ⟨f i, ((deletion_iff score ok inc trace f).mp hf i).1⟩
  · intro total
    obtain ⟨f,hf,hpass⟩ := done.resolve_left (not_not.mpr total)
    exact ⟨f,(deletion_iff score ok inc trace f).mpr
      (fun i => ⟨(hf i).1,hpass i _ (hf i).1⟩)⟩

#print axioms block_down
#print axioms best_exists
#print axioms deletion_iff
#print axioms eliminates
#print axioms pruning_correct

end Housing
end
