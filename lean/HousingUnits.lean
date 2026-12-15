import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A rank bound for Simpson scores and the matching decomposition for
unit patterns. Each label is tested only against its own class of units. -/

noncomputable section
namespace Housing

open Finset
open scoped Classical

variable {A U L : Type*} [Fintype U]

/-- Count of other occupants in this house with a given label, after eviction. -/
def others (house : U → U → Prop) (lab : A → L) (occ : U → Option A)
    (u : U) (l : L) : ℕ :=
  (univ.filter fun v => v ≠ u ∧ house u v ∧ (occ v).map lab = some l).card

/-- Squared-norm numerator after adding one occurrence to a coordinate.
The total multiplicity and hence the denominator are fixed across replacements. -/
def addSquare (Q c : ℕ) := Q + (2*c+1)

theorem addSquare_eq (rest c : ℕ) : addSquare (rest + c^2) c = rest + (c+1)^2 := by
  unfold addSquare
  ring

/-- An unused applicant cannot lower the numerator when replacing an
occupant of a stable unit, since this would strictly benefit both sides. -/
theorem rank_bound (approves : U → Finset A) (house : U → U → Prop)
    (lab : A → L) (base : L → ℕ) (occ : U → Option A)
    (u : U) (a : A) (placed : occ u = some a) (Q : ℕ)
    (stable : ∀ i ∈ approves u, (∀ v, occ v ≠ some i) →
      addSquare Q (base (lab a) + others house lab occ u (lab a)) ≤
      addSquare Q (base (lab i) + others house lab occ u (lab i))) :
    (((approves u).image (fun i => base (lab i))).filter
      (fun t => t < base (lab a))).card < Fintype.card U := by
  let rank := fun v => ((occ v).map (fun i => base (lab i))).getD 0
  have sub : (((approves u).image (fun i => base (lab i))).filter
      (fun t => t < base (lab a))) ⊆ (univ.erase u).image rank := by
    intro t ht
    obtain ⟨ht,lt⟩ := mem_filter.mp ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    by_cases represented : ∃ v, (occ v).map lab = some (lab i)
    · obtain ⟨v,hv⟩ := represented
      have ne : v ≠ u := by
        intro eq
        rw [eq,placed] at hv
        have e : lab a = lab i := Option.some.inj hv
        exact lt.ne (congrArg base e.symm)
      refine mem_image.mpr ⟨v,mem_erase.mpr ⟨ne,mem_univ _⟩,?_⟩
      unfold rank
      cases ho : occ v with
      | none => simp [ho] at hv
      | some j =>
        rw [ho] at hv
        have e : lab j = lab i := Option.some.inj hv
        simp [e]
    · have absent : ∀ v, occ v ≠ some i := by
        intro v hv
        exact represented ⟨v,by rw [hv]; rfl⟩
      have zero : others house lab occ u (lab i) = 0 := by
        apply card_eq_zero.mpr
        exact eq_empty_iff_forall_notMem.mpr
          (fun v h => represented ⟨v,(mem_filter.mp h).2.2.2⟩)
      have weak := stable i hi absent
      rw [zero] at weak
      unfold addSquare at weak
      omega
  exact (card_le_card sub).trans_lt
    (card_image_le.trans_lt (card_erase_lt_of_mem (mem_univ u)))

omit [Fintype U] in
/-- For a fixed partition of occupied units, each label has a set of units
which it must cover. The empty set is permitted for unused labels. -/
def Fits (C : Set U) (w : Option U) : Prop :=
  ∀ u, w = some u → u ∈ C

omit [Fintype U] in
def LocalMatch (lab : A → L) (permitted : A → Set U → Option U → Prop)
    (l : L) (C : Set U) : Prop :=
  ∃ f : A → Option U,
    (∀ i, lab i = l → Fits C (f i) ∧ permitted i C (f i)) ∧
    ∀ u ∈ C, ∃! i, lab i = l ∧ f i = some u

omit [Fintype U] in
def JointMatch (lab : A → L) (permitted : A → Set U → Option U → Prop)
    (part : L → Set U) : Prop :=
  ∃ f : A → Option U,
    (∀ i, Fits (part (lab i)) (f i) ∧ permitted i (part (lab i)) (f i)) ∧
    ∀ l, ∀ u ∈ part l, ∃! i, f i = some u

omit [Fintype U] in
theorem label_factorization (lab : A → L) (permitted : A → Set U → Option U → Prop)
    (part : L → Set U)
    (separate : ∀ l k u, u ∈ part l → u ∈ part k → l = k) :
    JointMatch lab permitted part ↔ ∀ l, LocalMatch lab permitted l (part l) := by
  constructor
  · rintro ⟨f, h, cover⟩ l
    refine ⟨f, fun i eq => eq ▸ h i, ?_⟩
    intro u hu
    obtain ⟨i, hi, uniq⟩ := cover l u hu
    exact ⟨i, ⟨separate _ _ u ((h i).1 u hi) hu, hi⟩, fun j hj => uniq j hj.2⟩
  · intro localOK
    let plan : L → A → Option U := fun l => (localOK l).choose
    let f := fun i => plan (lab i) i
    have hf : ∀ i, Fits (part (lab i)) (f i) ∧ permitted i (part (lab i)) (f i) :=
      fun i => (localOK (lab i)).choose_spec.1 i rfl
    refine ⟨f,hf,?_⟩
    intro l u hu
    obtain ⟨i,⟨hi,he⟩,uniq⟩ := (localOK l).choose_spec.2 u hu
    refine ⟨i,by change plan (lab i) i = some u; rw [hi]; exact he,?_⟩
    intro j hj
    have hlj := separate _ _ u ((hf j).1 u hj) hu
    change plan (lab j) j = some u at hj
    rw [hlj] at hj
    exact uniq j ⟨hlj,hj⟩

#print axioms addSquare_eq
#print axioms rank_bound
#print axioms label_factorization

end Housing
end
