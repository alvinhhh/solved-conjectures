import TightTable

/-! An explicit recognition test. No existential choice of a table is needed.
A complete component has exactly one incoming stub for each label. -/

namespace TightCayley.Pattern

open scoped Classical

variable {V D : Type} (P : Pattern V D)

noncomputable def row (x : V) (s : D) : P.Space :=
  if h : P.Used x s then .inl (Classical.choose h)
  else .inr (Stub.cell ⟨x,s,h⟩)

theorem row_arc (x : V) (s : D) (y : V) :
    P.arc x s y ↔ P.row x s = .inl y := by
  unfold row
  split
  next h =>
    have hc : P.arc x s (Classical.choose h) := Classical.choose_spec h
    constructor
    · intro he
      rw [P.out hc he]
    · intro he
      exact Sum.inl.inj he ▸ hc
  next h =>
    exact ⟨fun he => False.elim (h ⟨y,he⟩),fun he => nomatch he⟩

theorem row_gap (a : P.Stub) : P.row a.x a.s = .inr a.cell := by
  rw [row, dite_eq_right a.gap]

def Complete : Prop :=
  ∀ (c : P.Cell) (s : D), ∃! x : V, P.row x s = .inr c

variable {P}

noncomputable def Complete.tail (h : P.Complete) (c : P.Cell) (s : D) : V :=
  Classical.choose (h c s).exists

theorem Complete.at_tail (h : P.Complete) (c : P.Cell) (s : D) :
    P.row (h.tail c s) s = .inr c :=
  Classical.choose_spec (h c s).exists

noncomputable def Complete.move (h : P.Complete) (s : D) : P.Space → P.Space
  | .inl x => P.row x s
  | .inr c => .inl (h.tail c (P.rev s))

theorem Complete.undo (h : P.Complete) (s : D) (u : P.Space) :
    h.move (P.rev s) (h.move s u) = u := by
  cases u with
  | inl x =>
    change h.move (P.rev s) (P.row x s) = .inl x
    cases he : P.row x s with
    | inl y => exact (P.row_arc y _ x).mp (P.reverse ((P.row_arc x s y).mpr he))
    | inr c =>
      change Sum.inl (h.tail c (P.rev (P.rev s))) = (Sum.inl x : P.Space)
      rw [P.flip, (h c s).unique (h.at_tail c s) he]
  | inr c => exact h.at_tail c (P.rev s)

variable (P)

/-- The first check counts the stubs by label within each component.
Injective rows then exclude repeated tails. The last test is only at input vertices. -/
def Check : Prop :=
  ∃ h : P.Complete, (∀ x, Function.Injective (P.row x)) ∧
    ∀ (s t : D) (x : V), h.move s (P.row x t) = h.move t (P.row x s)

variable {P} {T : D → P.Space → P.Space}

theorem IsTable.row_eq (g : P.IsTable T) (x : V) (s : D) :
    P.row x s = T s (.inl x) := by
  by_cases h : P.Used x s
  · obtain ⟨y,he⟩ := h
    exact ((P.row_arc x s y).mp he).trans ((g.visible x s y).mp he).symm
  · exact (P.row_gap ⟨x,s,h⟩).trans (g.stub ⟨x,s,h⟩).symm

theorem IsTable.complete (g : P.IsTable T) : P.Complete := by
  intro c s
  obtain ⟨x,hx⟩ := g.back c (P.rev s)
  refine ⟨x,?_,?_⟩
  · have e := g.inverse (P.rev s) (.inr c)
    rw [P.flip,hx] at e
    exact (g.row_eq x s).trans e
  · intro y hy
    rw [g.row_eq] at hy
    have e := g.inverse s (.inl y)
    rw [hy,hx] at e
    exact (Sum.inl.inj e).symm

theorem IsTable.move_eq (g : P.IsTable T) (h : P.Complete) (s : D) (a : P.Space) :
    h.move s a = T s a := by
  cases a with
  | inl x => exact g.row_eq x s
  | inr c =>
    have e := h.at_tail c (P.rev s)
    rw [g.row_eq] at e
    have f := g.inverse (P.rev s) (.inl (h.tail c (P.rev s)))
    rw [P.flip,e] at f
    exact f.symm

theorem check_iff : P.Check ↔ P.Pass := by
  constructor
  · rintro ⟨h,hi,hc⟩
    exact ⟨h.move,h.undo,hc,hi,P.row_arc,P.row_gap,fun c s => ⟨h.tail c (P.rev s),rfl⟩⟩
  · rintro ⟨T,g⟩
    refine ⟨g.complete,?_,?_⟩
    · intro x s t e
      rw [g.row_eq,g.row_eq] at e
      exact g.distinct x e
    · intro s t x
      rw [g.move_eq,g.move_eq,g.row_eq,g.row_eq]
      exact g.commute s t x

end TightCayley.Pattern
