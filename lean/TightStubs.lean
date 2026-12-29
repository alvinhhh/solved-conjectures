import TightData
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-! Reconstruction from pairs of sides of visible squares. -/

namespace TightCayley.Pattern

variable {V D : Type} (P : Pattern V D)

/-- An absent label at a vertex. -/
structure Stub where
  x : V
  s : D
  gap : ¬P.Used x s

/-- The two stubs must point to the fourth corner of a square. -/
def Link (a b : P.Stub) : Prop :=
  ∃ z, P.arc z b.s a.x ∧ P.arc z a.s b.x

abbrev Cell := Quot P.Link

abbrev Space := V ⊕ P.Cell

variable {P}

def Stub.cell (a : P.Stub) : P.Cell := Quot.mk P.Link a

def Stub.pack (a : P.Stub) : V × D := (a.x, a.s)

theorem Stub.pack_injective : Function.Injective (@Stub.pack V D P) := by
  rintro ⟨x,s,h⟩ ⟨y,t,g⟩ he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rfl

instance [Finite V] [Finite D] : Finite P.Stub := Finite.of_injective _ Stub.pack_injective

instance cell_finite [Finite V] [Finite D] : Finite P.Cell :=
  Finite.of_surjective Stub.cell (fun c => Quot.inductionOn c fun a => ⟨a,rfl⟩)

variable {H : Type} [AddCommGroup H] (L : P.Layout H)

def Layout.endpoint (a : P.Stub) : H := L.pos a.x + L.dir a.s

theorem Layout.not_visible (a : P.Stub) : ¬∃ v, L.pos v = L.endpoint a :=
  mt (L.used_iff a.x a.s).mpr a.gap

theorem Layout.link_eq (a b : P.Stub) (h : P.Link a b) : L.endpoint a = L.endpoint b := by
  obtain ⟨z, hx, hy⟩ := h
  unfold endpoint
  rw [(L.exact_arc _ _ _).mp hx, (L.exact_arc _ _ _).mp hy, add_right_comm]

def Layout.cellPos : P.Cell → H := Quot.lift L.endpoint L.link_eq

theorem Layout.same_from_common {a b : P.Stub} (h : L.endpoint a = L.endpoint b)
    {t : D} (ha : P.Used a.x t) (hb : P.Used b.x t)
    (hw : L.Boundary) : a.cell = b.cell := by
  obtain ⟨u, hu⟩ := hw _ (L.not_visible a) t
  have hg : ¬P.Used u (P.rev t) := by
    rintro ⟨v, hv⟩
    apply L.not_visible a
    refine ⟨v, ?_⟩
    rw [(L.exact_arc _ _ _).mp hv, hu, L.neg, add_neg_cancel_right]
  let c : P.Stub := ⟨u, P.rev t, hg⟩
  have hl (e : P.Stub) (he : L.endpoint a = L.endpoint e) (ht : P.Used e.x t) :
      e.cell = c.cell := by
    obtain ⟨z,hz⟩ := ht
    apply Quot.sound
    refine ⟨z, P.reverse hz, ?_⟩
    apply (L.exact_arc _ _ _).mpr
    change L.pos u = L.pos z + L.dir e.s
    rw [hu, he, (L.exact_arc _ _ _).mp hz]
    exact add_right_comm _ _ _
  exact (hl a rfl ha).trans (hl b h hb).symm

open scoped Classical

theorem common_direction [Fintype D] {k : ℕ} (hr : P.Regular k)
    (hd : Fintype.card D < 2*k) (x y : V) :
    ∃ t, P.Used x t ∧ P.Used y t := by
  have he := Finset.card_union_add_card_inter (P.directions x) (P.directions y)
  have hu := Finset.card_le_univ (P.directions x ∪ P.directions y)
  rw [hr x, hr y] at he
  have hh : 0 < (P.directions x ∩ P.directions y).card := by omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hh
  exact ⟨t, by simpa only [Finset.mem_inter, mem_directions] using ht⟩

theorem Layout.cell_iff [Fintype D] {k : ℕ} (hr : P.Regular k)
    (hd : Fintype.card D < 2*k) (hw : L.Boundary) (a b : P.Stub) :
    a.cell = b.cell ↔ L.endpoint a = L.endpoint b := by
  refine ⟨fun h => congrArg L.cellPos h, fun h => ?_⟩
  obtain ⟨t,ha,hb⟩ := common_direction hr hd a.x b.x
  exact L.same_from_common h ha hb hw

def Layout.place : P.Space → H := Sum.elim L.pos L.cellPos

theorem Layout.place_injective [Fintype D] {k : ℕ} (hr : P.Regular k)
    (hd : Fintype.card D < 2*k) (hw : L.Boundary) : Function.Injective L.place := by
  rintro (x|a) (y|b)
  · exact fun h => congrArg Sum.inl (L.pos_inj h)
  · induction b using Quot.inductionOn with
    | _ b => exact fun h => False.elim (L.not_visible b ⟨x,h⟩)
  · induction a using Quot.inductionOn with
    | _ a => exact fun h => False.elim (L.not_visible a ⟨y,h.symm⟩)
  · induction a using Quot.inductionOn with
    | _ a =>
      induction b using Quot.inductionOn with
      | _ b => exact fun h => congrArg Sum.inr ((L.cell_iff hr hd hw a b).mpr h)

theorem Layout.place_surjective [Nonempty D] (hw : L.Boundary) :
    Function.Surjective L.place := by
  intro w
  by_cases hv : ∃ v, L.pos v = w
  · obtain ⟨v,hv⟩ := hv
    exact ⟨.inl v, hv⟩
  obtain ⟨s⟩ := ‹Nonempty D›
  obtain ⟨v,hpos⟩ := hw w hv s
  have hr : L.pos v + L.dir (P.rev s) = w := by rw [hpos, L.neg, add_neg_cancel_right]
  have hg : ¬P.Used v (P.rev s) := by
    rw [L.used_iff, hr]
    exact hv
  exact ⟨.inr (Stub.cell ⟨v,P.rev s,hg⟩), hr⟩

theorem Layout.reconstruct [Fintype D] [Nonempty D] {k : ℕ} (hr : P.Regular k)
    (hd : Fintype.card D < 2*k) (hw : L.Boundary) :
    Function.Bijective L.place :=
  ⟨L.place_injective hr hd hw, L.place_surjective hw⟩

end TightCayley.Pattern
