import TightStubs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! The arithmetic definition of tightness is equivalent to independence
of the omitted set. -/

namespace TightCayley.Pattern

variable {V D H : Type} {P : Pattern V D} [AddCommGroup H] (L : P.Layout H)

abbrev Layout.Holes := {w : H // ¬∃ x, L.pos x = w}

/-- Missing directed incidences, grouped by vertex. -/
def rows (P : Pattern V D) : P.Stub ≃ Σ x, {s : D // ¬P.Used x s} where
  toFun a := ⟨a.x, a.s, a.gap⟩
  invFun a := ⟨a.1, a.2.1, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Layout.incidences (a : P.Stub) : L.Holes × D :=
  (⟨L.endpoint a, L.not_visible a⟩, a.s)

theorem Layout.inc_injective : Function.Injective L.incidences := by
  intro a b h
  have hd : a.s = b.s := congrArg Prod.snd h
  have hp : L.pos a.x + L.dir a.s = L.pos b.x + L.dir b.s :=
    congrArg (fun c : L.Holes × D => c.1.1) h
  rw [hd] at hp
  apply Stub.pack_injective
  exact Prod.ext (L.pos_inj (add_right_cancel hp)) hd

theorem Layout.inc_onto_iff : Function.Surjective L.incidences ↔ L.Boundary := by
  constructor
  · intro h w hw s
    obtain ⟨a,ha⟩ := h (⟨w,hw⟩,P.rev s)
    have hd : a.s = P.rev s := congrArg Prod.snd ha
    have hp : L.pos a.x + L.dir a.s = w :=
      congrArg (fun c : L.Holes × D => c.1.1) ha
    refine ⟨a.x, ?_⟩
    rw [← hp, hd, L.neg, neg_add_cancel_right]
  · rintro hw ⟨w,s⟩
    obtain ⟨x,hx⟩ := hw w.1 w.2 (P.rev s)
    have hh : L.pos x + L.dir s = w.1 := by rw [hx, L.neg, neg_add_cancel_right]
    have hg : ¬P.Used x s := by rw [L.used_iff, hh]; exact w.2
    exact ⟨⟨x,s,hg⟩, Prod.ext (Subtype.ext hh) rfl⟩

open scoped Classical

theorem Layout.hole_count [Fintype H] [Fintype V] :
    Fintype.card L.Holes = Fintype.card H - Fintype.card V := by
  let f (x : V) : {w : H // ∃ y, L.pos y = w} := ⟨L.pos x,x,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ he => L.pos_inj (congrArg Subtype.val he)
    · rintro ⟨w,x,rfl⟩
      exact ⟨x,rfl⟩
  unfold Layout.Holes
  rw [Fintype.card_subtype_compl, ← Fintype.card_of_bijective hf]

theorem stub_count [Fintype V] [Fintype D] [Fintype P.Stub]
    {k : ℕ} (hr : P.Regular k) :
    Fintype.card P.Stub = Fintype.card V * (Fintype.card D - k) := by
  have h (x : V) : Fintype.card {s : D // ¬P.Used x s} = Fintype.card D - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype, ← hr x]
    rfl
  rw [Fintype.card_congr P.rows, Fintype.card_sigma]
  simp only [h, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

theorem Layout.boundary_iff [Fintype V] [Fintype D] [Fintype H]
    {k : ℕ} (hr : P.Regular k) : L.Boundary ↔
    (Fintype.card H - Fintype.card V) * Fintype.card D =
      Fintype.card V * (Fintype.card D - k) := by
  let : Fintype P.Stub := Fintype.ofFinite _
  have hb : L.Boundary ↔ Function.Bijective L.incidences :=
    L.inc_onto_iff.symm.trans ⟨fun h => ⟨L.inc_injective,h⟩, fun h => h.2⟩
  rw [hb, Fintype.bijective_iff_injective_and_card, and_iff_right L.inc_injective,
    stub_count hr, Fintype.card_prod, L.hole_count, eq_comm]

end TightCayley.Pattern
