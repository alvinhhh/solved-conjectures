import TightRecognition

/-! A graph-only criterion. The left side quantifies over finite
abelian groups. The right side uses only a labeling of the graph. -/

namespace TightCayley

variable {V H : Type} (G : V → V → Prop) (d : ℕ)

/-- Ordinary connectivity, expressed by induction along edges. -/
def Connected : Prop :=
  ∀ (x : V) (C : V → Prop), C x → (∀ {u v}, C u → G u v → C v) → ∀ y, C y

open scoped Classical

def Regular [Fintype V] (k : ℕ) : Prop :=
  ∀ x, Fintype.card {y : V // G x y} = k

/-- The d distinct nonzero directions enumerate the connection set. -/
structure Embedding (A : Type) [AddCommGroup A] where
  vertex : V → A
  step : Fin d → A
  vertex_inj : Function.Injective vertex
  step_inj : Function.Injective step
  nonzero : ∀ i, step i ≠ 0
  symmetric : ∀ i, ∃ j, step j = -step i
  induced : ∀ x y, G x y ↔ ∃ i, vertex y = vertex x + step i

variable {G d} [AddCommGroup H]

namespace Embedding

variable (E : Embedding G d H)

noncomputable def rev (s : Fin d) : Fin d := Classical.choose (E.symmetric s)

theorem step_rev (s : Fin d) : E.step (E.rev s) = -E.step s :=
  Classical.choose_spec (E.symmetric s)

noncomputable def pattern : Pattern V (Fin d) where
  rev := E.rev
  flip := by intro s; apply E.step_inj; rw [E.step_rev,E.step_rev,neg_neg]
  arc x s y := E.vertex y = E.vertex x + E.step s
  reverse := by
    intro x s y h
    rw [h, E.step_rev, add_neg_cancel_right]
  out := fun h g => E.vertex_inj (h.trans g.symm)
  unique := fun h g => E.step_inj (add_left_cancel (h.symm.trans g))
  simple := by
    intro x s h
    exact E.nonzero s (add_left_cancel (h.symm.trans (add_zero _).symm))

noncomputable def layout : E.pattern.Layout H where
  pos := E.vertex
  dir := E.step
  pos_inj := E.vertex_inj
  dir_inj := E.step_inj
  dir_ne := E.nonzero
  neg := E.step_rev
  exact_arc := fun _ _ _ => Iff.rfl

end Embedding

def Labels (G : V → V → Prop) (P : Pattern V (Fin d)) : Prop :=
  ∀ x y, G x y ↔ ∃ s, P.arc x s y

variable {P : Pattern V (Fin d)}

theorem Labels.connected (h : Labels G P) (hc : Connected G) : P.Connected := by
  intro x C hx step
  apply hc x C hx
  intro u v hu he
  obtain ⟨_,hs⟩ := (h u v).mp he
  exact step hu hs

theorem Labels.regular [Fintype V] {k : ℕ} (h : Labels G P) (hr : Regular G k) :
    P.Regular k := by
  intro x
  let f (v : {y : V // G x y}) : {i // P.Used x i} :=
    ⟨Classical.choose ((h x v.1).mp v.2),v.1,Classical.choose_spec ((h x v.1).mp v.2)⟩
  have hz (v : {y : V // G x y}) : P.arc x (f v).1 v.1 :=
    Classical.choose_spec ((h x v.1).mp v.2)
  have hf : Function.Bijective f := by
    constructor
    · intro v w e
      have hv := hz v
      rw [e] at hv
      exact Subtype.ext (P.out hv (hz w))
    · rintro ⟨i,y,he⟩
      let v : {y : V // G x y} := ⟨y,(h x y).mpr ⟨i,he⟩⟩
      exact ⟨v, Subtype.ext (P.unique (hz v) he)⟩
  have hcard := Fintype.card_of_bijective hf
  rw [hr x, Fintype.card_subtype (P.Used x)] at hcard
  exact hcard.symm

def Pattern.Layout.embedding (L : P.Layout H) (h : Labels G P) : Embedding G d H where
  vertex := L.pos
  step := L.dir
  vertex_inj := L.pos_inj
  step_inj := L.dir_inj
  nonzero := L.dir_ne
  symmetric := fun s => ⟨P.rev s,L.neg s⟩
  induced := fun x y => (h x y).trans (exists_congr (fun i => L.exact_arc x i y))

end TightCayley

namespace TightCayley

variable {V : Type} (G : V → V → Prop) [Fintype V] (k d : ℕ)

/-- The equation from the source, with a proper induced embedding. -/
def Tight : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (_ : Embedding G d A),
    Fintype.card V < Fintype.card A ∧
    (Fintype.card A - Fintype.card V) * d = Fintype.card V * (d - k)

/-- The moves and the extra vertices in the first test are fixed by
the visible arc labels. The endpoint test only uses perfect matchings. -/
def Recognized : Prop :=
  k < d ∧ ∃ P : Pattern V (Fin d), Labels G P ∧ P.Accept k

theorem problem_five [Nonempty V] (hc : Connected G) (hr : Regular G k) (hk : 0 < k) :
    Tight G k d ↔ Recognized G k d := by
  constructor
  · rintro ⟨A,I,F,E,gt,he⟩
    have lab : Labels G E.pattern := E.induced
    have ht : E.pattern.TightAt k :=
      ⟨A,I,F,E.layout,gt,by simpa only [Fintype.card_fin] using he⟩
    obtain ⟨hd,hpass⟩ :=
      (Pattern.criterion (lab.connected hc) (lab.regular hr) hk).mp ht
    exact ⟨by simpa only [Fintype.card_fin] using hd, E.pattern, lab, hpass⟩
  · rintro ⟨hd,Q,lab,hpass⟩
    have ht := (Pattern.criterion (lab.connected hc) (lab.regular hr) hk).mpr
      ⟨by simpa only [Fintype.card_fin] using hd, hpass⟩
    obtain ⟨A,I,F,L,gt,he⟩ := ht
    exact ⟨A,I,F,L.embedding lab,gt,by simpa only [Fintype.card_fin] using he⟩

end TightCayley
