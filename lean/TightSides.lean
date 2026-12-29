import TightData
import TightAction

/-! At the endpoint the visible directions give a bipartition
and a family of perfect matchings. -/

namespace TightCayley.Pattern

variable {V D : Type} (P : Pattern V D)

structure Sides where
  left : V → Prop
  pos : D → Prop
  opp : ∀ s, pos (P.rev s) ↔ ¬pos s
  use_iff : ∀ x s, P.Used x s ↔ (left x ↔ pos s)

variable {P}
variable {H : Type} [AddCommGroup H]

theorem Layout.sides [Fintype D] (L : P.Layout H)
    (hc : P.Connected) {k : ℕ} (hr : P.Regular k)
    (hd : Fintype.card D = 2*k) (hw : L.Boundary)
    {b u : V} {a : D} (he : P.arc b a u) :
    ∃ B : P.Sides, B.left b ∧ B.pos a := by
  have hb : P.Used b a := ⟨u,he⟩
  have use_iff : ∀ x s, P.Used x s ↔ (P.Used x a ↔ P.Used b s) := by
    refine hc b (fun x => ∀ s, P.Used x s ↔ (P.Used x a ↔ P.Used b s)) ?_ ?_
    · intro s
      simp only [hb, true_iff]
    · intro x s y hx h t
      rw [L.flip_used hw hr hd h t, L.flip_used hw hr hd h a, hx t]
      by_cases hu : P.Used x a <;> simp [hu]
  have opp : ∀ s, P.Used b (P.rev s) ↔ ¬P.Used b s := by
    intro s
    constructor
    · rintro hs ⟨y,hy⟩
      exact (L.flip_used hw hr hd hy _).mp ⟨b,P.reverse hy⟩ hs
    · intro hs
      obtain ⟨v,hv⟩ := L.missing_disjoint hw he s hs
      have hz : P.Used v (P.rev s) := ⟨u,P.reverse hv⟩
      rw [L.flip_used hw hr hd hv _, L.flip_used hw hr hd he _] at hz
      exact not_not.mp hz
  exact ⟨⟨fun x => P.Used x a, P.Used b, opp, use_iff⟩, hb, hb⟩

namespace Sides

variable (B : P.Sides)

abbrev L := {x : V // B.left x}
abbrev R := {x : V // ¬B.left x}
abbrev I := {i : D // B.pos i}

theorem left_of_arc {x y : V} {s : D} (h : P.arc x s y) :
    B.left x ↔ B.pos s :=
  (B.use_iff x s).mp ⟨y,h⟩

theorem right_of_arc {x y : V} {s : D} (h : P.arc x s y) :
    B.left y ↔ ¬B.pos s :=
  (B.left_of_arc (P.reverse h)).trans (B.opp _)

theorem matching_exists (i : B.I) (x : B.L) :
    ∃ y : B.R, P.arc x.1 i.1 y.1 := by
  obtain ⟨y,hy⟩ := (B.use_iff x.1 i.1).mpr (iff_of_true x.2 i.2)
  exact ⟨⟨y, fun h => (B.right_of_arc hy).mp h i.2⟩, hy⟩

noncomputable def partner (i : B.I) (x : B.L) : B.R :=
  Classical.choose (B.matching_exists i x)

theorem partner_arc (i : B.I) (x : B.L) : P.arc x.1 i.1 (B.partner i x).1 :=
  Classical.choose_spec (B.matching_exists i x)

theorem partner_bijective (i : B.I) : Function.Bijective (B.partner i) := by
  constructor
  · intro x y he
    have h := P.reverse (B.partner_arc i x)
    rw [he] at h
    exact Subtype.ext (P.out h (P.reverse (B.partner_arc i y)))
  · intro y
    obtain ⟨x,hx⟩ := (B.use_iff y.1 (P.rev i.1)).mpr
      (iff_of_false y.2 (fun h => (B.opp _).mp h i.2))
    have hh := P.reverse hx
    rw [P.flip] at hh
    let z : B.L := ⟨x, (B.left_of_arc hh).mpr i.2⟩
    exact ⟨z, Subtype.ext (P.out (B.partner_arc i z) hh)⟩

noncomputable def matching (i : B.I) : B.L ≃ B.R :=
  Equiv.ofBijective _ (B.partner_bijective i)

theorem matching_arc (i : B.I) (x : B.L) : P.arc x.1 i.1 (B.matching i x).1 :=
  B.partner_arc i x

noncomputable def norm (a i : B.I) : B.L ≃ B.L :=
  (B.matching i).trans (B.matching a).symm

theorem norm_eq (a i : B.I) (x : B.L) :
    B.matching a (B.norm a i x) = B.matching i x :=
  (B.matching a).apply_symm_apply _

def Commutes (a : B.I) : Prop :=
  ∀ i j x, B.norm a i (B.norm a j x) = B.norm a j (B.norm a i x)

theorem relative (E : P.Layout H) (a i : B.I) (x : B.L) :
    E.pos (B.norm a i x).1 = E.pos x.1 + E.dir i.1 - E.dir a.1 := by
  have he := (E.exact_arc _ _ _).mp (B.matching_arc a (B.norm a i x))
  rw [B.norm_eq, (E.exact_arc _ _ _).mp (B.matching_arc i x)] at he
  exact eq_sub_of_add_eq he.symm

theorem commute (E : P.Layout H) (a : B.I) : B.Commutes a := by
  intro i j x
  apply Subtype.ext
  apply E.pos_inj
  rw [B.relative E, B.relative E, B.relative E, B.relative E]
  abel

end Sides

def Matched (P : Pattern V D) : Prop :=
  ∃ (B : P.Sides) (a : B.I), B.Commutes a

theorem Layout.matched [Fintype D] (E : P.Layout H)
    (hc : P.Connected) {k : ℕ} (hr : P.Regular k)
    (hd : Fintype.card D = 2*k) (hw : E.Boundary)
    {b u : V} {a : D} (he : P.arc b a u) : P.Matched := by
  obtain ⟨B,_,ha⟩ := E.sides hc hr hd hw he
  exact ⟨B, ⟨a,ha⟩, B.commute E _⟩

end TightCayley.Pattern
