import TightTriple
import Mathlib.Algebra.Group.Hom.Defs

/-! In any endpoint realization, the omitted set is a fiber of an
epimorphism onto the three-element group. No parity condition is used. -/

namespace TightCayley.Pattern

variable {V D H : Type} {P : Pattern V D} [AddCommGroup H]

namespace Layout

variable (E : P.Layout H) (B : P.Sides)

open scoped Classical

noncomputable def shade (w : H) : Fin 3 :=
  if h : ∃ x, E.pos x = w then B.level (Classical.choose h) else 2

theorem shade_vertex (x : V) : E.shade B (E.pos x) = B.level x := by
  have h : ∃ y, E.pos y = E.pos x := ⟨x,rfl⟩
  rw [shade, dite_eq_left h, E.pos_inj (Classical.choose_spec h)]

theorem shade_hole (w : H) : E.shade B w = 2 ↔ ¬∃ x, E.pos x = w := by
  constructor
  · rintro h ⟨x,rfl⟩
    rw [E.shade_vertex] at h
    by_cases hx : B.left x <;> simp [Sides.level,hx] at h
  · intro h
    rw [shade,dite_eq_right h]

theorem shade_forward (hw : E.Boundary) (i : B.I) (w : H) :
    E.shade B (w + E.dir i.1) = E.shade B w + 1 := by
  by_cases hx : ∃ x, E.pos x = w
  · obtain ⟨x,rfl⟩ := hx
    rw [E.shade_vertex]
    by_cases hl : B.left x
    · obtain ⟨y,hy⟩ := (B.use_iff x i.1).mpr (iff_of_true hl i.2)
      rw [← (E.exact_arc _ _ _).mp hy, E.shade_vertex]
      exact (B.level_step x y).mpr ⟨hl,fun h => (B.right_of_arc hy).mp h i.2⟩
    · have hgap : ¬∃ y, E.pos y = E.pos x + E.dir i.1 :=
        fun h => hl (((B.use_iff x i.1).mp ((E.used_iff _ _).mpr h)).mpr i.2)
      rw [(E.shade_hole B _).mpr hgap, Sides.level, ite_eq_right hl]
      decide
  · obtain ⟨x,he⟩ := hw _ hx i.1
    have hl : B.left x := by
      by_contra hh
      have hn : ¬B.pos (P.rev i.1) := fun h => (B.opp _).mp h i.2
      obtain ⟨y,hy⟩ := (B.use_iff x (P.rev i.1)).mpr (iff_of_false hh hn)
      apply hx
      refine ⟨y,?_⟩
      rw [(E.exact_arc _ _ _).mp hy, he, E.neg, add_neg_cancel_right]
    rw [← he, E.shade_vertex, (E.shade_hole B _).mpr hx, Sides.level, ite_eq_left hl]
    decide

theorem shade_step (hw : E.Boundary) (s : D) (w : H) :
    E.shade B (w + E.dir s) = E.shade B w + (if B.pos s then 1 else -1) := by
  by_cases hp : B.pos s
  · rw [ite_eq_left hp]
    exact E.shade_forward B hw ⟨s,hp⟩ w
  · have h := E.shade_forward B hw ⟨P.rev s,(B.opp _).mpr hp⟩ (w + E.dir s)
    change E.shade B (w + E.dir s + E.dir (P.rev s)) = E.shade B (w + E.dir s) + 1 at h
    rw [E.neg,add_neg_cancel_right] at h
    rw [ite_eq_right hp, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq h.symm

theorem ambient_spans (hc : P.Connected) (hw : E.Boundary) (b : V) (i : D) :
    Spans (fun s x => x + E.dir s) (E.pos b) := by
  intro C hb step
  have all : ∀ x, C (E.pos x) := by
    refine hc b (fun x => C (E.pos x)) hb ?_
    intro x s y hx he
    rw [(E.exact_arc _ _ _).mp he]
    exact step s _ hx
  intro w
  by_cases hv : ∃ x, E.pos x = w
  · obtain ⟨x,rfl⟩ := hv
    exact all x
  obtain ⟨x,hx⟩ := hw w hv i
  have he : C (E.pos x + E.dir (P.rev i)) := step _ _ (all x)
  rw [hx,E.neg,add_neg_cancel_right] at he
  exact he

theorem index_three (hc : P.Connected) (hw : E.Boundary) (b : V) (i : B.I) :
    ∃ (χ : H →+ Fin 3) (r : Fin 3), Function.Surjective χ ∧
      ∀ w, (¬∃ v, E.pos v = w) ↔ χ w = r := by
  have common (x : H) : ∀ y, E.shade B (x + y) - E.shade B y =
      E.shade B (x + E.pos b) - E.shade B (E.pos b) := by
    refine E.ambient_spans hc hw b i.1
      (fun y => E.shade B (x + y) - E.shade B y =
        E.shade B (x + E.pos b) - E.shade B (E.pos b)) rfl ?_
    intro s y hy
    change E.shade B (x + (y + E.dir s)) - E.shade B (y + E.dir s) = _
    rw [← add_assoc, E.shade_step B hw, E.shade_step B hw, add_sub_add_right_eq_sub]
    exact hy
  let χ : H →+ Fin 3 := {
    toFun x := E.shade B x - E.shade B 0
    map_zero' := sub_self _
    map_add' := by
      intro x y
      have e := (common x y).trans (common x 0).symm
      rw [add_zero] at e
      rw [← e]
      abel
  }
  have h1 : χ (E.dir i.1) = 1 := by
    change E.shade B (E.dir i.1) - E.shade B 0 = 1
    have e := E.shade_forward B hw i 0
    rw [zero_add] at e
    rw [e,add_sub_cancel_left]
  refine ⟨χ,2 - E.shade B 0,?_,?_⟩
  · intro y
    have hy : y = 0 ∨ y = 1 ∨ y = 2 := (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) y
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, χ.map_zero⟩
    · exact ⟨_,h1⟩
    · exact ⟨E.dir i.1 + E.dir i.1, by rw [χ.map_add,h1]; decide⟩
  · intro w
    change (¬∃ v, E.pos v = w) ↔ E.shade B w - E.shade B 0 = 2 - E.shade B 0
    rw [← E.shade_hole B, sub_left_inj]

theorem even_or_odd [Fintype D] [Nonempty V]
    (hc : P.Connected) {k : ℕ} (hr : P.Regular k) (hk : 0 < k)
    (hd : Fintype.card D = 2*k) (hw : E.Boundary) :
    ∃ (χ : H →+ Fin 3) (r : Fin 3), Function.Surjective χ ∧
      ∀ w, (¬∃ v, E.pos v = w) ↔ χ w = r := by
  obtain ⟨b⟩ := ‹Nonempty V›
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < (P.directions b).card by rw [hr b]; exact hk)
  obtain ⟨x,hx⟩ := (P.mem_directions b s).mp hs
  obtain ⟨C,_,ha⟩ := E.sides hc hr hd hw hx
  exact E.index_three C hc hw b ⟨s,ha⟩

end Layout
end TightCayley.Pattern
