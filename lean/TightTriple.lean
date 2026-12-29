import TightMatching
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Basic.Finite.Prod

/-! The matching criterion constructs a host with three layers. -/

namespace TightCayley.Pattern

variable {V D : Type} {P : Pattern V D}

namespace Sides

variable (B : P.Sides) (a : B.I) (r : B.L)

open scoped Classical

noncomputable def level (x : V) : Fin 3 := if B.left x then 0 else 1

theorem level_step (x y : V) : B.level y = B.level x + 1 ↔ B.left x ∧ ¬B.left y := by
  by_cases hx : B.left x <;> by_cases hy : B.left y <;>
    simp [level, hx, hy]

noncomputable def position (x : V) : B.L × Fin 3 := (B.index a x, B.level x)

theorem position_inj : Function.Injective (B.position a) := by
  intro x y h
  have idx : B.index a x = B.index a y := congrArg Prod.fst h
  have lvl : B.level x = B.level y := congrArg Prod.snd h
  apply B.index_injective a idx
  have detect (z : V) : B.left z ↔ B.level z = 0 := by
    by_cases hz : B.left z <;> simp [level,hz]
  rw [detect x,detect y,lvl]

theorem position_left (x : B.L) : B.position a x.1 = (x,0) := by
  simp only [position, index_left, level, x.2, ite_true]

theorem position_right (x : B.L) : B.position a (B.matching a x).1 = (x,1) := by
  have hn := (B.matching a x).2
  rw [position, B.index_right, Equiv.symm_apply_apply, level, ite_eq_right hn]

theorem omitted (w : B.L × Fin 3) :
    (¬∃ x, B.position a x = w) ↔ w.2 = 2 := by
  obtain ⟨u,j⟩ := w
  constructor
  · intro h
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) j
    rcases hj with rfl | rfl | h2
    · exact (h ⟨u.1,B.position_left a u⟩).elim
    · exact (h ⟨_,B.position_right a u⟩).elim
    · exact h2
  · rintro h ⟨x,hx⟩
    have bad : B.level x = 2 := (congrArg Prod.snd hx).trans h
    by_cases hl : B.left x <;> simp [level, hl] at bad

variable [AddCommGroup B.L]

noncomputable def direction (s : D) : B.L × Fin 3 :=
  if h : B.pos s then (B.norm a ⟨s,h⟩ r,1)
  else -(B.norm a ⟨P.rev s,(B.opp s).mpr h⟩ r,1)

theorem dir_pos (i : B.I) : B.direction a r i.1 = (B.norm a i r,1) := by
  rw [direction, dite_eq_left i.2]

theorem dir_neg (s : D) : B.direction a r (P.rev s) = -B.direction a r s := by
  by_cases hp : B.pos s
  · have hn : ¬B.pos (P.rev s) := fun h => (B.opp s).mp h hp
    rw [direction, direction, dite_eq_right hn, dite_eq_left hp]
    have hh : (⟨P.rev (P.rev s),(B.opp _).mpr hn⟩ : B.I) = ⟨s,hp⟩ := by
      apply Subtype.ext
      exact P.flip s
    rw [hh]
  · rw [direction, direction, dite_eq_left ((B.opp s).mpr hp), dite_eq_right hp, neg_neg]

theorem exact_pos (htr : ∀ i x, B.norm a i x = x + B.norm a i r)
    (i : B.I) (x y : V) :
    P.arc x i.1 y ↔ B.position a y = B.position a x + B.direction a r i.1 := by
  rw [B.positive_arc, B.dir_pos, Prod.ext_iff]
  change (_ ∧ _ ∧ _) ↔
    B.index a y = B.index a x + B.norm a i r ∧ B.level y = B.level x + 1
  rw [B.level_step, ← htr]
  exact ⟨fun h => ⟨h.2.2,h.1,h.2.1⟩, fun h => ⟨h.2.1,h.2.2,h.1⟩⟩

theorem exact_all (htr : ∀ i x, B.norm a i x = x + B.norm a i r)
    (x : V) (s : D) (y : V) :
    P.arc x s y ↔ B.position a y = B.position a x + B.direction a r s := by
  by_cases hp : B.pos s
  · exact B.exact_pos a r htr ⟨s,hp⟩ x y
  have flip : P.arc x s y ↔ P.arc y (P.rev s) x :=
    ⟨P.reverse, fun h => by simpa only [P.flip s] using P.reverse h⟩
  have rev := B.exact_pos a r htr ⟨P.rev s,(B.opp s).mpr hp⟩ y x
  change P.arc y (P.rev s) x ↔ _ = _ + B.direction a r (P.rev s) at rev
  rw [flip, rev, B.dir_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]

theorem dir_inj (htr : ∀ i x, B.norm a i x = x + B.norm a i r) :
    Function.Injective (B.direction a r) := by
  have seen (s : D) : ∃ x y, P.arc x s y := by
    by_cases hp : B.pos s
    · exact ⟨_,_,B.matching_arc ⟨s,hp⟩ r⟩
    · have h := P.reverse (B.matching_arc ⟨P.rev s,(B.opp s).mpr hp⟩ r)
      change P.arc _ (P.rev (P.rev s)) _ at h
      rw [P.flip] at h
      exact ⟨_,_,h⟩
  intro i j hij
  obtain ⟨x,y,he⟩ := seen i
  apply P.unique he
  rw [B.exact_all a r htr, ← hij]
  exact (B.exact_all a r htr _ _ _).mp he

theorem builds [Finite V] (htr : ∀ i x, B.norm a i x = x + B.norm a i r) :
    P.Realizable := by
  let E : P.Layout (B.L × Fin 3) := {
    pos := B.position a
    dir := B.direction a r
    pos_inj := B.position_inj a
    dir_inj := B.dir_inj a r htr
    dir_ne := by
      intro s h
      exact P.simple ((B.exact_all a r htr r.1 s r.1).mpr (by rw [h,add_zero]))
    neg := B.dir_neg a r
    exact_arc := B.exact_all a r htr
  }
  refine ⟨B.L × Fin 3, inferInstance, inferInstance, E, ?_⟩
  intro w hw s
  have h2 := (B.omitted a w).mp hw
  apply of_not_not
  intro bad
  have hbad := (B.omitted a (w + B.direction a r s)).mp bad
  change w.2 + (B.direction a r s).2 = 2 at hbad
  rw [h2, direction] at hbad
  split at hbad
  · exact (by decide : (2 : Fin 3) + 1 ≠ 2) hbad
  · exact (by decide : (2 : Fin 3) + -1 ≠ 2) hbad

end Sides

theorem Matched.realize [Finite V] [Nonempty V] (hm : P.Matched) (hc : P.Connected) :
    P.Realizable := by
  obtain ⟨B,a,ha⟩ := hm
  obtain ⟨x⟩ := ‹Nonempty V›
  let r := B.index a x
  obtain ⟨G,_,htr⟩ := B.group a hc ha r
  exact B.builds a r htr

end TightCayley.Pattern
