import TightTurn

/-! Construct every wrap parameter without an explicit quotient of an
infinite group. The layer moves give the desired finite group action. -/

namespace TightCayley.Pattern

variable {V D H : Type} {P : Pattern V D} [AddCommGroup H]

def Layout.Key (E : P.Layout H) {B : P.Sides} (a : B.I) (r u : B.L) : Prop :=
  E.pos u.1 = E.pos r.1 + E.dir a.1 + E.dir a.1 + E.dir a.1

namespace Sides

variable (B : P.Sides) (a : B.I) (c : B.L → B.L)
open scoped Classical

noncomputable def signed (d : B.I → H) (s : D) : H :=
  if h : B.pos s then d ⟨s,h⟩ else -d ⟨P.rev s,(B.opp s).mpr h⟩

theorem signed_pos (d : B.I → H) (i : B.I) : B.signed d i.1 = d i := by
  rw [signed,dite_eq_left i.2]

theorem signed_neg (d : B.I → H) (s : D) : B.signed d (P.rev s) = - B.signed d s := by
  by_cases h : B.pos s
  · have hn : ¬B.pos (P.rev s) := fun h' => (B.opp s).mp h' h
    rw [signed,signed,dite_eq_right hn,dite_eq_left h]
    have he : (⟨P.rev (P.rev s),(B.opp _).mpr hn⟩ : B.I) = ⟨s,h⟩ := Subtype.ext (P.flip s)
    rw [he]
  · rw [signed,signed,dite_eq_left ((B.opp s).mpr h),dite_eq_right h,neg_neg]

theorem turn_arc (i : B.I) (x y : V) :
    P.arc x i.1 y ↔ B.position a y = B.turn a c i (B.position a x) := by
  have h : B.level x ≠ 2 := by by_cases e : B.left x <;> simp [level,e]
  rw [B.positive_arc,Prod.ext_iff]
  change _ ↔ B.index a y = B.norm a i (if B.level x = 2 then c (B.index a x)
    else B.index a x) ∧ B.level y = B.level x + 1
  rw [ite_eq_right h,B.level_step]
  exact ⟨fun e => ⟨e.2.2,e.1,e.2.1⟩, fun e => ⟨e.2.1,e.2.2,e.1⟩⟩

variable {c} (φ : B.L × Fin 3 ≃ H) (d : B.I → H)
    (step : ∀ i v, φ (B.turn a c i v) = φ v + d i)

include step in
theorem signed_arcs (x : V) (s : D) (y : V) : P.arc x s y ↔
    φ (B.position a y) = φ (B.position a x) + B.signed d s := by
  have hf (i : B.I) (u v : V) : P.arc u i.1 v ↔
      φ (B.position a v) = φ (B.position a u) + B.signed d i.1 := by
    rw [B.turn_arc a c, B.signed_pos, ← step, φ.injective.eq_iff]
  by_cases h : B.pos s
  · exact hf ⟨s,h⟩ x y
  have flip : P.arc x s y ↔ P.arc y (P.rev s) x :=
    ⟨P.reverse, fun e => by simpa only [P.flip s] using P.reverse e⟩
  have he := hf ⟨P.rev s,(B.opp s).mpr h⟩ y x
  change P.arc y (P.rev s) x ↔ _ = _ + B.signed d (P.rev s) at he
  rw [flip,he, B.signed_neg, ← sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm]

include step in
theorem signed_layout (r : B.L) :
    ∃ E : P.Layout H, E.Boundary ∧ E.Key a r (c r) := by
  have arc := B.signed_arcs a φ d step
  have seen (s : D) : ∃ x y, P.arc x s y := by
    by_cases hp : B.pos s
    · exact ⟨_,_,B.matching_arc ⟨s,hp⟩ r⟩
    · have h := P.reverse (B.matching_arc ⟨P.rev s,(B.opp s).mpr hp⟩ r)
      change P.arc _ (P.rev (P.rev s)) _ at h
      rw [P.flip] at h
      exact ⟨_,_,h⟩
  let E : P.Layout H := {
    pos := fun x => φ (B.position a x)
    dir := B.signed d
    pos_inj := φ.injective.comp (B.position_inj a)
    dir_inj := by
      intro i j h
      obtain ⟨x,y,hxy⟩ := seen i
      apply P.unique hxy
      rw [arc,← h]
      exact (arc _ _ _).mp hxy
    dir_ne := by
      intro s h
      exact P.simple ((arc r.1 s r.1).mpr (by rw [h,add_zero]))
    neg := B.signed_neg d
    exact_arc := arc
  }
  have hole (w : H) : (¬∃ x, E.pos x = w) ↔ (φ.symm w).2 = 2 := by
    rw [← B.omitted a]
    simp only [E, Equiv.eq_symm_apply]
  have inc (i : B.I) (w : H) : (φ.symm (w + d i)).2 = (φ.symm w).2 + 1 := by
    have e := step i (φ.symm w)
    rw [φ.apply_symm_apply] at e
    rw [← e,φ.symm_apply_apply]
    rfl
  refine ⟨E,?_,?_⟩
  · intro w hw s
    apply of_not_not
    intro bad
    have h1 := (hole _).mp hw
    have h2 := (hole _).mp bad
    change (φ.symm (w + B.signed d s)).2 = 2 at h2
    by_cases hp : B.pos s
    · rw [signed,dite_eq_left hp,inc,h1] at h2
      exact (by decide : (2 : Fin 3) + 1 ≠ 2) h2
    · rw [signed,dite_eq_right hp] at h2
      let i : B.I := ⟨P.rev s,(B.opp _).mpr hp⟩
      have e := inc i (w + -d i)
      rw [add_assoc,neg_add_cancel,add_zero,h1,h2] at e
      exact (by decide : (2 : Fin 3) ≠ 2 + 1) e
  · change φ (B.position a (c r).1) = φ (B.position a r.1) + B.signed d a.1 +
      B.signed d a.1 + B.signed d a.1
    rw [B.position_left,B.position_left,B.signed_pos,← step,← step,← step]
    simp [turn,B.norm_self]

theorem every_key [Finite V] (hc : P.Connected) (ha : B.Commutes a) (r u : B.L) :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Finite A) (E : P.Layout A),
      E.Boundary ∧ E.Key a r u := by
  obtain ⟨c,inj,h,rfl⟩ := B.twist_exists a hc ha r u
  obtain ⟨G,_,step⟩ := group_from_moves (B.turn a c) (r,0)
    (B.turn_spans a hc r inj) (B.turn_commutes a ha h)
    (fun i => Finite.surjective_of_injective (B.turn_inj a inj i))
  exact ⟨B.L × Fin 3,G,inferInstance,
    B.signed_layout a (Equiv.refl _) (fun i => B.turn a c i (r,0)) step r⟩

end Sides
end TightCayley.Pattern
