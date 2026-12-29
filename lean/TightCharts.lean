import TightWinding

/-! Read the parameter from any realization.  The first matching
gives canonical coordinates for all three layers, including the holes. -/

namespace TightCayley.Pattern.Layout

variable {V D H : Type} {P : Pattern V D} [AddCommGroup H]
    (E : P.Layout H) (B : P.Sides) (a : B.I)
open scoped Classical

theorem left_level (y : H) : E.shade B y = 0 ↔ ∃ r : B.L, E.pos r.1 = y := by
  constructor
  · intro h
    have hv : ∃ x, E.pos x = y := by
      by_contra bad
      have e := (E.shade_hole B y).mpr bad
      rw [h] at e
      exact (by decide : (0 : Fin 3) ≠ 2) e
    obtain ⟨x,rfl⟩ := hv
    rw [E.shade_vertex] at h
    have hx : B.left x := by
      by_contra bad
      simp [Sides.level,bad] at h
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨r,rfl⟩
    rw [E.shade_vertex,Sides.level,ite_eq_left r.2]

theorem key_exists (hw : E.Boundary) (r : B.L) : ∃! u : B.L, E.Key a r u := by
  have h : E.shade B (E.pos r.1 + E.dir a.1 + E.dir a.1 + E.dir a.1) = 0 := by
    rw [E.shade_forward B hw a,E.shade_forward B hw a,E.shade_forward B hw a,
      (E.left_level B _).mpr ⟨r,rfl⟩]
    decide
  obtain ⟨u,hu⟩ := (E.left_level B _).mp h
  exact ⟨u,hu,fun _ he => Subtype.ext (E.pos_inj (Eq.trans he hu.symm))⟩

noncomputable def wind (hw : E.Boundary) (r : B.L) : B.L :=
  Classical.choose (E.key_exists B a hw r).exists

theorem wind_key (hw : E.Boundary) (r : B.L) :
    E.pos (E.wind B a hw r).1 = E.pos r.1 + E.dir a.1 + E.dir a.1 + E.dir a.1 :=
  Classical.choose_spec (E.key_exists B a hw r).exists

theorem wind_preserves (hw : E.Boundary) :
    Preserves (fun i => ⇑(B.norm a i)) (E.wind B a hw) := by
  intro i r
  apply Subtype.ext
  apply E.pos_inj
  dsimp only
  rw [E.wind_key,B.relative E,B.relative E,E.wind_key]
  abel

noncomputable def point (v : B.L × Fin 3) : H := E.pos v.1.1 + v.2.val • E.dir a.1

theorem point_pos (x : V) : E.point B a (B.position a x) = E.pos x := by
  by_cases hx : B.left x
  · let y : B.L := ⟨x,hx⟩
    change E.point B a (B.position a y.1) = E.pos y.1
    rw [B.position_left]
    simp [point]
  · let y : B.R := ⟨x,hx⟩
    let r := (B.matching a).symm y
    have he : x = (B.matching a r).1 :=
      congrArg Subtype.val ((B.matching a).apply_symm_apply y).symm
    rw [he,B.position_right,(E.exact_arc _ _ _).mp (B.matching_arc a r)]
    simp [point,one_nsmul]

theorem point_level (hw : E.Boundary) (x : B.L) (j : Fin 3) :
    E.shade B (E.point B a (x,j)) = j := by
  have h0 := (E.left_level B (E.pos x.1)).mpr ⟨x,rfl⟩
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) j
  rcases hj with rfl | rfl | rfl
  · simpa [point] using h0
  · change E.shade B (E.pos x.1 + (1 : ℕ) • E.dir a.1) = 1
    rw [one_nsmul,E.shade_forward B hw a,h0,zero_add]
  · change E.shade B (E.pos x.1 + (2 : ℕ) • E.dir a.1) = 2
    rw [two_nsmul,← add_assoc,E.shade_forward B hw a,E.shade_forward B hw a,h0]
    decide

theorem point_bijective (hw : E.Boundary) : Function.Bijective (E.point B a) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩ e
    have h := E.point_level B a hw x i
    rw [e,E.point_level B a hw] at h
    subst j
    exact Prod.ext (Subtype.ext (E.pos_inj (add_right_cancel e))) rfl
  · intro w
    by_cases hx : ∃ x, E.pos x = w
    · obtain ⟨x,rfl⟩ := hx
      exact ⟨_,E.point_pos B a x⟩
    · have zero : E.shade B (w - E.dir a.1 - E.dir a.1) = 0 := by
        have h := E.shade_forward B hw a (w - E.dir a.1 - E.dir a.1)
        have h' := E.shade_forward B hw a (w - E.dir a.1)
        rw [sub_add_cancel] at h
        rw [sub_add_cancel,(E.shade_hole B w).mpr hx,h] at h'
        exact (by decide : ∀ t : Fin 3, 2 = t + 1 + 1 → t = 0) _ h'
      obtain ⟨r,hr⟩ := (E.left_level B _).mp zero
      refine ⟨(r,2),?_⟩
      change E.pos r.1 + (2 : ℕ) • E.dir a.1 = w
      rw [hr,two_nsmul,← add_assoc,sub_add_cancel,sub_add_cancel]

theorem point_turn (hw : E.Boundary) (i : B.I) (v : B.L × Fin 3) :
    E.point B a (B.turn a (E.wind B a hw) i v) = E.point B a v + E.dir i.1 := by
  obtain ⟨x,j⟩ := v
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) j
  rcases hj with rfl | rfl | rfl
  · change E.pos (B.norm a i x).1 + (1 : ℕ) • E.dir a.1 =
      E.pos x.1 + (0 : ℕ) • E.dir a.1 + E.dir i.1
    rw [B.relative E,one_nsmul,zero_nsmul,add_zero,sub_add_cancel]
  · change E.pos (B.norm a i x).1 + (2 : ℕ) • E.dir a.1 =
      E.pos x.1 + (1 : ℕ) • E.dir a.1 + E.dir i.1
    rw [B.relative E,one_nsmul,two_nsmul]
    abel
  · change E.pos (B.norm a i (E.wind B a hw x)).1 + (0 : ℕ) • E.dir a.1 =
      E.pos x.1 + (2 : ℕ) • E.dir a.1 + E.dir i.1
    rw [B.relative E,E.wind_key,zero_nsmul,two_nsmul]
    abel

end TightCayley.Pattern.Layout
