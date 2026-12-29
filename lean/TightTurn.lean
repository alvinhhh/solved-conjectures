import TightCoset

/-! A labeled three-layer extension is allowed a single wrap permutation.
The positive moves commute, are bijective and generate a transitive action. -/

namespace TightCayley.Pattern.Sides

variable {V D : Type} {P : Pattern V D} (B : P.Sides) (a : B.I)

/-- Positive moves act by a normalized matching on every layer.
On crossing from layer two to zero there is a common extra permutation. -/
noncomputable def turn (c : B.L → B.L) (i : B.I) (v : B.L × Fin 3) : B.L × Fin 3 :=
  (B.norm a i (if v.2 = 2 then c v.1 else v.1), v.2 + 1)

theorem norm_self (x : B.L) : B.norm a a x = x :=
  (B.matching a).symm_apply_apply x

theorem turn_commutes (ha : B.Commutes a) {c : B.L → B.L}
    (h : Preserves (fun i => ⇑(B.norm a i)) c) (i j : B.I) (v : B.L × Fin 3) :
    B.turn a c i (B.turn a c j v) = B.turn a c j (B.turn a c i v) := by
  apply Prod.ext
  · unfold turn
    dsimp only
    by_cases hv : v.2 + 1 = 2
    · rw [ite_eq_left hv,ite_eq_left hv,h,h,ha i j]
    · rw [ite_eq_right hv,ite_eq_right hv,ha i j]
  · rfl

theorem turn_inj {c : B.L → B.L} (h : Function.Injective c) (i : B.I) :
    Function.Injective (B.turn a c i) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ e
  have st : s + 1 = t + 1 := congrArg Prod.snd e
  have he := add_right_cancel st
  subst t
  have e' := (B.norm a i).injective (congrArg Prod.fst e)
  change (if s = 2 then c x else x) = (if s = 2 then c y else y) at e'
  have ex : x = y := by
    by_cases hs : s = 2
    · rw [ite_eq_left hs,ite_eq_left hs] at e'
      exact h e'
    · simpa only [ite_eq_right hs] using e'
  rw [ex]

theorem turn_spans [Finite V] (hc : P.Connected) (r : B.L) {c : B.L → B.L}
    (h : Function.Injective c) : Spans (B.turn a c) (r,0) := by
  intro C h0 hs
  have back (x : B.L × Fin 3) (hx : C (B.turn a c a x)) : C x := by
    let F (z : {v // C v}) : {v // C v} := ⟨B.turn a c a z.1,hs a _ z.2⟩
    have hf : Function.Injective F := by
      intro v w e
      exact Subtype.ext (B.turn_inj a h a (congrArg Subtype.val e))
    obtain ⟨v,hv⟩ := Finite.surjective_of_injective hf ⟨B.turn a c a x,hx⟩
    have e : v.1 = x := B.turn_inj a h a (congrArg Subtype.val hv)
    exact e ▸ v.2
  have first : ∀ x : B.L, C (x,0) := by
    refine B.spans a hc r (fun x => C (x,0)) h0 ?_
    intro i x hx
    apply back
    simpa only [turn, show (0 : Fin 3) ≠ 2 by decide, ite_false, B.norm_self] using hs i (x,0) hx
  rintro ⟨x,j⟩
  have e : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) j
  have one : C (x,1) := by
    simpa only [turn, show (0 : Fin 3) ≠ 2 by decide, ite_false, B.norm_self, zero_add] using
      hs a _ (first x)
  rcases e with rfl | rfl | rfl
  · exact first x
  · exact one
  · simpa only [turn, show (1 : Fin 3) ≠ 2 by decide, ite_false, B.norm_self,
      show (1 : Fin 3) + 1 = 2 by decide] using hs a _ one

theorem twist_exists [Finite V] (hc : P.Connected) (ha : B.Commutes a) (r u : B.L) :
    ∃ c : B.L → B.L, Function.Injective c ∧ Preserves (fun i => ⇑(B.norm a i)) c ∧ c r = u := by
  obtain ⟨G,h0,tr⟩ := B.group a hc ha r
  refine ⟨fun x => x + u, fun _ _ e => add_right_cancel e,?_,?_⟩
  · intro i x
    dsimp only
    rw [tr i x,tr i (x + u),add_right_comm]
  · change r + u = u
    rw [← h0,zero_add]

end TightCayley.Pattern.Sides
