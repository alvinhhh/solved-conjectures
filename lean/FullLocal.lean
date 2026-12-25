import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preference lemmas and the critical proposal size for full local stability

Smaller ranks are better. Preference is the existence of a matching to a top
subset of winners, weakly improving every assigned name and strictly improving
at least one. No disjointness of the alternative and the winners is assumed.
-/
namespace FullLocal
open Finset

variable {C : Type} [DecidableEq C]

def Top (p : C → ℕ) (W A : Finset C) : Prop :=
  A ⊆ W ∧ ∀ x ∈ A, ∀ y ∈ W, y ∉ A → p x < p y

def Pref (p : C → ℕ) (W T : Finset C) : Prop :=
  ∃ f : C → C, Set.InjOn f T ∧ Top p W (T.image f) ∧
    (∀ x ∈ T, p x ≤ p (f x)) ∧ ∃ x ∈ T, p x < p (f x)

variable {p r : C → ℕ} {W T A P : Finset C} {z : C}

/-- An assignment back into the committee cannot improve even further. -/
theorem Pref.no_return (h : Pref p W T) {g : C → C}
    (inj : Set.InjOn g T) (into : ∀ x ∈ T, g x ∈ W)
    (back : ∀ x ∈ T, p (g x) ≤ p x) : False := by
  obtain ⟨f, hf, top, weak, strict⟩ := h
  have sub : T.image g ⊆ T.image f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    by_contra hn
    have worse := top.2 (f x) (mem_image_of_mem f hx) (g x) (into x hx) hn
    exact (not_lt_of_ge ((back x hx).trans (weak x hx))) worse
  have he : T.image g = T.image f := eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj, card_image_of_injOn hf])
  have lt : ∑ x ∈ T, p (g x) < ∑ x ∈ T, p (f x) := by
    apply sum_lt_sum (fun x hx => (back x hx).trans (weak x hx))
    obtain ⟨x, hx, hs⟩ := strict
    exact ⟨x, hx, lt_of_le_of_lt (back x hx) hs⟩
  have eq := congrArg (fun S : Finset C => ∑ x ∈ S, p x) he
  simp only [sum_image inj, sum_image hf] at eq
  exact (ne_of_lt lt) eq

theorem Pref.outsider (h : Pref p W T) : ∃ z ∈ T, z ∉ W := by
  by_contra! hall
  exact h.no_return (g := id) (fun _ _ _ _ e => e) hall (fun _ _ => le_rfl)

/-- Apply to the two orders on the control names, after removing the common prefix. -/
theorem opposite (rev : ∀ a b, r a ≤ r b → p b ≤ p a)
    (h : Pref p W T) : ¬ Pref r W T := by
  rintro ⟨g, hg, top, weak, _⟩
  exact h.no_return hg (fun x hx => top.1 (mem_image_of_mem g hx))
    (fun x hx => rev x (g x) (weak x hx))

omit [DecidableEq C] in
theorem Top.contained (h : Top p W A) (sub : P ⊆ W) (size : A.card ≤ P.card)
    (early : ∀ x ∈ P, ∀ y ∈ W, y ∉ P → p x < p y) : A ⊆ P := by
  intro y hy
  by_contra hn
  have inc : P ⊆ A := by
    intro x hx
    by_contra hnx
    exact (not_lt_of_ge (early x hx y (h.1 hy) hn).le) (h.2 y hy x (sub hx) hnx)
  exact hn ((eq_of_subset_of_card_le inc size).symm ▸ hy : y ∈ P)

/-- If only z outside W can outrank any of its first |P| names, a small
improving set must use z. -/
theorem Pref.forced (h : Pref p W T) (sub : P ⊆ W) (size : T.card ≤ P.card)
    (early : ∀ x ∈ P, ∀ y ∈ W, y ∉ P → p x < p y)
    (late : ∀ x ∈ P, ∀ y ∉ W, y ≠ z → p x < p y) : z ∈ T := by
  obtain ⟨y, hy, out⟩ := h.outsider
  obtain ⟨f, hf, top, weak, _⟩ := h
  have fy := top.contained sub (by rwa [card_image_of_injOn hf]) early
    (mem_image_of_mem f hy)
  by_contra hz
  exact (not_lt_of_ge (weak y hy)) (late (f y) fy y out (by rintro rfl; exact hz hy))

/-- A voter with an elected favorite requires it in any improving set. -/
theorem Pref.favorite (h : Pref p W T) (inW : z ∈ W)
    (first : ∀ b, b ≠ z → p z < p b) : z ∈ T := by
  obtain ⟨f, _, top, weak, x, hx, _⟩ := h
  have hz : z ∈ T.image f := by
    by_contra no
    have hfx := mem_image_of_mem f hx
    have bad := top.2 _ hfx z inW no
    exact (not_lt_of_ge (first (f x) (by intro e; exact no (e ▸ hfx))).le) bad
  obtain ⟨b, hb, eq⟩ := mem_image.mp hz
  by_contra ht
  have less := first b (by rintro rfl; exact ht hb)
  exact (not_lt_of_ge (by simpa [eq] using weak b hb)) less

theorem singleton (nonempty : W.Nonempty) (strict : Function.Injective p)
    (wins : ∀ y ∈ W, p z < p y) : Pref p W {z} := by
  obtain ⟨a, ha, best⟩ := exists_min_image W p nonempty
  refine ⟨fun _ => a, ?_, ?_, ?_, z, mem_singleton_self _, wins a ha⟩
  · intro x hx y hy _
    simp only [Finset.mem_coe, mem_singleton] at hx hy
    exact hx.trans hy.symm
  · simp only [image_singleton, Top, singleton_subset_iff, mem_singleton]
    refine ⟨ha, ?_⟩
    rintro _ rfl y hy ne
    exact lt_of_le_of_ne (best y hy) (fun e => ne (strict e).symm)
  · intro x hx
    rw [mem_singleton.mp hx]
    exact (wins a ha).le


/-- An alternative cannot include a name below at least |T| winners. -/
theorem Pref.rank_bound (h : Pref p W T) (sub : P ⊆ W) (size : T.card ≤ P.card)
    (better : ∀ x ∈ P, p x < p z) : z ∉ T := by
  intro hz
  obtain ⟨f, hf, top, weak, _⟩ := h
  have fz := mem_image_of_mem f hz
  have inc : P ⊆ T.image f := by
    intro y hy
    by_contra hn
    have h1 := top.2 _ fz _ (sub hy) hn
    exact (not_lt_of_ge ((better y hy).le.trans (weak z hz))) h1
  have he := eq_of_subset_of_card_le inc (by rwa [card_image_of_injOn hf])
  exact (not_lt_of_ge (weak z hz)) (better (f z) (he.symm ▸ fz))

/-- An elected prefix that beats all available additions must be preserved. -/
theorem Pref.keeps_prefix (h : Pref p W T) (sub : P ⊆ W) (size : P.card ≤ T.card)
    (high : ∀ x ∈ P, ∀ y ∈ W, y ∉ P → p x < p y)
    (late : ∀ x ∈ P, ∀ y ∈ T, y ∉ P → p x < p y) : P ⊆ T := by
  obtain ⟨f, hf, top, weak, _⟩ := h
  have inc : P ⊆ T.image f := by
    intro x hx
    by_contra hn
    have sub' : T.image f ⊆ P := by
      intro y hy
      by_contra hny
      exact (not_lt_of_ge (high x hx y (top.1 hy) hny).le) (top.2 y hy x (sub hx) hn)
    have he := eq_of_subset_of_card_le sub' (by rwa [card_image_of_injOn hf])
    exact hn (he.symm ▸ hx)
  have bound : (T \ P).card ≤ (T.image f \ P).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨ht, out⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_image_of_mem f ht,
        fun hfx => (not_lt_of_ge (weak x ht)) (late (f x) hfx x ht out)⟩
    · exact hf.mono (show ↑(T \ P) ⊆ (T : Set C) from fun _ hx => (mem_sdiff.mp hx).1)
  have a := card_sdiff_add_card_inter T P
  have b := card_sdiff_add_card_eq_card inc
  rw [card_image_of_injOn hf] at b
  have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := T) (s₂ := P)) (by omega)
  exact fun x hx => (mem_inter.mp (eq.symm ▸ hx : x ∈ T ∩ P)).1

section Layers
variable {V I : Type} [DecidableEq I] [Fintype I]
  {color : V → I} {S : Finset V} {F : Finset I}

/-- If all paired cyclic starts can improve, their second coordinates impose
this covering condition on the selected labels S and old names F. -/
def Covers (color : V → I) (S : Finset V) (F : Finset I) : Prop :=
  ∀ i j : I, i ∈ S.image color ∨ j ∈ F

theorem transversal (size : S.card + F.card = Fintype.card I)
    (change : F ≠ univ) (allStarts : Covers color S F) :
    F = ∅ ∧ S.image color = univ ∧ Set.InjOn color S := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ F := by
    by_contra! h
    exact change (eq_univ_of_forall h)
  have full : S.image color = univ :=
    eq_univ_of_forall (fun i => (allStarts i j).resolve_right hj)
  have n := card_image_le (f := color) (s := S)
  rw [full, card_univ] at n
  refine ⟨card_eq_zero.mp (by omega), full, card_image_iff.mp ?_⟩
  rw [full, card_univ]
  omega

variable [DecidableEq V]

/-- A data vote passes its own veto and includes all chosen labels in the
closed neighborhood of its index. -/
def DataPass (ok : V → Prop) (near : V → V → Prop) (S : Finset V) (v : V) : Prop :=
  ok v ∧ ∀ x ∈ S, near v x

omit [DecidableEq V] in
theorem data_in_set {ok : V → Prop} {near : V → V → Prop}
    (layer : ∀ v w, color v = color w → near v w → v = w)
    (full : S.image color = univ) {v : V} (h : DataPass ok near S v) : v ∈ S := by
  have hv : color v ∈ S.image color := by rw [full]; exact mem_univ _
  obtain ⟨x, hx, e⟩ := mem_image.mp hv
  exact (layer v x e.symm (h.2 x hx)).symm ▸ hx

omit [DecidableEq V] in
/-- Critical-size acceptance once every paired start is required. D is any
set of supporting data voters. An exact transversal needs all its own votes. -/
theorem critical_iff {ok : V → Prop} {near : V → V → Prop} {B Q : ℕ}
    (layer : ∀ v w, color v = color w → near v w → v = w)
    (balance : B + Fintype.card I = (Fintype.card I + 1) * Q + 1) :
    (∃ (U : Finset V) (J : Finset I) (D : Finset V),
      U.card + J.card = Fintype.card I ∧ J ≠ univ ∧ Covers color U J ∧
      (∀ v ∈ D, DataPass ok near U v) ∧ (Fintype.card I + 1) * Q < B + D.card) ↔
    (∃ U : Finset V, U.Nonempty ∧ U.image color = univ ∧ Set.InjOn color U ∧
      (∀ v ∈ U, ok v) ∧ ∀ v ∈ U, ∀ w ∈ U, near v w) := by
  constructor
  · rintro ⟨U, J, D, size, change, rot, pass, block⟩
    obtain ⟨rfl, full, inj⟩ := transversal size change rot
    have du : D ⊆ U := fun v hv => data_in_set layer full (pass v hv)
    rw [card_empty, Nat.add_zero] at size
    have eq := eq_of_subset_of_card_le du (by omega)
    subst D
    have non : U.Nonempty := by
      apply nonempty_iff_ne_empty.mpr
      intro e
      subst U
      exact change (by simpa only [image_empty] using full)
    exact ⟨U, non, full, inj,
      fun v hv => (pass v hv).1, fun v hv => (pass v hv).2⟩
  · rintro ⟨U, nonempty, full, inj, allok, clique⟩
    have size : U.card = Fintype.card I := by
      rw [← card_image_of_injOn inj, full, card_univ]
    have pos := card_pos.mpr nonempty
    refine ⟨U, ∅, U, by simpa using size, ?_, ?_, fun v hv => ⟨allok v hv, clique v hv⟩,
      by omega⟩
    · intro eq
      have nc := congrArg Finset.card eq
      rw [card_empty, card_univ] at nc
      omega
    · intro i _
      exact Or.inl (by rw [full]; exact mem_univ _)

end Layers
end FullLocal

#print axioms FullLocal.Top
#print axioms FullLocal.Pref
#print axioms FullLocal.Pref.no_return
#print axioms FullLocal.Pref.outsider
#print axioms FullLocal.opposite
#print axioms FullLocal.Top.contained
#print axioms FullLocal.Pref.forced
#print axioms FullLocal.Pref.favorite
#print axioms FullLocal.singleton
#print axioms FullLocal.Pref.rank_bound
#print axioms FullLocal.Pref.keeps_prefix
#print axioms FullLocal.Covers
#print axioms FullLocal.transversal
#print axioms FullLocal.DataPass
#print axioms FullLocal.data_in_set
#print axioms FullLocal.critical_iff
