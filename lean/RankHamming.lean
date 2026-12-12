import RankCore

noncomputable section
open Classical

namespace RankKernel

variable {F J : Type*} [Field F]
  {C : Set (J → F)} {s : Finset J} {f : J → Equiv.Perm F}

private theorem check_delta {x y : J → F} {i : J} (hi : i ∈ s)
    (h : ∀ j, j ≠ i → x j = y j) :
    check s f x - check s f y = f i (x i) - f i (y i) := by
  unfold check
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_single_of_mem i hi (fun j _ hji => by rw [h j hji, sub_self])

theorem check_lift (hp : Perfect C) (hv : ∀ x ∈ C, check s f x = 0)
    (x : J → F) (hx : check s f x = 0) : ∃ c ∈ C, ∀ j ∈ s, c j = x j := by
  obtain ⟨c, ⟨hc, hd⟩, _⟩ := hp x
  refine ⟨c, hc, fun i hi => ?_⟩
  by_contra h
  have e := check_delta (f := f) (x := x) (y := c) hi
    (fun j hji => by_contra fun hj => hji (hd j i hj (Ne.symm h)))
  rw [hx, hv c hc, sub_self] at e
  exact h ((f i).injective (sub_eq_zero.mp e.symm)).symm

/-- Add a field element to one symbol after applying its coordinate permutation. -/
private def bump (f : J → Equiv.Perm F) (x : J → F) (i : J) (a : F) : J → F :=
  Function.update x i ((f i).symm (a + f i (x i)))

private theorem bump_at (f : J → Equiv.Perm F) (x : J → F) (i : J) (a : F) :
    f i (bump f x i a i) = a + f i (x i) := by
  simp [bump]

private theorem bump_off (f : J → Equiv.Perm F) (x : J → F) {i j : J} (a : F)
    (h : j ≠ i) : bump f x i a j = x j :=
  Function.update_of_ne h _ _

private theorem bump_changed (f : J → Equiv.Perm F) (x : J → F) (i : J)
    {a : F} (ha : a ≠ 0) : bump f x i a i ≠ x i := by
  intro e
  have h := bump_at f x i a
  rw [e] at h
  exact ha (add_right_cancel (h.symm.trans (zero_add _).symm))

private theorem bump_restore (f : J → Equiv.Perm F) (x : J → F) (i : J)
    {a b : F} (h : a + b = 0) : bump f (bump f x i b) i a = x := by
  funext j
  by_cases hj : j = i
  · subst j
    apply (f i).injective
    rw [bump_at, bump_at, ← add_assoc, h, zero_add]
  · rw [bump_off _ _ _ hj, bump_off _ _ _ hj]

private theorem check_bump (x : J → F) {i : J} (hi : i ∈ s) (a : F) :
    check s f (bump f x i a) = a + check s f x := by
  apply sub_eq_iff_eq_add.mp
  rw [check_delta hi (fun _ h => bump_off f x a h), bump_at, add_sub_cancel_right]

private abbrev ErrorAt (J F : Type*) [Field F] := J × {a : F // a ≠ 0}

private def encode (f : J → Equiv.Perm F) (x : J → F) : Option (ErrorAt J F) → J → F
  | none => x
  | some (i, a) => bump f x i a.val

private theorem encode_injective (f : J → Equiv.Perm F) (x : J → F) :
    Function.Injective (encode f x) := by
  rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) e
  · rfl
  · exact absurd (congrFun e.symm j) (bump_changed f x j b.property)
  · exact absurd (congrFun e i) (bump_changed f x i a.property)
  · change bump f x i a.val = bump f x j b.val at e
    have hij : i = j := by
      by_contra h
      exact bump_changed f x i a.property ((congrFun e i).trans (bump_off f x b.val h))
    subst j
    have d := congrArg (f i) (congrFun e i)
    rw [bump_at, bump_at] at d
    have hab : a = b := Subtype.ext (add_right_cancel d)
    rw [hab]

private theorem encode_close (f : J → Equiv.Perm F) (x : J → F) (e : Option (ErrorAt J F)) :
    ∀ i j, encode f x e i ≠ x i → encode f x e j ≠ x j → i = j := by
  rcases e with _ | ⟨k, a⟩
  · exact fun _ _ h => absurd rfl h
  · intro i j hi hj
    have hik : i = k := by_contra fun h => hi (bump_off f x a.val h)
    have hjk : j = k := by_contra fun h => hj (bump_off f x a.val h)
    exact hik.trans hjk.symm

private theorem encode_bijective (hp : Perfect C) (f : J → Equiv.Perm F) :
    Function.Bijective (fun p : C × Option (ErrorAt J F) => encode f p.1.val p.2) := by
  constructor
  · rintro ⟨c, e⟩ ⟨d, g⟩ (h : encode f c.val e = encode f d.val g)
    have hc : c = d := by
      apply Subtype.ext
      apply (hp (encode f c.val e)).unique
      · exact ⟨c.property, encode_close f c.val e⟩
      · rw [h]
        exact ⟨d.property, encode_close f d.val g⟩
    subst d
    exact Prod.ext rfl (encode_injective f c.val h)
  · intro x
    obtain ⟨c, ⟨hc, hd⟩, _⟩ := hp x
    by_cases he : ∃ i, x i ≠ c i
    · obtain ⟨i, hi⟩ := he
      have ha := sub_ne_zero.mpr ((f i).injective.ne hi)
      refine ⟨(⟨c, hc⟩, some (i, ⟨_, ha⟩)), ?_⟩
      change bump f c i (f i (x i) - f i (c i)) = x
      funext j
      by_cases hj : j = i
      · subst j
        apply (f i).injective
        rw [bump_at, sub_add_cancel]
      · rw [bump_off _ _ _ hj]
        exact Eq.symm (by_contra fun h => hj (hd j i h hi))
    · exact ⟨(⟨c, hc⟩, none), funext fun i => Eq.symm (by_contra fun h => he ⟨i, h⟩)⟩

private abbrev OneFiber (s : Finset J) (f : J → Equiv.Perm F) :=
  {x : J → F // check s f x = 1}

/-- On the fiber of 1 the error must have magnitude 1 and lie in the support. -/
private def oneEquiv (hp : Perfect C) (hv : ∀ x ∈ C, check s f x = 0) :
    (C × ↥s) ≃ OneFiber s f := by
  let g : C × ↥s → OneFiber s f := fun ⟨c, i⟩ =>
    ⟨bump f c.val i.val 1, by rw [check_bump _ i.property, hv _ c.property, add_zero]⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · rintro ⟨c, i⟩ ⟨d, j⟩ h
    have e := (encode_bijective hp f).1
      (a₁ := (c, some (i.val, ⟨1, one_ne_zero⟩)))
      (a₂ := (d, some (j.val, ⟨1, one_ne_zero⟩))) (congrArg Subtype.val h)
    have hcd : c = d := congrArg Prod.fst e
    exact Prod.ext hcd
      (Subtype.ext (congrArg Prod.fst (Option.some.inj (congrArg Prod.snd e))))
  · rintro ⟨x, hx⟩
    obtain ⟨⟨c, e⟩, he⟩ := (encode_bijective hp f).2 x
    change encode f c.val e = x at he
    subst x
    rcases e with _ | ⟨i, a⟩
    · exact absurd ((hv _ c.property).symm.trans hx) zero_ne_one
    · change check s f (bump f c.val i a.val) = 1 at hx
      have hi : i ∈ s := by
        by_contra h
        have eq : check s f (bump f c.val i a.val) = check s f c.val :=
          Finset.sum_congr rfl fun j hj => congrArg (f j) (bump_off _ _ _
            (show j ≠ i from fun eji => h (eji ▸ hj)))
        exact zero_ne_one ((hv _ c.property).symm.trans (eq.symm.trans hx))
      rw [check_bump _ hi, hv _ c.property, add_zero] at hx
      refine ⟨(c, ⟨i, hi⟩), Subtype.ext ?_⟩
      change bump f c.val i 1 = bump f c.val i a.val
      rw [hx]

/-- Translate one active coordinate to normalize the check to 1. -/
private def splitEquiv {i : J} (hi : i ∈ s) (f : J → Equiv.Perm F) :
    (J → F) ≃ F × OneFiber s f where
  toFun x := (check s f x, ⟨bump f x i (1 - check s f x), by
    rw [check_bump _ hi, sub_add_cancel]⟩)
  invFun p := bump f p.2.val i (p.1 - 1)
  left_inv x := bump_restore _ _ _ (sub_add_sub_cancel _ _ _ |>.trans (sub_self _))
  right_inv := by
    rintro ⟨a, x, hx⟩
    have h : check s f (bump f x i (a - 1)) = a := by
      rw [check_bump _ hi, hx, sub_add_cancel]
    refine Prod.ext h (Subtype.ext ?_)
    change bump f (bump f x i (a - 1)) i (1 - check s f (bump f x i (a - 1))) = x
    rw [h]
    exact bump_restore _ _ _ (sub_add_sub_cancel _ _ _ |>.trans (sub_self _))

variable [Fintype F] [Fintype J]

theorem support_count (hp : Perfect C) (hne : s.Nonempty)
    (hv : ∀ x ∈ C, check s f x = 0) :
    Fintype.card F * s.card = 1 + Fintype.card J * (Fintype.card F - 1) := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨c, ⟨hc, _⟩, _⟩ := hp 0
  have hpos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨⟨c, hc⟩⟩
  have nz : Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl (fun a : F => a = 0)]
    simp
  have whole := Fintype.card_congr (Equiv.ofBijective _ (encode_bijective hp f))
  have fiber := Fintype.card_congr (oneEquiv hp hv)
  have split := Fintype.card_congr (splitEquiv hi f)
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, nz, Nat.add_comm] at whole
  rw [Fintype.card_prod, Fintype.card_coe] at fiber
  rw [Fintype.card_prod, ← fiber] at split
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [Nat.mul_left_comm, ← split, whole]

end RankKernel
