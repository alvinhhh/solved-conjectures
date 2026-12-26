import StarRamseyCore

/-! The blue neighborhood of vertex 8 cannot be covered by three matchings. -/

namespace StarRamsey

open Finset

section StarColors

variable {n s t : ℕ} {G : Graph n} {c : Fin n → Fin n → Fin (s + t)}

private theorem different (h : ¬ HasTarget s t G c) {v x y : Fin n}
    (hx : G v x) (hy : G v y) (hs : (c v x).val < s) (hne : x ≠ y) :
    c v x ≠ c v y :=
  fun he => h (.inl ⟨v, x, y, hx, hy, hne, hs, he⟩)

private theorem degree_bound (h : ¬ HasTarget s t G c) (v : Fin n)
    (S : Finset (Fin n)) (hs : ∀ w ∈ S, G v w ∧ (c v w).val < s) :
    S.card ≤ s := by
  rw [← card_range s]
  refine card_le_card_of_injOn (fun w => (c v w).val) ?_ ?_
  · intro w hw
    exact mem_range.mpr (hs w hw).2
  · intro a ha b hb he
    by_contra hne
    exact different h (hs a ha).1 (hs b hb).1 (hs a ha).2 hne (Fin.ext he)

end StarColors

theorem three_stars_force_five : Forces 3 0 (complete 5) := by
  intro c _
  by_contra h
  have bound := degree_bound h 4 {0, 1, 2, 3} (by
    intro w hw
    exact ⟨(show ∀ u ∈ ({0, 1, 2, 3} : Finset (Fin 5)), complete 5 4 u by decide) w hw,
      (c 4 w).isLt⟩)
  exact (by decide : ¬ ({0, 1, 2, 3} : Finset (Fin 5)).card ≤ 3) bound

private abbrev Paint := Fin 9 → Fin 9 → Fin 4

private def Blue (c : Paint) (x : Fin 9) : Prop := host 8 x ∧ c 8 x = 3

/-- An edge between two blue neighbors must have a star color. -/
private theorem low {c : Paint} (h : ¬ HasTarget 3 1 host c)
    {x y : Fin 9} (hx : Blue c x) (hy : Blue c y) (e : host x y) :
    (c x y).val < 3 := by
  by_contra hn
  have he : c x y = 3 := by omega
  exact h (.inr ⟨8, x, y, hx.1, hy.1, e, by rw [hx.2]; decide,
    hx.2.trans hy.2.symm, hx.2.trans he.symm⟩)

private theorem side_bound {c : Paint} (h : ¬ HasTarget 3 1 host c)
    {S T : Finset (Fin 9)} (hs : ∀ x ∈ S, Blue c x) (ht : ∀ y ∈ T, Blue c y)
    (cross : ∀ x ∈ S, ∀ y ∈ T, host x y) (hp : S.Nonempty) : T.card ≤ 3 := by
  obtain ⟨x, hx⟩ := hp
  exact degree_bound h x T fun y hy =>
    ⟨cross x hx y hy, low h (hs x hx) (ht y hy) (cross x hx y hy)⟩

/-- Among any three vertices two have the same parity, hence are adjacent. -/
private theorem adjacent_triple {S : Finset (Fin 9)} (hs : 2 < S.card) :
    ∃ u v w, u ∈ S ∧ v ∈ S ∧ w ∈ S ∧ host u v ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := two_lt_card_iff.mp hs
  have parity : a.val % 2 = b.val % 2 ∨ a.val % 2 = d.val % 2 ∨
      b.val % 2 = d.val % 2 := by omega
  rcases parity with e | e | e
  · exact ⟨a, b, d, ha, hb, hd, decide_eq_true ⟨hab, .inr e⟩, had, hbd⟩
  · exact ⟨a, d, b, ha, hd, hb, decide_eq_true ⟨had, .inr e⟩, hab, hbd.symm⟩
  · exact ⟨b, d, a, hb, hd, ha, decide_eq_true ⟨hbd, .inr e⟩, hab.symm, had.symm⟩

private theorem last_color (a b d e : Fin 4)
    (ha : a.val < 3) (hb : b.val < 3) (hd : d.val < 3) (he : e.val < 3)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hae : a ≠ e) (hbe : b ≠ e) :
    d = e := by omega

/-- In a 3+2 split, take an edge uv on the larger side, with w left over.
Each opposite vertex must use the color of uv on its edge to w. -/
private theorem no_split {c : Paint} (hc : IsColoring host c) (h : ¬ HasTarget 3 1 host c)
    {S T : Finset (Fin 9)} (hs : ∀ x ∈ S, Blue c x) (ht : ∀ y ∈ T, Blue c y)
    (cross : ∀ x ∈ S, ∀ y ∈ T, host x y) (hS : 2 < S.card) (hT : 1 < T.card) :
    False := by
  obtain ⟨u, v, w, hu, hv, hw, e, huw, hvw⟩ := adjacent_triple hS
  have forced : ∀ x ∈ T, c w x = c u v := by
    intro x hx
    have ux := cross u hu x hx
    have vx := cross v hv x hx
    have wx := cross w hw x hx
    have xu := (host_simple _ _ ux).2
    have xv := (host_simple _ _ vx).2
    have xw := (host_simple _ _ wx).2
    have lu := low h (ht x hx) (hs u hu) xu
    have lv := low h (ht x hx) (hs v hv) xv
    rw [hc w x wx]
    refine last_color (c x u) (c x v) _ _ lu lv (low h (ht x hx) (hs w hw) xw)
      (low h (hs u hu) (hs v hv) e) (different h xu xv lu (host_simple _ _ e).1)
      (different h xu xw lu huw) (different h xv xw lv hvw) ?_ ?_
    · rw [hc x u xu]
      exact different h ux e (low h (hs u hu) (ht x hx) ux) (host_simple _ _ xv).1
    · rw [hc x v xv, hc u v e]
      exact different h vx (host_simple _ _ e).2 (low h (hs v hv) (ht x hx) vx)
        (host_simple _ _ xu).1
  obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp hT
  exact different h (cross w hw a ha) (cross w hw b hb)
    (low h (hs w hw) (ht a ha) (cross w hw a ha)) hab
    ((forced a ha).trans (forced b hb).symm)

private def leftBlock : Finset (Fin 9) := {0, 1, 2, 3}
private def rightBlock : Finset (Fin 9) := {4, 5, 6, 7}

theorem host_forces : Forces 3 1 host := by
  intro c hc
  by_contra h
  let p := fun x => c 8 x = 3
  let L := leftBlock.filter p
  let R := rightBlock.filter p
  have center : ∀ x ∈ leftBlock ∪ rightBlock, host 8 x := by decide
  have left : ∀ x ∈ L, Blue c x := by
    intro x hx
    obtain ⟨hx', he⟩ := mem_filter.mp hx
    exact ⟨center x (mem_union_left _ hx'), he⟩
  have right : ∀ y ∈ R, Blue c y := by
    intro y hy
    obtain ⟨hy', he⟩ := mem_filter.mp hy
    exact ⟨center y (mem_union_right _ hy'), he⟩
  have cross : ∀ x ∈ L, ∀ y ∈ R, host x y := by
    have allCross : ∀ x ∈ leftBlock, ∀ y ∈ rightBlock, host x y := by decide
    exact fun x hx y hy => allCross x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have rev : ∀ y ∈ R, ∀ x ∈ L, host y x :=
    fun y hy x hx => (host_simple _ _ (cross x hx y hy)).2
  have five : 5 ≤ L.card + R.card := by
    have few := degree_bound h 8 ((leftBlock ∪ rightBlock).filter fun x => ¬ p x) (by
      intro x hx
      obtain ⟨hx', he⟩ := mem_filter.mp hx
      change c 8 x ≠ 3 at he
      exact ⟨center x hx', (show ∀ z : Fin 4, z ≠ 3 → z.val < 3 by decide) (c 8 x) he⟩)
    have count := card_filter_add_card_filter_not (s := leftBlock ∪ rightBlock) p
    rw [filter_union, show (leftBlock ∪ rightBlock).card = 8 by decide] at count
    change (L ∪ R).card + _ = 8 at count
    have cap := card_union_le L R
    omega
  have l4 : L.card ≤ 4 := (card_filter_le leftBlock p).trans (by decide)
  have r4 : R.card ≤ 4 := (card_filter_le rightBlock p).trans (by decide)
  have r3 := side_bound h left right cross (card_pos.mp (by omega))
  have l3 := side_bound h right left rev (card_pos.mp (by omega))
  by_cases big : 2 < L.card
  · exact no_split hc h left right cross big (by omega)
  · exact no_split hc h right left rev (by omega) (by omega)

#print axioms three_stars_force_five
#print axioms host_forces

end StarRamsey
