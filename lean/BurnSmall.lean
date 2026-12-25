import BurnAnswer
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-! The Bose rule raises rank exactly at orders one and three, both affine. -/
namespace TripleBurn

variable {X : Type}

private theorem prod_ne {s : Op X} (hs : Steiner s) {a b : X} (h : a ≠ b) :
    s a b ≠ a ∧ s a b ≠ b := by
  refine ⟨fun e => h ?_, fun e => h ?_⟩
  · have k := hs.cancel a b
    rw [e, hs.idem] at k
    exact k
  · have k := hs.cancel b a
    rw [hs.comm b a, e, hs.idem] at k
    exact k.symm

private theorem block_closed {s : Op X} (hs : Steiner s) (a b : X) :
    Closed s {x | x = a ∨ x = b ∨ x = s a b} := by
  have h1 : s b (s a b) = a := by rw [hs.comm a b]; exact hs.cancel b a
  have h2 : s a (s a b) = b := hs.cancel a b
  intro x hx y hy
  change s x y = a ∨ s x y = b ∨ s x y = s a b
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy]
  · exact .inl (hs.idem a)
  · exact .inr (.inr rfl)
  · exact .inr (.inl h2)
  · exact .inr (.inr (hs.comm b a))
  · exact .inr (.inl (hs.idem b))
  · exact .inl h1
  · exact .inr (.inl ((hs.comm _ _).trans h2))
  · exact .inl ((hs.comm _ _).trans h1)
  · exact .inr (.inr (hs.idem _))

private theorem two_fill {s : Op X} (hs : Steiner s) {A : Finset X}
    (hA : Generates s Set.univ A) {a b : X} (h : ∀ x ∈ A, x = a ∨ x = b) (y : X) :
    y = a ∨ y = b ∨ y = s a b :=
  hA.2 _ (block_closed hs a b)
    (fun x hx => (h x hx).elim .inl fun e => .inr (.inl e)) (Set.mem_univ y)

private theorem pair_cover [Nonempty X] {A : Finset X} (h : A.card ≤ 2) :
    ∃ a b, ∀ x ∈ A, x = a ∨ x = b := by
  classical
  obtain ⟨z⟩ := ‹Nonempty X›
  have hc : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases hc with hc | hc | hc
  · rw [Finset.card_eq_zero] at hc
    exact ⟨z, z, by simp [hc]⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    exact ⟨a, a, by simp⟩
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp hc
    exact ⟨a, b, by simp⟩

private theorem block_card [DecidableEq X] {s : Op X} (hs : Steiner s) {a b : X} (h : a ≠ b) :
    ({a, b, s a b} : Finset X).card = 3 :=
  Finset.card_eq_three.mpr
    ⟨a, b, s a b, h, (prod_ne hs h).1.symm, (prod_ne hs h).2.symm, rfl⟩

private theorem small_order [DecidableEq X] [Fintype X] [Nonempty X] {s : Op X}
    (hs : Steiner s) (h : Fintype.card X ≤ 3) : Fintype.card X = 1 ∨ Fintype.card X = 3 := by
  have hp : 0 < Fintype.card X := Fintype.card_pos
  by_cases h1 : 1 < Fintype.card X
  · obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp h1
    have k := Finset.card_le_univ ({a, b, s a b} : Finset X)
    rw [block_card hs hab] at k
    omega
  · omega

private theorem third_affine : ∀ a b c : F, a ≠ b → c ≠ a → c ≠ b → c = -a - b := by decide

private theorem small_affine [Fintype X] {s : Op X} (hs : Steiner s)
    (h : Fintype.card X = 1 ∨ Fintype.card X = 3) : IsAffine s := by
  rcases h with h | h
  · have hc : Fintype.card X = Fintype.card (Fin 0 → F) := by simp [h]
    exact ⟨0, Fintype.equivOfCardEq hc, fun _ _ => Subsingleton.elim _ _⟩
  · have hc : Fintype.card X = Fintype.card F := h.trans (ZMod.card 3).symm
    let e : X ≃ F := Fintype.equivOfCardEq hc
    refine ⟨1, e.trans (Equiv.funUnique (Fin 1) F).symm, fun x y => ?_⟩
    funext i
    change e (s x y) = -e x - e y
    by_cases hxy : x = y
    · rw [hxy, hs.idem]
      exact (show ∀ a : F, a = -a - a by decide) _
    · exact third_affine _ _ _ (e.injective.ne hxy) (e.injective.ne (prod_ne hs hxy).1)
        (e.injective.ne (prod_ne hs hxy).2)

private theorem rises [DecidableEq X] [Fintype X] [Nonempty X] {s : Op X} (hs : Steiner s)
    {n m : ℕ} (hn : Rank s Set.univ n) (hm : Rank (triple s 1) Set.univ m)
    (h : Fintype.card X = 1 ∨ Fintype.card X = 3) : n < m := by
  have ht : Steiner (triple s 1) := triple_steiner hs 1
  obtain ⟨A, hA, ga⟩ := hm.1
  rcases h with h | h
  · have hn1 : n ≤ 1 := by
      have k := hn.2 Finset.univ ⟨Set.subset_univ _, fun C _ hC x _ => hC (by simp)⟩
      rwa [Finset.card_univ, h] at k
    by_contra! hlt
    obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (hA.trans (hlt.trans hn1))
    have hall (y : X × F) : y = a := by
      have k := two_fill ht ga (a := a) (b := a)
        (fun x hx => .inl (Finset.mem_singleton.mp (ha hx))) y
      rwa [ht.idem, or_self, or_self] at k
    obtain ⟨x⟩ := ‹Nonempty X›
    have k := congrArg Prod.snd ((hall (x, 0)).trans (hall (x, 1)).symm)
    exact absurd k (by decide : (0 : F) ≠ 1)
  · have hn2 : n ≤ 2 := by
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card X)
      have hu : ({a, b, s a b} : Finset X) = Finset.univ :=
        Finset.eq_univ_of_card _ ((block_card hs hab).trans h.symm)
      refine (hn.2 {a, b} ⟨Set.subset_univ _, fun C hc hC x _ => ?_⟩).trans Finset.card_le_two
      have ha : a ∈ C := hC (by simp)
      have hb : b ∈ C := hC (by simp)
      have hx : x ∈ ({a, b, s a b} : Finset X) := hu ▸ Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc _ ha _ hb
    by_contra! hlt
    obtain ⟨a, b, hab⟩ := pair_cover (hA.trans (hlt.trans hn2))
    have hu : (Finset.univ : Finset (X × F)) ⊆ {a, b, triple s 1 a b} := fun y _ => by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using two_fill ht ga hab y
    have k := (Finset.card_le_card hu).trans Finset.card_le_three
    rw [Finset.card_univ, Fintype.card_prod, h, ZMod.card] at k
    omega

/-- If the Bose rule raises generating rank, the base has one or three points and is affine. -/
theorem bose_exclusivity {X : Type} [DecidableEq X] [Fintype X] [Nonempty X] {s : Op X}
    (hs : Steiner s) {n m : ℕ} (hn : Rank s Set.univ n)
    (hm : Rank (triple s 1) Set.univ m) (hlt : n < m) :
    (Fintype.card X = 1 ∨ Fintype.card X = 3) ∧ IsAffine s := by
  have hc : Fintype.card X ≤ 3 := by
    by_contra! h
    obtain ⟨A, hA, ga⟩ := (bose_preserves hs h hn).1
    exact absurd ((hm.2 A ga).trans hA) hlt.not_ge
  have h := small_order hs hc
  exact ⟨h, small_affine hs h⟩

/-- The Bose rule raises generating rank exactly over one or three points. -/
theorem bose_iff {X : Type} [DecidableEq X] [Fintype X] [Nonempty X] {s : Op X}
    (hs : Steiner s) {n m : ℕ} (hn : Rank s Set.univ n)
    (hm : Rank (triple s 1) Set.univ m) :
    n < m ↔ Fintype.card X = 1 ∨ Fintype.card X = 3 :=
  ⟨fun h => (bose_exclusivity hs hn hm h).1, rises hs hn hm⟩

end TripleBurn

#print axioms TripleBurn.bose_exclusivity
#print axioms TripleBurn.bose_iff
