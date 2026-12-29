import ColourGraph

namespace ColourPatch

section

variable {V U C : Type} {G : SimpleGraph V} {p : U → V} {f g : U → C}

theorem permuteMove (hf : Proper G p f) (x : U) (i : C) (hne : f x ≠ i)
    (safe : ∀ z, z ≠ x → f z = i → p x ≠ p z ∧ ¬ G.Adj (p x) (p z)) :
    ∃ k, Move G p f k ∧ k x = i ∧ ∀ z, z ≠ x → k z = f z := by
  classical
  let k : U → C := fun z => if z = x then i else f z
  have hx : k x = i := ite_eq_left rfl
  have rest (z : U) (hz : z ≠ x) : k z = f z := ite_eq_right hz
  have cross (z : U) (hz : z ≠ x) (e : k x = k z) :
      p x ≠ p z ∧ ¬ G.Adj (p x) (p z) :=
    safe z hz ((rest z hz).symm.trans (e.symm.trans hx))
  refine ⟨k, ⟨hf, ?_, x, fun e => hne (e.trans hx), fun z hz => (rest z hz).symm⟩,
    hx, rest⟩
  intro u v e
  by_cases hu : u = x
  · subst u
    by_cases hv : v = x
    · subst v
      exact hf x x rfl
    · have h := cross v hv e
      exact ⟨fun a => (h.1 a).elim, h.2⟩
  · by_cases hv : v = x
    · subst v
      have h := cross u hu e.symm
      exact ⟨fun a => (h.1 a.symm).elim, fun a => h.2 a.symm⟩
    · exact hf u v ((rest u hu).symm.trans (e.trans (rest v hv)))

-- Park x in the spare colour, transfer its old colour to y, then finish x.
private theorem permutePair (hf : Proper G p f) {x y : U}
    (hxy : p x = p y) (hd : f x ≠ f y) {i : C} (free : ∀ z, f z ≠ i) :
    ∃ k, Walk G p f k ∧ Proper G p k ∧ k x = f y ∧ k y = f x ∧
      ∀ z, z ≠ x → z ≠ y → k z = f z := by
  have hne : x ≠ y := fun e => hd (congrArg f e)
  have safe (t w z : U) (ht : p t = p w) (hz : z ≠ w) (e : f z = f w) :
      p t ≠ p z ∧ ¬ G.Adj (p t) (p z) := by
    rw [ht]
    have h := hf w z e.symm
    exact ⟨fun a => hz (h.1 a).symm, h.2⟩
  obtain ⟨a, ma, ax, ar⟩ := permuteMove hf x i (free x)
    (fun z _ e => (free z e).elim)
  have ay : a y ≠ f x := fun e => hd (e.symm.trans (ar y hne.symm))
  have sa : ∀ z, z ≠ y → a z = f x → p y ≠ p z ∧ ¬ G.Adj (p y) (p z) := by
    intro z _ e
    have hz : z ≠ x := by
      intro h
      subst z
      exact free x (e.symm.trans ax)
    exact safe y x z hxy.symm hz ((ar z hz).symm.trans e)
  obtain ⟨b, mb, byx, br⟩ := permuteMove ma.2.1 y (f x) ay sa
  have bx : b x ≠ f y := fun e => free y (e.symm.trans ((br x hne).trans ax))
  have sb : ∀ z, z ≠ x → b z = f y → p x ≠ p z ∧ ¬ G.Adj (p x) (p z) := by
    intro z hx e
    have hz : z ≠ y := by
      intro h
      subst z
      exact hd (byx.symm.trans e)
    exact safe x y z hxy hz (((br z hz).trans (ar z hx)).symm.trans e)
  obtain ⟨k, mk, kx, kr⟩ := permuteMove mb.2.1 x (f y) bx sb
  exact ⟨k, .tail (.tail (.tail .refl ma) mb) mk, mk.2.1, kx,
    (kr y hne.symm).trans byx, fun z hx hy => (kr z hx).trans ((br z hy).trans (ar z hx))⟩

variable [DecidableEq V] [DecidableEq C] [Fintype U]

private theorem permuteUsesSubset {x y : U} (hxy : p x = p y)
    (hx : g x = f y) (hy : g y = f x) (hr : ∀ z, z ≠ x → z ≠ y → g z = f z)
    (i : C) : uses p g i ⊆ uses p f i := by
  intro v hv
  obtain ⟨z, hz, rfl⟩ := mem_uses.mp hv
  apply mem_uses.mpr
  by_cases hzx : z = x
  · subst z
    exact ⟨y, hx.symm.trans hz, hxy.symm⟩
  by_cases hzy : z = y
  · subst z
    exact ⟨x, hy.symm.trans hz, hxy⟩
  exact ⟨z, (hr z hzx hzy).symm.trans hz, rfl⟩

end

theorem align {V U C : Type} [DecidableEq V] [DecidableEq C] [Fintype U]
    {G : SimpleGraph V} {p : U → V} {f g : U → C}
    (hf : Proper G p f) (hg : Proper G p g) (he : uses p f = uses p g)
    (hs : Spare g) : Walk G p f g := by
  obtain ⟨i, hi⟩ := spare_uses (p := p) hs
  let bad (k : U → C) := Finset.univ.filter fun z => k z ≠ g z
  suffices ∀ n : ℕ, ∀ k, Proper G p k → uses p k = uses p g →
      (bad k).card < n → Walk G p k g from
    this _ f hf he (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero =>
    intro k _ _ hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro k hk ek hn
    by_cases h : ∃ x, k x ≠ g x
    · obtain ⟨x, hx⟩ := h
      have hm : p x ∈ uses p k (g x) := by
        rw [ek]
        exact mem_uses.mpr ⟨x, rfl, rfl⟩
      obtain ⟨y, hy, hp⟩ := mem_uses.mp hm
      have hd : k x ≠ k y := fun e => hx (e.trans hy)
      have hybad : k y ≠ g y := by
        intro e
        have hyx := (hg y x (e.symm.trans hy)).1 hp
        exact hd (congrArg k hyx.symm)
      have free (z : U) : k z ≠ i := by
        intro e
        have hz : p z ∈ uses p k i := mem_uses.mpr ⟨z, e, rfl⟩
        rw [ek, hi] at hz
        exact Finset.notMem_empty _ hz
      obtain ⟨l, walk, hl, lx, ly, lr⟩ := permutePair hk hp.symm hd free
      have el : uses p l = uses p g := by
        refine Eq.trans ?_ ek
        funext j
        exact Finset.Subset.antisymm (permuteUsesSubset hp.symm lx ly lr j)
          (permuteUsesSubset hp.symm ly.symm lx.symm (fun z a b => (lr z a b).symm) j)
      have fixed : l x = g x := lx.trans hy
      have dec : (bad l).card < (bad k).card := by
        apply Finset.card_lt_card
        constructor
        · intro z hz
          have hzg := (Finset.mem_filter.mp hz).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases a : z = x
          · subst z
            exact hx
          by_cases b : z = y
          · subst z
            exact hybad
          exact fun e => hzg ((lr z a b).trans e)
        · intro sub
          have hxb : x ∈ bad k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
          exact (Finset.mem_filter.mp (sub hxb)).2 fixed
      exact walk.trans (ih l hl el (Nat.lt_of_lt_of_le dec (Nat.le_of_lt_succ hn)))
    · have e : k = g := funext fun z => by
        by_contra hz
        exact h ⟨z, hz⟩
      subst k
      exact .refl

end ColourPatch
