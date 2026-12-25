import CavBase

/-! Cycle data in the rows and columns make a connected trade regular and minimal. -/
namespace BinaryTrade

variable {A : Type} {R : A → Prop} {D : A → A → Prop} {w b : A → A → A}

private def Inj (P : A → Prop) (f : A → A) : Prop :=
  ∀ x y, P x → P y → f x = f y → x = y

private theorem cycle_three {P : A → Prop} {f g : A → A} (h : Cycle P f g) : Three P := by
  obtain ⟨i, j, k, hij, hjk, hki, hP, _⟩ := h
  exact ⟨i, j, k, hij, hjk, hki, hP⟩

private theorem cycle_reverse {P : A → Prop} {f g : A → A} (h : Cycle P f g) :
    Cycle P g f := by
  obtain ⟨i, j, k, hij, hjk, hki, hP, e1, e2, e3⟩ := h
  refine ⟨i, k, j, hki.symm, hjk.symm, hij.symm, fun x => ?_, e3.symm, e2.symm, e1.symm⟩
  rw [hP x, or_comm (a := x = j)]

private theorem cycle_sub {P : A → Prop} {f g : A → A} (h : Cycle P f g) (s : A)
    (hs : ∃ x, P x ∧ g x = s) : ∃ x, P x ∧ f x = s := by
  obtain ⟨i, j, k, _, _, _, hP, e1, e2, e3⟩ := h
  obtain ⟨x, hx, rfl⟩ := hs
  rcases (hP x).1 hx with rfl | rfl | rfl
  · exact ⟨j, (hP _).2 (.inr (.inl rfl)), e1.symm⟩
  · exact ⟨k, (hP _).2 (.inr (.inr rfl)), e2.symm⟩
  · exact ⟨i, (hP _).2 (.inl rfl), e3.symm⟩

private theorem cycle_symbols {P : A → Prop} {f g : A → A} (h : Cycle P f g) (s : A) :
    (∃ x, P x ∧ f x = s) ↔ ∃ x, P x ∧ g x = s :=
  ⟨cycle_sub (cycle_reverse h) s, cycle_sub h s⟩

private theorem cycle_ne {P : A → Prop} {f g : A → A} (h : Cycle P f g) (hf : Inj P f)
    (x : A) (hx : P x) : g x ≠ f x := by
  obtain ⟨i, j, k, hij, hjk, hki, hP, e1, e2, e3⟩ := h
  have hi : P i := (hP i).2 (.inl rfl)
  have hj : P j := (hP j).2 (.inr (.inl rfl))
  have hk : P k := (hP k).2 (.inr (.inr rfl))
  rcases (hP x).1 hx with rfl | rfl | rfl
  · exact fun e => hij (hf _ _ hi hj (e.symm.trans e1))
  · exact fun e => hjk (hf _ _ hj hk (e.symm.trans e2))
  · exact fun e => hki (hf _ _ hk hi (e.symm.trans e3))

/-- A nonempty part of a cycle that is closed under following it is the whole cycle. -/
private theorem cycle_full {P Q : A → Prop} {f g : A → A} (h : Cycle P f g) (hf : Inj P f)
    (hQ : ∀ x, Q x → P x) (step : ∀ x, Q x → ∃ y, Q y ∧ f y = g x)
    {z : A} (hz : Q z) (y : A) (hy : P y) : Q y := by
  obtain ⟨i, j, k, _, _, _, hP, e1, e2, e3⟩ := h
  have go : ∀ u v, P v → g u = f v → Q u → Q v := by
    intro u v hv e hu
    obtain ⟨y, hy, ey⟩ := step u hu
    exact hf y v (hQ y hy) hv (ey.trans e) ▸ hy
  have ij := go i j ((hP j).2 (.inr (.inl rfl))) e1
  have jk := go j k ((hP k).2 (.inr (.inr rfl))) e2
  have ki := go k i ((hP i).2 (.inl rfl)) e3
  have hi : Q i := by
    rcases (hP z).1 (hQ z hz) with rfl | rfl | rfl
    · exact hz
    · exact ki (jk hz)
    · exact ki hz
  rcases (hP y).1 hy with rfl | rfl | rfl
  · exact hi
  · exact ij hi
  · exact jk (ij hi)

private theorem minimal_of (hD : ∀ r c, D r c → R r ∧ R c)
    (hr : ∀ r, R r → Cycle (D r) (w r) (b r))
    (hc : ∀ c, R c → Cycle (fun r => D r c) (fun r => w r c) (fun r => b r c))
    (hF : Forced D w b) (hJ : Joined R D) (hw : Latin D w) : Minimal D w := by
  intro E m hE hne hm
  obtain ⟨_, _, hmne, hmr, hmc⟩ := hm
  have key : ∀ r c, E r c → m r c = b r c := by
    intro r c h
    obtain ⟨j, hj, ej⟩ := (hmr r (m r c)).2 ⟨c, h, rfl⟩
    obtain ⟨i, hi, ei⟩ := (hmc c (m r c)).2 ⟨r, h, rfl⟩
    exact hF r c _ (hE r c h) ⟨j, hE r j hj, ej⟩ ⟨i, hE i c hi, ei⟩ (hmne r c h)
  have row : ∀ r c d, E r c → D r d → E r d := by
    intro r c d h hd
    refine cycle_full (hr r (hD r d hd).1) (hw.1 r) (hE r) (fun x hx => ?_) h d hd
    exact (hmr r (b r x)).2 ⟨x, hx, key r x hx⟩
  have col : ∀ r t c, E r c → D t c → E t c := by
    intro r t c h ht
    refine cycle_full (Q := fun r => E r c) (hc c (hD t c ht).2)
      (fun x y => hw.2 x y c) (fun x => hE x c) (fun x hx => ?_) h t ht
    exact (hmc c (b x c)).2 ⟨x, hx, key x c hx⟩
  intro t d ht
  obtain ⟨r, c, h⟩ := hne
  obtain ⟨e, he⟩ := hJ (fun r => ∃ c, E r c)
    (fun r t c hrc htc ⟨x, hx⟩ => ⟨c, col r t c (row r x c hx hrc) htc⟩)
    r t (hD r c (hE r c h)).1 (hD t d ht).1 ⟨c, h⟩
  exact row t e d he ht

theorem resolved {A : Type} {R : A → Prop} {D : A → A → Prop} {w b : A → A → A}
    (h : Layout R D w b) (hw : Latin D w) (hb : Latin D b) :
    Mate D w b ∧ Regular R D w ∧ Regular R D b ∧ Minimal D w ∧ Minimal D b := by
  obtain ⟨hD, hr, hc, hx, hF, hJ⟩ := h
  have rowSym : ∀ r s, (∃ c, D r c ∧ w r c = s) ↔ ∃ c, D r c ∧ b r c = s := by
    intro r s
    constructor
    · rintro ⟨c, h, e⟩
      exact (cycle_symbols (hr r (hD r c h).1) s).1 ⟨c, h, e⟩
    · rintro ⟨c, h, e⟩
      exact (cycle_symbols (hr r (hD r c h).1) s).2 ⟨c, h, e⟩
  have colSym : ∀ c s, (∃ r, D r c ∧ w r c = s) ↔ ∃ r, D r c ∧ b r c = s := by
    intro c s
    constructor
    · rintro ⟨r, h, e⟩
      exact (cycle_symbols (hc c (hD r c h).2) s).1 ⟨r, h, e⟩
    · rintro ⟨r, h, e⟩
      exact (cycle_symbols (hc c (hD r c h).2) s).2 ⟨r, h, e⟩
  have reg : ∀ v : A → A → A, (∀ x r, (∃ c, D r c ∧ v r c = x) ↔ D x r) → Regular R D v := by
    intro v hv
    refine ⟨fun r c h => ⟨(hD r c h).1, (hD r c h).2, (hD _ r ((hv _ r).1 ⟨c, h, rfl⟩)).1⟩,
      fun x hR => ⟨cycle_three (hr x hR), cycle_three (hc x hR), ?_⟩⟩
    obtain ⟨i, j, k, hij, hjk, hki, hP⟩ := cycle_three (hr x hR)
    exact ⟨i, j, k, hij, hjk, hki, fun r => (hv x r).trans (hP r)⟩
  have hF' : Forced D b w := by
    intro r c t h hj hi hne
    refine Classical.byContradiction fun hn => hne ?_
    exact hF r c t h ((rowSym r t).2 hj) ((colSym c t).2 hi) hn
  refine ⟨⟨hw, hb, fun r c h => cycle_ne (hr r (hD r c h).1) (hw.1 r) c h, rowSym, colSym⟩,
    reg w hx, reg b fun x r => (rowSym r x).symm.trans (hx x r),
    minimal_of hD hr hc hF hJ hw, minimal_of hD (fun r h => cycle_reverse (hr r h))
      (fun c h => cycle_reverse (hc c h)) hF' hJ hb⟩

end BinaryTrade

#print axioms BinaryTrade.resolved
