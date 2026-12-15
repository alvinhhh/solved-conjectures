import OuterGraph

namespace PeripheralCut

open SimpleGraph

variable {A : Type} {f : A → Tag}

private lemma inner_two (hf : Function.Surjective f) (x y : Room × A) :
    (graph f).edist (.inr x) (.inr y) ≤ 2 := by
  have index : ∀ a b : Fin 3, ∃ j, a ≠ j ∧ b ≠ j := by decide
  obtain ⟨j,hx,hy⟩ := index x.1.2.1 y.1.2.1
  obtain ⟨a,ha⟩ := hf (false,j)
  have left : (graph f).Adj (.inr x) (.inl a) :=
    ⟨by simp, by change near (f a) x.1; rw [ha]; exact hx⟩
  have right : (graph f).Adj (.inl a) (.inr y) :=
    ⟨by simp, by change near (f a) y.1; rw [ha]; exact hy⟩
  exact SimpleGraph.edist_triangle (v := .inl a) |>.trans
      (by rw [edist_eq_one_iff_adj.mpr left, edist_eq_one_iff_adj.mpr right]; exact le_rfl)

private lemma contact (f : A → Tag) (a : A) :
    ∃ x, (graph f).Adj (.inl a) (.inr x) := by
  obtain ⟨j,hj⟩ := exists_ne (f a).2
  refine ⟨⟨(false, if (f a).1 then (f a).2 else j, true), a⟩, by simp, ?_⟩
  change near (f a) _
  cases h : (f a).1 <;> simp [near, h, hj]

theorem inner_eccent (hf : Function.Surjective f) (x : Room × A) :
    (graph f).eccent (.inr x) ≤ 3 := by
  apply iSup_le
  rintro (a|y)
  · obtain ⟨y,hy⟩ := contact f a
    refine SimpleGraph.edist_triangle (v := .inr y) |>.trans ?_
    rw [edist_eq_one_iff_adj.mpr hy.symm]
    exact add_le_add (inner_two hf x y) le_rfl
  · exact (inner_two hf x y).trans (by decide)

theorem diameter_le (hf : Function.Surjective f) : (graph f).ediam ≤ 4 := by
  apply ediam_le_of_edist_le
  rintro (a|x) y
  · obtain ⟨x,hx⟩ := contact f a
    refine SimpleGraph.edist_triangle (v := .inr x) |>.trans ?_
    rw [edist_eq_one_iff_adj.mpr hx]
    exact add_le_add le_rfl (edist_le_eccent.trans (inner_eccent hf x))
  · exact edist_le_eccent.trans ((inner_eccent hf x).trans (by decide))

private def value (i : Fin 3) (t : Tag) : ℕ :=
  if t.1 then if t.2 = i then 0 else 4 else if t.2 = i then 4 else 2

private def depth (i : Fin 3) (r : Room) : ℕ :=
  if r.2.1 = i then if r.2.2 then 1 else 2 else 3

private def level (i : Fin 3) (f : A → Tag) : Vertex A → ℕ
  | .inl a => value i (f a)
  | .inr (r,_) => depth i r

private lemma step (i : Fin 3) {x y : Vertex A} (h : (graph f).Adj x y) :
    level i f y ≤ level i f x + 1 := by
  obtain ⟨_, h⟩ := h
  rcases x with a | ⟨r,a⟩ <;> rcases y with b | ⟨s,b⟩ <;>
    simp only [level, joined, near, link, depth, value] at * <;> grind

private lemma separation (i : Fin 3) (x y : Vertex A) :
    (level i f y : ENat) ≤ level i f x + (graph f).edist x y := by
  have aux {a b : Vertex A} (p : (graph f).Walk a b) :
      level i f b ≤ level i f a + p.length := by
    induction p with
    | nil => simp
    | cons h w ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := step i h
      omega
  by_cases h : (graph f).edist x y = ⊤
  · simp [h]
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top h
  rw [← hp, ← Nat.cast_add]
  exact Nat.cast_le.mpr (aux p)

theorem opposite (hf : Function.Surjective f) (a : A) :
    (graph f).eccent (.inl a) = 4 := by
  obtain ⟨b,hb⟩ := hf (!(f a).1, (f a).2)
  have h : 4 ≤ (graph f).edist (.inl a) (.inl b) := by
    cases ha : (f a).1
    · rw [edist_comm]
      simpa [level, value, hb, ha] using separation (f := f) (f a).2 (.inl b) (.inl a)
    · simpa [level, value, hb, ha] using separation (f := f) (f a).2 (.inl a) (.inl b)
  exact le_antisymm (eccent_le_ediam.trans (diameter_le hf)) (h.trans edist_le_eccent)

end PeripheralCut

#print axioms PeripheralCut.inner_eccent
#print axioms PeripheralCut.diameter_le
#print axioms PeripheralCut.opposite
