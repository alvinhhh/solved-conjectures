import TightStubs
import TightAction

/-! The finite table test on the quotient of the stubs. -/

namespace TightCayley.Pattern

variable {V D : Type} (P : Pattern V D)

/-- The table has no free entries. On visible vertices the arc or its
stub specifies the image. At an omitted point the inverse entry specifies it. -/
structure IsTable (T : D → P.Space → P.Space) : Prop where
  inverse : ∀ s u, T (P.rev s) (T s u) = u
  commute : ∀ s t (x : V), T s (T t (.inl x)) = T t (T s (.inl x))
  distinct : ∀ x : V, Function.Injective (fun s => T s (.inl x))
  visible : ∀ x s y, P.arc x s y ↔ T s (.inl x) = .inl y
  stub : ∀ a : P.Stub, T a.s (.inl a.x) = .inr a.cell
  back : ∀ c : P.Cell, ∀ s, ∃ y : V, T s (.inr c) = .inl y

def Pass : Prop := ∃ T, P.IsTable T

variable {P} {T U : D → P.Space → P.Space}

theorem IsTable.unique (h : P.IsTable T) (g : P.IsTable U) : T = U := by
  have visible (s : D) (x : V) : T s (.inl x) = U s (.inl x) := by
    by_cases hx : P.Used x s
    · obtain ⟨y,hy⟩ := hx
      exact ((h.visible _ _ _).mp hy).trans ((g.visible _ _ _).mp hy).symm
    · exact (h.stub ⟨x,s,hx⟩).trans (g.stub ⟨x,s,hx⟩).symm
  funext s u
  cases u with
  | inl x => exact visible s x
  | inr c =>
    obtain ⟨x,hx⟩ := h.back c s
    have hm := h.inverse s (.inr c)
    rw [hx, visible] at hm
    rw [hx, ← hm]
    have hg := g.inverse (P.rev s) (.inl x)
    rw [P.flip] at hg
    exact hg.symm

theorem IsTable.global (h : P.IsTable T) (s t : D) (u : P.Space) :
    T s (T t u) = T t (T s u) := by
  cases u with
  | inl x => exact h.commute s t x
  | inr c =>
    obtain ⟨x,hx⟩ := h.back c s
    have e := h.commute (P.rev s) t x
    rw [← hx, h.inverse] at e
    have f := congrArg (T s) e
    have j := h.inverse (P.rev s) (T t (T s (.inr c)))
    rw [P.flip] at j
    exact f.symm.trans j

theorem IsTable.spans (h : P.IsTable T) (hc : P.Connected) (x : V) :
    Spans T (.inl x) := by
  intro C hx step
  have hv : ∀ y : V, C (.inl y) := by
    refine hc x (fun u => C (.inl u)) hx ?_
    intro u s v hu he
    rw [← (h.visible _ _ _).mp he]
    exact step s _ hu
  rintro (v|c)
  · exact hv v
  · induction c using Quot.inductionOn with
    | _ a =>
      change C (.inr a.cell)
      rw [← h.stub a]
      exact step _ _ (hv _)

theorem IsTable.realize [Finite V] [Finite D] [Nonempty V]
    (h : P.IsTable T) (hc : P.Connected) : P.Realizable := by
  obtain ⟨v⟩ := ‹Nonempty V›
  let o : P.Space := .inl v
  have surj (s : D) : Function.Surjective (T s) := by
    intro p
    exact ⟨T (P.rev s) p, by simpa only [P.flip s] using h.inverse (P.rev s) p⟩
  obtain ⟨A,hzero,htr⟩ := group_from_moves T o (h.spans hc v) h.global surj
  have hn (s : D) : T (P.rev s) o = -T s o := by
    apply eq_neg_of_add_eq_zero_left
    rw [← htr, hzero]
    simpa only [P.flip s] using h.inverse (P.rev s) o
  have nz (s : D) : T s o ≠ 0 := by
    intro he
    rw [hzero] at he
    exact P.simple ((h.visible v s v).mpr he)
  let L : P.Layout P.Space := {
    pos := Sum.inl
    dir := fun s => T s o
    pos_inj := fun _ _ eq => Sum.inl.inj eq
    dir_inj := h.distinct v
    dir_ne := nz
    neg := hn
    exact_arc := by
      intro x s y
      rw [h.visible, htr, eq_comm]
  }
  refine ⟨P.Space, A, inferInstance, L, ?_⟩
  rintro (x|c) hw s
  · exact (hw ⟨x,rfl⟩).elim
  · obtain ⟨y,hy⟩ := h.back c s
    refine ⟨y, ?_⟩
    change Sum.inl y = (Sum.inr c : P.Space) + T s o
    exact hy.symm.trans (htr s _)

theorem Layout.pass [Fintype D] [Nonempty D] {H : Type} [AddCommGroup H]
    (L : P.Layout H) {k : ℕ} (hr : P.Regular k)
    (hd : Fintype.card D < 2*k) (hw : L.Boundary) : P.Pass := by
  let e : P.Space ≃ H := Equiv.ofBijective L.place (L.reconstruct hr hd hw)
  let f (s : D) (p : P.Space) := e.symm (e p + L.dir s)
  have ev (s : D) (p : P.Space) : e (f s p) = e p + L.dir s :=
    e.apply_symm_apply _
  have base (x : V) : e (.inl x) = L.pos x := rfl
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s p
    apply e.injective
    rw [ev, ev, L.neg, add_neg_cancel_right]
  · intro s t x
    apply e.injective
    rw [ev, ev, ev, ev, add_right_comm]
  · intro x s t he
    have hj : e (f s (.inl x)) = e (f t (.inl x)) := congrArg e he
    rw [ev, ev] at hj
    exact L.dir_inj (add_left_cancel hj)
  · intro x s y
    rw [L.exact_arc, ← e.injective.eq_iff, ev, base, base, eq_comm]
  · intro a
    apply e.injective
    rw [ev]
    rfl
  · intro c s
    induction c using Quot.inductionOn with
    | _ a =>
      obtain ⟨v,hv⟩ := hw _ (L.not_visible a) s
      refine ⟨v, e.injective ?_⟩
      rw [ev, base]
      exact hv.symm

theorem strict_recognition [Finite V] [Fintype D] [Nonempty V] [Nonempty D]
    (hc : P.Connected) {k : ℕ} (hr : P.Regular k)
    (hd : Fintype.card D < 2 * k) : P.Realizable ↔ P.Pass := by
  constructor
  · rintro ⟨H,A,_,L,hw⟩
    exact L.pass hr hd hw
  · rintro ⟨_,h⟩
    exact h.realize hc

/-- There is exactly one bijection between two strict completions
fixing the original vertices and respecting all direction labels. -/
theorem Layout.completion_unique [Fintype D] [Nonempty D]
    {H K : Type} [AddCommGroup H] [AddCommGroup K]
    (L : P.Layout H) (M : P.Layout K) {k : ℕ} (hr : P.Regular k)
    (hd : Fintype.card D < 2*k) (hw : L.Boundary) (hv : M.Boundary) :
    ∃! e : H ≃ K, (∀ x, e (L.pos x) = M.pos x) ∧
      ∀ w s, e (w + L.dir s) = e w + M.dir s := by
  let l : P.Space ≃ H := Equiv.ofBijective L.place (L.reconstruct hr hd hw)
  let m : P.Space ≃ K := Equiv.ofBijective M.place (M.reconstruct hr hd hv)
  let e := l.symm.trans m
  have base (p : P.Space) : e (L.place p) = M.place p := by
    change m (l.symm (l p)) = m p
    rw [Equiv.symm_apply_apply]
  have vis (x : V) : e (L.pos x) = M.pos x := base (.inl x)
  have step (x : V) (s : D) : e (L.pos x + L.dir s) = M.pos x + M.dir s := by
    by_cases h : P.Used x s
    · obtain ⟨y,hy⟩ := h
      rw [← (L.exact_arc _ _ _).mp hy, vis, (M.exact_arc _ _ _).mp hy]
    · exact base (.inr (Stub.cell ⟨x,s,h⟩))
  refine ⟨e,⟨vis,?_⟩,?_⟩
  · intro w s
    by_cases h : ∃ x, L.pos x = w
    · obtain ⟨x,rfl⟩ := h
      rw [step, vis]
    obtain ⟨y,hy⟩ := hw w h s
    have hr' : L.pos y + L.dir (P.rev s) = w := by
      rw [hy,L.neg,add_neg_cancel_right]
    have hf := step y (P.rev s)
    rw [hr',M.neg] at hf
    rw [← hy,vis,hf,neg_add_cancel_right]
  · rintro f ⟨hf,hs⟩
    apply Equiv.ext
    intro w
    obtain ⟨p,rfl⟩ := L.place_surjective hw w
    rw [base]
    cases p with
    | inl x => exact hf x
    | inr c =>
      induction c using Quot.inductionOn with
      | _ a =>
        change f (L.pos a.x + L.dir a.s) = M.pos a.x + M.dir a.s
        rw [hs,hf]

end TightCayley.Pattern
