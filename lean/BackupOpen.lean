import BackupTrap

/-! The opening of the ordinary game. All cops start at the hub, and each
starting vertex of the robber is reduced to one of the three local plays. -/
namespace Backup.Board
open Finset Node

section
variable {k : ℕ} {P L : Type} {B : Board k P L}

private theorem near_cases {x w : B.Node} (h : Near B.graph x w) :
    w = x ∨ B.Edge x w ∨ B.Edge w x :=
  h.elim (fun g => Or.inl g.symm) (fun g => Or.inr g)

private theorem mid_near {e : B.Road} {w : B.Node} (h : Near B.graph (.mid e) w) :
    w = .mid e ∨ w = .pt e.val.1 ∨ w = .pt e.val.2.2 := by
  rcases near_cases h with h | h | h
  · exact Or.inl h
  · cases h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · cases h

private theorem arch_near {f : B.Arch} {w : B.Node} (h : Near B.graph (.arch f) w) :
    w = .arch f ∨ w = .ln f.val.1 ∨ w = .ln f.val.2 := by
  rcases near_cases h with h | h | h
  · exact Or.inl h
  · cases h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · cases h

private theorem link_near {f : B.Gate} {w : B.Node} (h : Near B.graph (.link f) w) :
    w = .link f ∨ w = .guard f.val.1 ∨ w = .ln f.val.2 := by
  rcases near_cases h with h | h | h
  · exact Or.inl h
  · cases h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · cases h

private theorem other (hk : 2 ≤ k) (i : Fin k) : ∃ j : Fin k, i ≠ j := by
  by_cases h : i.val = 0
  · refine ⟨⟨1, by omega⟩, fun g => ?_⟩
    have t : i.val = 1 := congrArg Fin.val g
    omega
  · refine ⟨⟨0, by omega⟩, fun g => ?_⟩
    have t : i.val = 0 := congrArg Fin.val g
    exact h t

/-- One cop is placed at a chosen vertex. -/
private def put (i : Fin k) (x : B.Node) (r : Fin k → B.Node) : Fin k → B.Node :=
  fun j => if j = i then x else r j

private theorem put_self (i : Fin k) (x : B.Node) (r : Fin k → B.Node) : put i x r i = x := by
  show (if i = i then x else r i) = x
  exact ite_eq_left rfl

private theorem put_ne {i j : Fin k} (x : B.Node) (r : Fin k → B.Node) (h : j ≠ i) :
    put i x r j = r j := by
  show (if j = i then x else r j) = r j
  exact ite_eq_right h

private theorem put_near_self (i : Fin k) (x : B.Node) (r : Fin k → B.Node) {y : B.Node}
    (h : Near B.graph x y) : Near B.graph (put i x r i) y := by
  rw [put_self]
  exact h

private theorem put_near_ne {i j : Fin k} (x : B.Node) (r : Fin k → B.Node) {y : B.Node}
    (hne : j ≠ i) (h : Near B.graph (r j) y) : Near B.graph (put i x r j) y := by
  rw [put_ne x r hne]
  exact h

private theorem put_from (i : Fin k) (y : B.Node) (p s : Fin k → B.Node)
    (hy : Near B.graph (p i) y) (hs : ∀ j, j ≠ i → Near B.graph (p j) (s j)) :
    ∀ j, Near B.graph (p j) (put i y s j) := by
  intro j
  by_cases h : j = i
  · rw [h, put_self]
    exact hy
  · rw [put_ne y s h]
    exact hs j h

private theorem put_to (i : Fin k) (x : B.Node) (r q : Fin k → B.Node)
    (hx : Near B.graph x (q i)) (hr : ∀ j, j ≠ i → Near B.graph (r j) (q j)) :
    ∀ j, Near B.graph (put i x r j) (q j) := by
  intro j
  by_cases h : j = i
  · rw [h, put_self]
    exact hx
  · rw [put_ne x r h]
    exact hr j h

private theorem put_step (i : Fin k) (x y : B.Node) (r s : Fin k → B.Node)
    (hx : Near B.graph x y) (hr : ∀ j, j ≠ i → Near B.graph (r j) (s j)) :
    ∀ j, Near B.graph (put i x r j) (put i y s j) :=
  put_to i x r (put i y s) (by rw [put_self]; exact hx)
    (fun j h => by rw [put_ne y s h]; exact hr j h)

/-- After one more move each cop is next to its own line at the point. -/
private theorem toPoint {p : Fin k → B.Node} {v : P} (point : B.PointPlay)
    (q : Fin k → B.Node) (step : ∀ j, Near B.graph (p j) (q j))
    (cover : ∀ j, Near B.graph (q j) (.ln (B.line v j))) :
    Win B.graph false univ p (.pt v) := by
  have g : B.Guarded q v := ⟨Equiv.refl _, cover⟩
  exact Trap.move (point q v g) step

private theorem ptWin (point : B.PointPlay) (v : P) :
    Win B.graph false univ (fun _ : Fin k => (Node.hub : B.Node)) (.pt v) :=
  toPoint point (fun j => .post (B.line v j)) (fun _ => (Edge.postHub _).back)
    (fun _ => (Edge.postLine _).near)

private theorem lnWin (lp : B.LinePlay) (i : Fin k) (a : L) :
    Win B.graph false univ (fun _ : Fin k => (Node.hub : B.Node)) (.ln a) :=
  Trap.move
    (lp (put i (.post a) (fun _ => .hub)) a i (put_near_self i _ _ (Edge.postLine a).near)
      (fun _ hj => put_ne _ _ hj))
    (put_from i _ (fun _ => Node.hub) _ (Edge.postHub a).back (fun _ _ => Near.refl _ _))

private theorem archWin (hk : 2 ≤ k) (i : Fin k) (f : B.Arch) :
    Win B.graph false univ (fun _ : Fin k => (Node.hub : B.Node)) (.arch f) := by
  obtain ⟨j0, hj⟩ := other hk i
  have hji : j0 ≠ i := fun g => hj g.symm
  have far : ∀ x : B.Node, Near B.graph
      (put i x (put j0 (.post f.val.2) (fun _ => .hub)) j0) (.ln f.val.2) := fun _ =>
    put_near_ne _ _ hji (put_near_self j0 _ _ (Edge.postLine _).near)
  have t2 : B.Trap (put i (.ln f.val.1) (put j0 (.post f.val.2) (fun _ => .hub)))
      (.arch f) := by
    intro y hy
    rcases arch_near hy with rfl | rfl | rfl
    · exact catchAt i (put_near_self i _ _ (Edge.archL f).back)
    · exact catchAt i (put_near_self i _ _ (Near.refl _ _))
    · exact catchAt j0 (far _)
  have t1 : B.Trap (put i (.post f.val.1) (put j0 (.post f.val.2) (fun _ => .hub)))
      (.arch f) := by
    intro y hy
    rcases arch_near hy with rfl | rfl | rfl
    · exact Trap.move t2
        (put_step i _ _ _ _ (Edge.postLine _).near (fun _ _ => Near.refl _ _))
    · exact catchAt i (put_near_self i _ _ (Edge.postLine _).near)
    · exact catchAt j0 (far _)
  exact Trap.move t1
    (put_from i _ (fun _ => Node.hub) _ (Edge.postHub _).back
      (fun j _ => put_from j0 _ (fun _ => Node.hub) _ (Edge.postHub _).back
        (fun _ _ => Near.refl _ _) j))

private theorem linkWin (lp : B.LinePlay) (i : Fin k) (f : B.Gate) :
    Win B.graph false univ (fun _ : Fin k => (Node.hub : B.Node)) (.link f) := by
  have t1 : B.Trap (put i (.guard f.val.1) (fun _ => .hub)) (.link f) := by
    intro y hy
    rcases link_near hy with rfl | rfl | rfl
    · exact catchAt i (put_near_self i _ _ (Edge.linkGuard f).back)
    · exact catchAt i (put_near_self i _ _ (Near.refl _ _))
    · exact Trap.move
        (lp (put i (.link f) (fun _ => .hub)) f.val.2 i
          (put_near_self i _ _ (Edge.linkLine f).near) (fun _ hj => put_ne _ _ hj))
        (put_step i _ _ _ _ (Edge.linkGuard f).back (fun _ _ => Near.refl _ _))
  exact Trap.move t1
    (put_from i _ (fun _ => Node.hub) _ (Edge.watch _).back (fun _ _ => Near.refl _ _))

/-- The cop with the label of the road goes first. The final position has two
different cops next to the two ends. -/
private theorem midCore {v w : P} {i : Fin k} {x : B.Node} (hk : 2 ≤ k)
    (point : B.PointPlay) (hb : B.branch v i w)
    (hx : ∀ y, Near B.graph x y → y = x ∨ y = .pt v ∨ y = .pt w)
    (final : ∀ (q : Fin k → B.Node) (j : Fin k), i ≠ j → Near B.graph (q i) (.pt v) →
      Near B.graph (q j) (.pt w) → B.Trap q x) :
    Win B.graph false univ (fun _ : Fin k => (Node.hub : B.Node)) x := by
  obtain ⟨j0, hj⟩ := other hk i
  have hji : j0 ≠ i := fun g => hj g.symm
  have onV : ∀ r : Fin k → B.Node,
      Near B.graph (put i (.ln (B.line v i)) r i) (.pt v) := fun r =>
    put_near_self i _ r (Edge.inc v i).back
  have toW : ∀ p : Fin k → B.Node,
      (∀ j, Near B.graph (p j)
        (put i (.ln (B.line v i)) (fun j => .post (B.line w j)) j)) →
      Win B.graph false univ p (.pt w) := fun p step =>
    toPoint point (put i (.ln (B.line v i)) (fun j => .post (B.line w j))) step
      (put_to i _ _ (fun j => .ln (B.line w j)) (Edge.direct (B.direct hb)).near
        (fun _ _ => (Edge.postLine _).near))
  have t3 : B.Trap
      (put i (.ln (B.line v i)) (put j0 (.post (B.line w j0)) (fun _ => .hub))) x := by
    intro y hy
    rcases hx y hy with h | h | h
    · rw [h]
      exact Trap.move
        (final (put i (.ln (B.line v i)) (put j0 (.ln (B.line w j0)) (fun _ => .hub))) j0 hj
          (onV _) (put_near_ne _ _ hji (put_near_self j0 _ _ (Edge.inc w j0).back)))
        (put_step i _ _ _ _ (Near.refl _ _)
          (fun j _ => put_step j0 _ _ _ _ (Edge.postLine _).near
            (fun _ _ => Near.refl _ _) j))
    · rw [h]
      exact catchAt i (onV _)
    · rw [h]
      exact toW _ (put_step i _ _ _ _ (Near.refl _ _)
        (fun j _ => put_to j0 _ _ (fun j => .post (B.line w j)) (Near.refl _ _)
          (fun _ _ => (Edge.postHub _).back) j))
  have t2 : B.Trap (put i (.ln (B.line v i)) (fun _ => .hub)) x := by
    intro y hy
    rcases hx y hy with h | h | h
    · rw [h]
      exact Trap.move t3 (put_step i _ _ _ _ (Near.refl _ _)
        (fun j _ => put_from j0 _ (fun _ => Node.hub) _ (Edge.postHub _).back
          (fun _ _ => Near.refl _ _) j))
    · rw [h]
      exact catchAt i (onV _)
    · rw [h]
      exact toW _ (put_step i _ _ _ _ (Near.refl _ _) (fun _ _ => (Edge.postHub _).back))
  have t1 : B.Trap (put i (.post (B.line v i)) (fun _ => .hub)) x := by
    intro y hy
    rcases hx y hy with h | h | h
    · rw [h]
      exact Trap.move t2
        (put_step i _ _ _ _ (Edge.postLine _).near (fun _ _ => Near.refl _ _))
    · rw [h]
      exact toPoint point (fun j => .post (B.line v j))
        (put_to i _ _ (fun j => .post (B.line v j)) (Near.refl _ _)
          (fun _ _ => (Edge.postHub _).back))
        (fun _ => (Edge.postLine _).near)
    · rw [h]
      exact toW _
        (put_step i _ _ _ _ (Edge.postLine _).near (fun _ _ => (Edge.postHub _).back))
  exact Trap.move t1
    (put_from i _ (fun _ => Node.hub) _ (Edge.postHub _).back (fun _ _ => Near.refl _ _))

private theorem midWin (hk : 2 ≤ k) (point : B.PointPlay) (span : B.SpanPlay) (e : B.Road) :
    Win B.graph false univ (fun _ : Fin k => (Node.hub : B.Node)) (.mid e) :=
  midCore hk point e.property (fun _ h => mid_near h)
    (fun q j => span q e e.val.2.1 j)

end

/-- With at least two colours, k cops starting at the hub win the ordinary
game as soon as the point, span and line positions are won. -/
theorem ordinary {k : ℕ} {P L : Type} (B : Board k P L) (hk : 2 ≤ k) (point : B.PointPlay)
    (span : B.SpanPlay) (line : B.LinePlay) : Wins B.graph false k := by
  obtain ⟨i⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  show ∃ p : Fin k → B.Node, ∀ v, Win B.graph false univ p v
  refine ⟨fun _ => .hub, fun x => ?_⟩
  cases x with
  | pt v => exact ptWin point v
  | ln a => exact lnWin line i a
  | hub => exact catchAt i (Near.refl _ _)
  | mid e => exact midWin hk point span e
  | post a => exact catchAt i (Edge.postHub a).back
  | arch f => exact archWin hk i f
  | guard a => exact catchAt i (Edge.watch a).back
  | link f => exact linkWin line i f

end Backup.Board

#print axioms Backup.Board.ordinary
