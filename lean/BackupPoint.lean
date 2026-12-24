import BackupTrap

/-! Capture from the middle of a road and from a guarded point. Cops are
indexed by the lines of the current point through a fixed permutation, and
the point case is an induction on the labels not known to be on their lines. -/
namespace Backup.Board
open Finset Node

section
variable {k : ℕ} {P L : Type} {B : Board k P L}

private theorem near_cases {x y : B.Node} (h : Near B.graph x y) :
    x = y ∨ B.Edge x y ∨ B.Edge y x := h

private theorem mid_near {r : B.Road} {y : B.Node} (h : Near B.graph (.mid r) y) :
    y = .mid r ∨ y = .pt r.val.1 ∨ y = .pt r.val.2.2 := by
  rcases near_cases h with h | h | h
  · exact Or.inl h.symm
  · cases h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · cases h

private theorem pt_near {v : P} {y : B.Node} (h : Near B.graph (.pt v) y) :
    y = .pt v ∨ (∃ i, y = .ln (B.line v i)) ∨
      ∃ r : B.Road, y = .mid r ∧ (r.val.1 = v ∨ r.val.2.2 = v) := by
  rcases near_cases h with h | h | h
  · exact Or.inl h.symm
  · cases h
    exact Or.inr (Or.inl ⟨_, rfl⟩)
  · cases h
    · exact Or.inr (Or.inr ⟨_, rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨_, rfl, Or.inr rfl⟩)

private theorem line_pt (v : P) (i : Fin k) : Near B.graph (.ln (B.line v i)) (.pt v) :=
  (Edge.inc v i).back

private theorem cross_near {a b : L} (h : B.cross a b) : Near B.graph (.ln a) (.ln b) :=
  (Edge.direct h).near

/-- The ends of a road in either orientation. -/
private theorem mid_ends {r : B.Road} {v w : P}
    (hr : r.val.1 = v ∧ r.val.2.2 = w ∨ r.val.1 = w ∧ r.val.2.2 = v) {y : B.Node}
    (h : Near B.graph (.mid r) y) : y = .mid r ∨ y = .pt v ∨ y = .pt w := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mid_near h
  · rcases mid_near h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- Two chosen cops step, the others wait. -/
private theorem two_step {F : Fin k → B.Node} {i a : Fin k} (hia : i ≠ a) {X Y : B.Node}
    (hi : Near B.graph (F i) X) (ha : Near B.graph (F a) Y) :
    ∃ F' : Fin k → B.Node, F' i = X ∧ F' a = Y ∧ ∀ c, Near B.graph (F c) (F' c) := by
  refine ⟨fun c => if c = i then X else if c = a then Y else F c, ?_, ?_, ?_⟩
  · change (if i = i then X else if i = a then Y else F i) = X
    exact ite_eq_left rfl
  · change (if a = i then X else if a = a then Y else F a) = Y
    exact (ite_eq_right (Ne.symm hia)).trans (ite_eq_left rfl)
  · intro c
    change Near B.graph (F c) (if c = i then X else if c = a then Y else F c)
    by_cases h1 : c = i
    · rw [ite_eq_left h1, h1]
      exact hi
    · by_cases h2 : c = a
      · rw [ite_eq_right h1, ite_eq_left h2, h2]
        exact ha
      · rw [ite_eq_right h1, ite_eq_right h2]
        exact Near.refl _ _

private theorem split_fun (O : Finset (Fin k)) (X Y : Fin k → B.Node) :
    ∃ F' : Fin k → B.Node, (∀ j, j ∈ O → F' j = X j) ∧ ∀ j, j ∉ O → F' j = Y j :=
  ⟨fun j => if j ∈ O then X j else Y j, fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩

private theorem exists_other (hk : 2 ≤ k) (a : Fin k) : ∃ i : Fin k, i ≠ a := by
  by_cases h : a.val = 0
  · refine ⟨⟨1, by omega⟩, fun h' => ?_⟩
    have h2 : 1 = a.val := congrArg Fin.val h'
    omega
  · refine ⟨⟨0, by omega⟩, fun h' => ?_⟩
    have h2 : 0 = a.val := congrArg Fin.val h'
    omega

private theorem arch_exists {a b : L} (hs : B.sign a ≠ B.sign b) (hc : ¬ B.cross a b) :
    ∃ y : B.Node, Near B.graph (.ln a) y ∧ Near B.graph y (.ln b) :=
  ⟨.arch ⟨(a, b), hs, hc⟩, (Edge.archL (B := B) ⟨(a, b), hs, hc⟩).back,
    (Edge.archR (B := B) ⟨(a, b), hs, hc⟩).near⟩

/-- Along a branch every other colour has a two-step connection. -/
private theorem bridge {v w : P} {a : Fin k} (hb : B.branch v a w) :
    ∃ z : Fin k → B.Node, ∀ j, j ≠ a →
      Near B.graph (.ln (B.line v j)) (z j) ∧ Near B.graph (z j) (.ln (B.line w j)) := by
  have h : ∀ j, ∃ y : B.Node, j ≠ a →
      Near B.graph (.ln (B.line v j)) y ∧ Near B.graph y (.ln (B.line w j)) := by
    intro j
    by_cases hj : j = a
    · exact ⟨.hub, fun h => absurd hj h⟩
    · have hs : B.sign (B.line v j) ≠ B.sign (B.line w j) := fun h =>
        B.opposite (B.direct hb) ((B.parallel v a j).trans (h.trans (B.parallel w j a)))
      obtain ⟨y, h1, h2⟩ := arch_exists hs (B.indirect hb j hj)
      exact ⟨y, fun _ => ⟨h1, h2⟩⟩
  exact ⟨fun j => Classical.choose (h j), fun j hj => Classical.choose_spec (h j) hj⟩

end

theorem span_play {k : ℕ} {P L : Type} (B : Board k P L) : B.SpanPlay := by
  intro p e i j hij hi hj y hy
  rcases mid_near hy with rfl | rfl | rfl
  · obtain ⟨q, hqi, hqj, hstep⟩ := two_step (F := p) hij hi (Near.refl B.graph (p j))
    refine Trap.move ?_ hstep
    intro y hy
    rcases mid_near hy with rfl | rfl | rfl
    · exact catchAt i (by rw [hqi]; exact (Edge.roadL e).back)
    · exact catchAt i (by rw [hqi]; exact Near.refl _ _)
    · exact catchAt j (by rw [hqj]; exact hj)
  · exact catchAt i hi
  · exact catchAt j hj

section
variable {k : ℕ} {P L : Type} {B : Board k P L}

private theorem catchL (e : Equiv.Perm (Fin k)) (F : Fin k → B.Node) {x : B.Node} (i : Fin k)
    (near : Near B.graph (F i) x) : Win B.graph false univ (fun c => F (e.symm c)) x := by
  refine catchAt (e i) ?_
  rw [Equiv.symm_apply_apply]
  exact near

private theorem moveL (e : Equiv.Perm (Fin k)) (F F' : Fin k → B.Node) {x : B.Node}
    (h : B.Trap (fun c => F' (e.symm c)) x) (step : ∀ i, Near B.graph (F i) (F' i)) :
    Win B.graph false univ (fun c => F (e.symm c)) x :=
  Trap.move h fun c => step (e.symm c)

private theorem spanL (e : Equiv.Perm (Fin k)) (F : Fin k → B.Node) (r : B.Road) {i j : Fin k}
    (hij : i ≠ j) (hi : Near B.graph (F i) (.pt r.val.1))
    (hj : Near B.graph (F j) (.pt r.val.2.2)) :
    B.Trap (fun c => F (e.symm c)) (.mid r) := by
  refine span_play B (fun c => F (e.symm c)) r (e i) (e j) (fun h => hij (e.injective h)) ?_ ?_
  · rw [Equiv.symm_apply_apply]
    exact hi
  · rw [Equiv.symm_apply_apply]
    exact hj

private theorem spanS (e : Equiv.Perm (Fin k)) (F : Fin k → B.Node) {r : B.Road} {v w : P}
    (hr : r.val.1 = v ∧ r.val.2.2 = w ∨ r.val.1 = w ∧ r.val.2.2 = v) {i j : Fin k}
    (hij : i ≠ j) (hi : Near B.graph (F i) (.pt v)) (hj : Near B.graph (F j) (.pt w)) :
    B.Trap (fun c => F (e.symm c)) (.mid r) := by
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact spanL e F r hij hi hj
  · exact spanL e F r (Ne.symm hij) hj hi

/-- The robber has stepped from a guarded point onto a road of colour a. -/
private theorem mid_case (hk : 2 ≤ k) (e : Equiv.Perm (Fin k)) {n : ℕ}
    (ih : ∀ (O : Finset (Fin k)) (F : Fin k → B.Node) (v : P), O.card < n →
      (∀ i, Near B.graph (F i) (.ln (B.line v i))) →
      (∀ i, i ∉ O → F i = .ln (B.line v i)) →
      B.Trap (fun c => F (e.symm c)) (.pt v))
    {O : Finset (Fin k)} {F : Fin k → B.Node} {v w : P} {a : Fin k} {r : B.Road}
    (hO : O.card < n + 1)
    (hg : ∀ i, Near B.graph (F i) (.ln (B.line v i)))
    (hon : ∀ i, i ∉ O → F i = .ln (B.line v i))
    (hb : B.branch v a w)
    (hr : r.val.1 = v ∧ r.val.2.2 = w ∨ r.val.1 = w ∧ r.val.2.2 = v) :
    Win B.graph false univ (fun c => F (e.symm c)) (.mid r) := by
  have hx : Near B.graph (.ln (B.line v a)) (.ln (B.line w a)) := cross_near (B.direct hb)
  obtain ⟨z, hz⟩ := bridge hb
  by_cases ha : a ∈ O
  · obtain ⟨F1, h1in, h1out⟩ := split_fun O (fun j => Node.ln (B.line v j)) z
    have h1a : F1 a = .ln (B.line v a) := h1in a ha
    refine moveL e F F1 ?_ ?_
    · intro y hy
      rcases mid_ends hr hy with rfl | rfl | rfl
      · by_cases hex : ∃ i, i ≠ a ∧ i ∉ O
        · obtain ⟨i, hia, hiO⟩ := hex
          obtain ⟨F2, h2i, h2a, h2s⟩ := two_step (F := F1) hia
            (X := Node.ln (B.line w i)) (Y := Node.ln (B.line v a))
            (by rw [h1out i hiO]; exact (hz i hia).2) (by rw [h1a]; exact Near.refl _ _)
          exact moveL e F1 F2 (spanS e F2 hr (Ne.symm hia)
            (by rw [h2a]; exact line_pt v a) (by rw [h2i]; exact line_pt w i)) h2s
        · obtain ⟨i, hia⟩ := exists_other hk a
          have hi : i ∈ O := Classical.byContradiction fun h => hex ⟨i, hia, h⟩
          have h1i : F1 i = .ln (B.line v i) := h1in i hi
          obtain ⟨F2, h2a, h2i, h2s⟩ := two_step (F := F1) (Ne.symm hia)
            (X := Node.ln (B.line w a)) (Y := Node.ln (B.line v i))
            (by rw [h1a]; exact hx) (by rw [h1i]; exact Near.refl _ _)
          exact moveL e F1 F2 (spanS e F2 hr hia
            (by rw [h2i]; exact line_pt v i) (by rw [h2a]; exact line_pt w a)) h2s
      · exact catchL e F1 a (by rw [h1a]; exact line_pt v a)
      · obtain ⟨F3, h3in, h3out⟩ := split_fun (O.erase a) z (fun j => Node.ln (B.line w j))
        refine moveL e F1 F3 (ih (O.erase a) F3 w ?_ ?_ ?_) ?_
        · have := Finset.card_erase_lt_of_mem ha
          omega
        · intro j
          by_cases hj : j ∈ O.erase a
          · rw [h3in j hj]
            exact (hz j (Finset.ne_of_mem_erase hj)).2
          · rw [h3out j hj]
            exact Near.refl _ _
        · intro j hj
          exact h3out j hj
        · intro j
          by_cases hja : j = a
          · have h3a : F3 a = .ln (B.line w a) :=
              h3out a fun h => Finset.ne_of_mem_erase h rfl
            rw [hja, h1a, h3a]
            exact hx
          · by_cases hj : j ∈ O
            · have h1j : F1 j = .ln (B.line v j) := h1in j hj
              rw [h1j, h3in j (Finset.mem_erase.mpr ⟨hja, hj⟩)]
              exact (hz j hja).1
            · have h3j : F3 j = .ln (B.line w j) :=
                h3out j fun h => hj (Finset.mem_of_mem_erase h)
              rw [h1out j hj, h3j]
              exact (hz j hja).2
    · intro j
      by_cases hj : j ∈ O
      · have h1j : F1 j = .ln (B.line v j) := h1in j hj
        rw [h1j]
        exact hg j
      · have hja : j ≠ a := fun h => hj (by rw [h]; exact ha)
        rw [hon j hj, h1out j hj]
        exact (hz j hja).1
  · obtain ⟨i, hia⟩ := exists_other hk a
    obtain ⟨F1, h1i, h1a, h1s⟩ := two_step (F := F) hia
      (X := Node.ln (B.line v i)) (Y := Node.ln (B.line w a))
      (hg i) (by rw [hon a ha]; exact hx)
    exact moveL e F F1 (spanS e F1 hr hia
      (by rw [h1i]; exact line_pt v i) (by rw [h1a]; exact line_pt w a)) h1s

private theorem point_aux (hk : 2 ≤ k) (e : Equiv.Perm (Fin k)) :
    ∀ (n : ℕ) (O : Finset (Fin k)) (F : Fin k → B.Node) (v : P), O.card < n →
      (∀ i, Near B.graph (F i) (.ln (B.line v i))) →
      (∀ i, i ∉ O → F i = .ln (B.line v i)) →
      B.Trap (fun c => F (e.symm c)) (.pt v) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ hO
    exact absurd hO (Nat.not_lt_zero _)
  | succ n ih =>
    intro O F v hO hg hon y hy
    rcases pt_near hy with rfl | ⟨i, rfl⟩ | ⟨r, rfl, hr⟩
    · have i0 : Fin k := ⟨0, by omega⟩
      by_cases h0 : i0 ∈ O
      · have hn : 0 < n := by
          have := Finset.card_pos.mpr ⟨i0, h0⟩
          omega
        refine moveL e F (fun i => Node.ln (B.line v i))
          (ih ∅ (fun i => Node.ln (B.line v i)) v ?_ ?_ ?_) hg
        · rw [Finset.card_empty]
          exact hn
        · intro i
          exact Near.refl _ _
        · intro i _
          rfl
      · exact catchL e F i0 (by rw [hon i0 h0]; exact line_pt v i0)
    · exact catchL e F i (hg i)
    · rcases hr with rfl | rfl
      · exact mid_case hk e ih hO hg hon r.property (Or.inl ⟨rfl, rfl⟩)
      · exact mid_case hk e ih hO hg hon (B.reverse r.property) (Or.inr ⟨rfl, rfl⟩)

end

theorem point_play {k : ℕ} {P L : Type} (B : Board k P L) (hk : 2 ≤ k) : B.PointPlay := by
  intro p v hp
  obtain ⟨e, he⟩ := hp
  have hq : (fun c => p (e (e.symm c))) = p :=
    funext fun c => congrArg p (Equiv.apply_symm_apply e c)
  have h : B.Trap (fun c => p (e (e.symm c))) (.pt v) :=
    point_aux hk e (k + 1) univ (fun i => p (e i)) v
      (Nat.lt_succ_of_le (Finset.card_fin k).le) he
      (fun i hi => absurd (Finset.mem_univ i) hi)
  exact Eq.subst (motive := fun q => B.Trap q (.pt v)) hq h

end Backup.Board

#print axioms Backup.Board.span_play
#print axioms Backup.Board.point_play
