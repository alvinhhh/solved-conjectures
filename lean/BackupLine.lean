import BackupTrap

/-! Play against a robber on a line. One cop follows next to the robber. The
others wait at the hub, except that one of them moves to the guard of a line
of negative sign as soon as the robber enters it. -/
namespace Backup.Board
open Finset Node
variable {k : ℕ} {P L : Type} {B : Board k P L} {p : Fin k → B.Node}

private theorem near_post {a : L} {w : B.Node} (h : Near B.graph (.post a) w) :
    w = .post a ∨ w = .hub ∨ w = .ln a := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · cases h <;> simp
  · cases h

private theorem near_arch {f : B.Arch} {w : B.Node} (h : Near B.graph (.arch f) w) :
    w = .arch f ∨ w = .ln f.val.1 ∨ w = .ln f.val.2 := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · cases h <;> simp
  · cases h

private theorem near_link {f : B.Gate} {w : B.Node} (h : Near B.graph (.link f) w) :
    w = .link f ∨ w = .guard f.val.1 ∨ w = .ln f.val.2 := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · cases h <;> simp
  · cases h

/-- Two cops move so that they cover every answer. -/
private theorem squeeze {i j : Fin k} {x y w : B.Node} (ij : j ≠ i)
    (hi : Near B.graph (p i) x) (hj : Near B.graph (p j) y)
    (cover : ∀ u, Near B.graph w u → Near B.graph x u ∨ Near B.graph y u) :
    Win B.graph false univ p w := by
  refine Trap.move (q := fun n => if n = i then x else if n = j then y else p n) ?_ ?_
  · intro u hu
    rcases cover u hu with h | h
    · exact catchAt i (by simpa using h)
    · exact catchAt j (by simpa [ij] using h)
  · intro n
    by_cases h : n = i
    · subst n
      simpa using hi
    · by_cases g : n = j
      · subst n
        simpa [ij] using hj
      · simpa [h, g] using Near.refl B.graph (p n)

/-- The following cop takes colour c, and the swap assigns the other colours. -/
private theorem gather (point : B.PointPlay) {v : P} {c i : Fin k}
    (hi : Near B.graph (p i) (.ln (B.line v c)))
    (others : ∀ n, n ≠ i → ∃ z, Near B.graph (p n) z ∧
      Near B.graph z (.ln (B.line v (Equiv.swap i c n)))) :
    Win B.graph false univ p (.pt v) := by
  have all : ∀ n, ∃ z, Near B.graph (p n) z ∧
      Near B.graph z (.ln (B.line v (Equiv.swap i c n))) := by
    intro n
    by_cases h : n = i
    · subst n
      exact ⟨_, hi, by simpa using Near.refl B.graph (.ln (B.line v c))⟩
    · exact others n h
  choose q step goal using all
  refine Trap.move (point q v ⟨Equiv.swap i c, fun m => ?_⟩) step
  simpa using goal (Equiv.swap i c m)

private theorem to_post (a : L) : Near B.graph .hub (.post a) := (Edge.postHub a).back

/-- A cop between two lines covers the far one, and the follower the near one. -/
private theorem close_arch {i j : Fin k} {f : B.Arch} {a b : L} {y : B.Node} (ij : j ≠ i)
    (ends : (f.val.1 = a ∧ f.val.2 = b) ∨ (f.val.1 = b ∧ f.val.2 = a))
    (hi : Near B.graph (p i) (.ln a)) (hj : Near B.graph (p j) y)
    (hy : Near B.graph y (.ln b)) : Win B.graph false univ p (.arch f) := by
  refine squeeze ij hi hj fun u hu => ?_
  rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases near_arch hu with rfl | rfl | rfl
    · exact Or.inl (Edge.archL f).back
    · exact Or.inl (Near.refl _ _)
    · exact Or.inr hy
  · rcases near_arch hu with rfl | rfl | rfl
    · exact Or.inl (Edge.archR f).back
    · exact Or.inr hy
    · exact Or.inl (Near.refl _ _)

private theorem close_link {i j : Fin k} {f : B.Gate} {y : B.Node} (ij : j ≠ i)
    (hi : Near B.graph (p i) (.ln f.val.2)) (hj : Near B.graph (p j) y)
    (hy : Near B.graph y (.guard f.val.1)) : Win B.graph false univ p (.link f) := by
  refine squeeze ij hi hj fun u hu => ?_
  rcases near_link hu with rfl | rfl | rfl
  · exact Or.inl (Edge.linkLine f).back
  · exact Or.inr hy
  · exact Or.inl (Near.refl _ _)

/-- The robber is on a negative line whose guard is occupied. -/
private theorem watched (point : B.PointPlay) {a : L} {i j : Fin k} (ij : j ≠ i)
    (neg : B.sign a = false) (hi : Near B.graph (p i) (.ln a)) (hj : p j = .guard a)
    (rest : ∀ n, n ≠ i → n ≠ j → p n = .hub) : B.Trap p (.ln a) := by
  have watch : Near B.graph (p j) .hub := hj ▸ (Edge.watch a).near
  have reach : ∀ b, (h : ¬ B.cross a b) →
      Near B.graph (p j) (.link ⟨(a, b), neg, h⟩) := fun b h =>
    hj ▸ (Edge.linkGuard (B := B) ⟨(a, b), neg, h⟩).back
  have past : ∀ b, (h : ¬ B.cross a b) →
      Near B.graph (.link ⟨(a, b), neg, h⟩) (.ln b) := fun b h =>
    (Edge.linkLine (B := B) ⟨(a, b), neg, h⟩).near
  intro w hw
  rcases hw with rfl | h | h
  · exact catchAt i hi
  · cases h with
    | direct h => exact catchAt j (hj ▸ (Edge.cover neg h).near)
  · cases h with
    | inc v c =>
      refine gather point hi fun n hn => ?_
      by_cases g : n = j
      · subst n
        have h : ¬ B.cross (B.line v c) (B.line v (Equiv.swap i c j)) := fun h =>
          B.opposite h (B.parallel v _ _)
        exact ⟨_, reach _ h, past _ h⟩
      · exact ⟨_, rest n hn g ▸ to_post _, (Edge.postLine _).near⟩
    | postLine =>
      refine squeeze ij hi watch fun u hu => ?_
      rcases near_post hu with rfl | rfl | rfl
      · exact Or.inl (Edge.postLine a).back
      · exact Or.inr (Near.refl _ _)
      · exact Or.inl (Near.refl _ _)
    | archL f =>
      exact close_arch ij (Or.inl ⟨rfl, rfl⟩) hi (reach _ f.property.2) (past _ f.property.2)
    | archR f =>
      have h : ¬ B.cross f.val.2 f.val.1 := fun h => f.property.2 (B.flip h)
      exact close_arch ij (Or.inr ⟨rfl, rfl⟩) hi (reach _ h) (past _ h)
    | direct h => exact catchAt j (hj ▸ (Edge.cover neg (B.flip h)).near)
    | cover hc h => exact absurd (hc.trans neg.symm) (B.opposite h)
    | linkLine f => exact close_link ij hi watch (Edge.watch _).back

/-- Apart from the direct line edges, all moves are answered from the hub. -/
private theorem open_line (point : B.PointPlay) {a : L} {i j : Fin k} (ij : j ≠ i)
    (hi : Near B.graph (p i) (.ln a)) (rest : ∀ n, n ≠ i → p n = .hub)
    (turn : ∀ b, B.cross a b → Win B.graph false univ p (.ln b)) : B.Trap p (.ln a) := by
  have hj := rest j ij
  intro w hw
  rcases hw with rfl | h | h
  · exact catchAt i hi
  · cases h with
    | direct h => exact turn _ h
  · cases h with
    | inc v c =>
      exact gather point hi fun n hn =>
        ⟨_, rest n hn ▸ to_post _, (Edge.postLine _).near⟩
    | postLine => exact catchAt j (hj ▸ to_post a)
    | archL f =>
      exact close_arch ij (Or.inl ⟨rfl, rfl⟩) hi (hj ▸ to_post _) (Edge.postLine _).near
    | archR f =>
      exact close_arch ij (Or.inr ⟨rfl, rfl⟩) hi (hj ▸ to_post _) (Edge.postLine _).near
    | direct h => exact turn _ (B.flip h)
    | cover hc h => exact catchAt j (hj ▸ (Edge.watch _).back)
    | linkLine f =>
      exact close_link ij hi (hj ▸ (Edge.watch _).back) (Near.refl _ _)

private theorem positive_line (point : B.PointPlay) {a : L} {i j : Fin k} (ij : j ≠ i)
    (pos : B.sign a = true) (hi : Near B.graph (p i) (.ln a))
    (rest : ∀ n, n ≠ i → p n = .hub) : B.Trap p (.ln a) := by
  refine open_line point ij hi rest fun b h => ?_
  have neg : B.sign b = false := by
    have g := B.opposite h
    rw [pos] at g
    simpa using g.symm
  refine Trap.move
    (q := fun n => if n = i then .ln a else if n = j then .guard b else .hub)
    (watched point ij neg ?_ ?_ ?_) ?_
  · simpa using (Edge.direct h).near
  · simp [ij]
  · intro n hn g
    simp [hn, g]
  · intro n
    by_cases hn : n = i
    · subst n
      simpa using hi
    · rw [rest n hn]
      by_cases g : n = j
      · subst n
        simpa [ij] using (Edge.watch b).back
      · simpa [hn, g] using Near.refl B.graph .hub

private theorem negative_line (point : B.PointPlay) {a : L} {i j : Fin k} (ij : j ≠ i)
    (neg : B.sign a = false) (hi : Near B.graph (p i) (.ln a))
    (rest : ∀ n, n ≠ i → p n = .hub) : B.Trap p (.ln a) := by
  refine open_line point ij hi rest fun b h => ?_
  have pos : B.sign b = true := by
    have g := B.opposite h
    rw [neg] at g
    simpa using g.symm
  refine Trap.move (q := fun n => if n = i then .ln a else .hub)
    (positive_line point ij pos ?_ ?_) ?_
  · simpa using (Edge.direct h).near
  · intro n hn
    simp [hn]
  · intro n
    by_cases hn : n = i
    · subst n
      simpa using hi
    · simpa [hn, rest n hn] using Near.refl B.graph .hub

theorem line_play {k : ℕ} {P L : Type} (B : Board k P L) (hk : 2 ≤ k)
    (point : B.PointPlay) : B.LinePlay := by
  intro p a i hi rest
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  obtain ⟨j, ij⟩ := exists_ne i
  cases sign : B.sign a with
  | false => exact negative_line point ij sign hi rest
  | true => exact positive_line point ij sign hi rest

end Backup.Board

#print axioms Backup.Board.line_play
