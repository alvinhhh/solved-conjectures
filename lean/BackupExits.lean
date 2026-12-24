import BackupFrame

/-! Disjoint zones and exits for a framed board. -/
namespace Backup.Board
open Finset Node
open scoped Classical
variable {k : ℕ} {P L : Type}

/-- The closed neighbourhood of a line. -/
private def Touch (B : Board k P L) (a : L) : B.Node → Prop
  | .pt u => ∃ i, B.line u i = a
  | .ln b => b = a ∨ B.cross b a
  | .hub => False
  | .mid _ => False
  | .post b => b = a
  | .arch f => f.val.1 = a ∨ f.val.2 = a
  | .guard c => B.cross c a
  | .link f => f.val.2 = a

private theorem touch {B : Board k P L} {a : L} {x : B.Node}
    (h : Near B.graph x (.ln a)) : Touch B a x := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · cases h with
    | inc v i => exact ⟨i, rfl⟩
    | postLine => exact rfl
    | archL f => exact Or.inl rfl
    | archR f => exact Or.inr rfl
    | direct h => exact Or.inr h
    | cover _ h => exact h
    | linkLine f => exact rfl
  · cases h with
    | direct h => exact Or.inr (B.flip h)

/-- The closed neighbourhood of a point. -/
private def Meets (B : Board k P L) (w : P) : B.Node → Prop
  | .pt u => u = w
  | .ln a => ∃ j, B.line w j = a
  | .mid e => e.val.1 = w ∨ e.val.2.2 = w
  | _ => False

private theorem meets {B : Board k P L} {w : P} {x : B.Node}
    (h : Near B.graph x (.pt w)) : Meets B w x := by
  rcases h with rfl | h | h
  · exact rfl
  · cases h with
    | roadL e => exact Or.inl rfl
    | roadR e => exact Or.inr rfl
  · cases h with
    | inc v i => exact ⟨i, rfl⟩

private theorem hues {B : Board k P L} {v w : P} {i j : Fin k}
    (h : B.line v i = B.line w j) : i = j := by
  rw [← B.hue v i, h, B.hue]

private theorem level {B : Board k P L} {v : P} {i j : Fin k}
    (h : B.cross (B.line v i) (B.line v j)) : False :=
  B.opposite h (B.parallel v i j)

private theorem shared {B : Board k P L} {v : P} {i j : Fin k} {c : L}
    (hi : B.cross c (B.line v i)) (hj : B.cross c (B.line v j)) : i = j := by
  rw [← B.hue v i, ← B.aligned hi, B.aligned hj, B.hue]

variable [Fintype P] {B : Board k P L}

theorem Frame.disjoint (D : B.Frame) (v : P) (i j : Fin k) (x : B.Node)
    (hi : B.Zone v i x) (hj : B.Zone v j x) : i = j := by
  rcases hi with ⟨hx, hi⟩ | rfl
  · rcases hj with ⟨_, hj⟩ | rfl
    · have ha := touch hi
      have hb := touch hj
      cases x with
      | pt u =>
        obtain ⟨p, hp⟩ := ha
        obtain ⟨q, hq⟩ := hb
        obtain rfl := hues hp
        obtain rfl := hues hq
        by_contra hn
        exact hx (congrArg Node.pt (D.separate v u p q hn hp.symm hq.symm).symm)
      | ln c =>
        rcases ha with rfl | ha
        · rcases hb with hb | hb
          · exact hues hb
          · exact (level hb).elim
        · rcases hb with rfl | hb
          · exact (level ha).elim
          · exact shared ha hb
      | hub => exact ha.elim
      | mid e => exact ha.elim
      | post c => exact hues ((show c = _ from ha).symm.trans hb)
      | arch f =>
        have hs := f.property.1
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact hues (ha.symm.trans hb)
        · exact (hs (by rw [ha, hb]; exact B.parallel v i j)).elim
        · exact (hs (by rw [ha, hb]; exact B.parallel v j i)).elim
        · exact hues (ha.symm.trans hb)
      | guard c => exact shared ha hb
      | link f => exact hues ((show f.val.2 = _ from ha).symm.trans hb)
    · exact (level (touch hi)).elim
  · rcases hj with ⟨_, hj⟩ | hj
    · exact (level (touch hj)).elim
    · exact hues (Node.guard.inj hj)

theorem Frame.exits (D : B.Frame) (v : P) (i : Fin k) :
    ∃ F : Finset B.Node, 2*k ≤ F.card ∧ F ⊆ univ.image (@Node.pt k P L B) ∧
      (∀ w ∈ F, Near B.graph (.ln (B.line v i)) w) ∧
      (∀ x, x ≠ .ln (B.line v i) → ∀ w ∈ F, ∀ z ∈ F,
        Near B.graph x w → Near B.graph x z → w = z) := by
  obtain ⟨R, hc, hR⟩ := D.rows v i
  refine ⟨R.image (@Node.pt k P L B), ?_, image_subset_image (subset_univ R), ?_, ?_⟩
  · rw [card_image_of_injective R (fun _ _ h => Node.pt.inj h), hc]
  · intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    rw [← (hR u).mp hu]
    exact (Edge.inc u i).back
  · intro x hx w hw z hz hxw hxz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    have hu := (hR u).mp hu
    have ht := (hR t).mp ht
    have ha := meets hxw
    have hb := meets hxz
    refine congrArg Node.pt ?_
    cases x with
    | pt y => exact (show y = u from ha).symm.trans hb
    | ln c =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      obtain rfl := hues (hp.trans hq.symm)
      have hn : i ≠ p := by
        rintro rfl
        exact hx (congrArg Node.ln (hp.symm.trans hu))
      exact D.separate u t i p hn (hu.trans ht.symm) (hp.trans hq.symm)
    | mid e =>
      have hs := B.opposite (B.direct e.property)
      rw [B.parallel e.val.1 _ i, B.parallel e.val.2.2 _ i] at hs
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact ha.symm.trans hb
      · exact (hs (by rw [ha, hb, hu, ht])).elim
      · exact (hs (by rw [ha, hb, hu, ht])).elim
      · exact ha.symm.trans hb
    | hub => exact ha.elim
    | post c => exact ha.elim
    | arch f => exact ha.elim
    | guard c => exact ha.elim
    | link f => exact ha.elim

theorem Frame.start (D : B.Frame) (hk : 2 ≤ k) (x : B.Node) :
    ∃ F : Finset B.Node, F.card ≤ 2*k ∧
      ∀ v ∈ univ.image (@Node.pt k P L B), Near B.graph x v → v ∈ F := by
  suffices h : ∃ F : Finset P, F.card ≤ 2*k ∧ ∀ w, Meets B w x → w ∈ F by
    obtain ⟨F, hc, hF⟩ := h
    refine ⟨F.image (@Node.pt k P L B), card_image_le.trans hc, ?_⟩
    intro v hv hx
    obtain ⟨w, _, rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ (hF w (meets hx))
  cases x with
  | pt u =>
    refine ⟨{u}, by rw [card_singleton]; omega, fun w hw => ?_⟩
    exact mem_singleton.mpr (show u = w from hw).symm
  | ln a =>
    by_cases h : ∃ u j, B.line u j = a
    · obtain ⟨u, j, rfl⟩ := h
      obtain ⟨F, hc, hF⟩ := D.rows u j
      refine ⟨F, hc.le, fun w hw => ?_⟩
      obtain ⟨p, hp⟩ := hw
      obtain rfl := hues hp
      exact (hF w).mpr hp
    · exact ⟨∅, by simp, fun w hw => (h ⟨w, hw⟩).elim⟩
  | mid e =>
    refine ⟨{e.val.1, e.val.2.2}, card_le_two.trans (by omega), fun w hw => ?_⟩
    rcases hw with rfl | rfl <;> simp
  | hub => exact ⟨∅, by simp, fun _ hw => hw.elim⟩
  | post c => exact ⟨∅, by simp, fun _ hw => hw.elim⟩
  | arch f => exact ⟨∅, by simp, fun _ hw => hw.elim⟩
  | guard c => exact ⟨∅, by simp, fun _ hw => hw.elim⟩
  | link f => exact ⟨∅, by simp, fun _ hw => hw.elim⟩

end Backup.Board

#print axioms Backup.Board.Frame.disjoint
#print axioms Backup.Board.Frame.exits
#print axioms Backup.Board.Frame.start
