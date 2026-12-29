import CubeDirac
import CubeSaturation
import CubeFaceSize

namespace CubeLayer

open Finset
open scoped Classical

variable {n r : ℕ} {C : Type} {E : Edges n C} {R : LayerMarks n C}

private theorem no_loop (h : Cover r E) (c : C) (x : Vertex n) : ¬E c x x := by
  intro e
  have hlt := (h.edges x x).mp ⟨c, e⟩
  rw [hamming_self] at hlt
  exact Nat.not_lt_zero _ hlt

/-- Select one adjacent pair per color on each side of each layer. -/
private theorem select_centers (h : Cover r E)
    (hex : ∀ i b c, ∃ x : Vertex n, x i = b ∧ Owns E i c x) :
    ∃ R : LayerMarks n C, Chosen E R := by
  have centers (i : Fin n) (b : Bool) (c : C) :=
    layer_centers (h.symm c) (no_loop h c) (h.co c) i b (by
      obtain ⟨x, hx, e⟩ := hex i b c
      exact ⟨x, antipode x i, hx, (partner_fixed x i none).trans hx, e⟩)
  let u (i : Fin n) (b : Bool) (c : C) := (centers i b c).choose
  let v (i : Fin n) (b : Bool) (c : C) := (centers i b c).choose_spec.choose
  refine ⟨fun i c x => x = u i (x i) c ∨ x = v i (x i) c, ?_⟩
  intro i b c
  obtain ⟨hu, hv, e, hcu, hcv⟩ := (centers i b c).choose_spec.choose_spec
  refine ⟨u i b c, v i b c, hu, hv, e, hcu, hcv, ?_⟩
  intro y hy
  simp only [hy]

private theorem color_size (h : Cover r E) (hc : Chosen E R)
    (i : Fin n) (b : Bool) (c : C) :
    ((OnLayer i b).filter (R i c)).card = 2 := by
  obtain ⟨u, v, hu, hv, e, _, _, hm⟩ := hc i b c
  have huv : u ≠ v := by
    rintro rfl
    exact no_loop h c _ e
  have pair : (OnLayer i b).filter (R i c) = {u, v} := by
    ext x
    simp only [OnLayer, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · exact fun hx => (hm x hx.1).mp hx.2
    · rintro (rfl | rfl)
      · exact ⟨hu, (hm _ hu).mpr (Or.inl rfl)⟩
      · exact ⟨hv, (hm _ hv).mpr (Or.inr rfl)⟩
  rw [pair, card_pair huv]

/-- The selected colors are disjoint by ownership, so their pairs fill half a layer. -/
theorem choose_marks {E : Edges n (Fin (2^r))} (hn : n = r+3) (h : Cover r E)
    (hex : ∀ i b c, ∃ x : Vertex n, x i = b ∧ Owns E i c x)
    (hu : ∀ i x c d, Owns E i c x → Owns E i d x → c = d)
    (ho : ∀ i x c, Center (E c) i x → Owns E i c x)
    (he : ∀ (i j : Fin n) (x : Vertex n) c, i ≠ j → Center (E c) i x → E c x (mate x i j)) :
    ∃ R : LayerMarks n (Fin (2^r)), Chosen E R ∧ Forces E R ∧
      (∀ i x c d, R i c x → R i d (antipode x i) → c = d) ∧
      (∀ i b, 2 * ((OnLayer i b).filter (fun x => i ∈ marked R x)).card = (OnLayer i b).card) := by
  obtain ⟨R, hc⟩ := select_centers h hex
  have center : ∀ i x c, R i c x → Center (E c) i x := by
    intro i x c hx
    obtain ⟨u, v, _, _, _, hcu, hcv, hm⟩ := hc i (x i) c
    rcases (hm x rfl).mp hx with eq | eq
    · exact eq.symm ▸ hcu
    · exact eq.symm ▸ hcv
  have owns : ∀ i x c, R i c x → Owns E i c x :=
    fun i x c hx => ho i x c (center i x c hx)
  refine ⟨R, hc, fun x i j c hij hx => he i j x c hij (center i x c hx), ?_, ?_⟩
  · intro i x c d hx hy
    apply hu i x c d (owns i x c hx)
    have hd := owns i (antipode x i) d hy
    unfold Owns at hd
    rw [show antipode (antipode x i) i = x from partner_involution x i none] at hd
    exact h.symm d _ _ hd
  · intro i b
    have count := disjoint_size (OnLayer i b) (R i) 2
      (fun x _ c d hx hy => hu i x c d (owns i x c hx) (owns i x d hy))
      (color_size h hc i b)
    have union : (OnLayer i b).filter (fun x => i ∈ marked R x) =
        (OnLayer i b).filter (fun x => ∃ c, R i c x) := by
      ext x
      simp only [mem_filter, mem_marked]
    rw [union, count, Fintype.card_fin, layer_size hn, ← Nat.mul_assoc]

end CubeLayer
