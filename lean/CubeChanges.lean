import CubeLong

namespace CubeLayer

variable {n r : ℕ} {C : Type} {E : Edges n C} {R : LayerMarks n C}
  {i : Fin n} {b : Bool} {x : Vertex n}

private theorem other_endpoint (h : Cover r E) (hc : Chosen E R) {c : C}
    (hx : x i = b) (hm : R i c x) :
    ∃ y : Vertex n, y i = b ∧ E c x y ∧
      ∀ z : Vertex n, z i = b → (R i c z ↔ z = x ∨ z = y) := by
  obtain ⟨u, v, hu, hv, he, _, _, hp⟩ := hc i b c
  rcases (hp x hx).mp hm with rfl | rfl
  · exact ⟨v, hv, he, hp⟩
  · exact ⟨u, hu, h.symm c _ _ he, fun z hz => (hp z hz).trans or_comm⟩

/-- Every marked mate must be the other chosen endpoint of the same color. -/
private theorem unique_marked_mate (hr : 2 ≤ r) (hn : n = r + 3) (h : Cover r E)
    (hc : Chosen E R) (hu : EdgeUnique E) (hf : Forces E R) (hs : SingleLayer R i b)
    (hx : x i = b) (hm : i ∈ marked R x) :
    ∃! k, k ≠ i ∧ i ∈ marked R (mate x i k) := by
  obtain ⟨c, hcx⟩ := mem_marked.mp hm
  obtain ⟨y, hy, he, hp⟩ := other_endpoint h hc hx hcx
  have hmy : i ∈ marked R y := mem_marked.mpr ⟨c, (hp y hy).mpr (Or.inr rfl)⟩
  rcases long_edge hn (hy.trans hx.symm) ((h.edges x y).mp ⟨c, he⟩) with ha | ⟨k, hk, hyk⟩
  · rw [ha] at hmy
    exact ((hs x hx).mp hmy hm).elim
  refine ⟨k, ⟨hk, hyk ▸ hmy⟩, ?_⟩
  rintro j ⟨hj, hmj⟩
  obtain ⟨d, hd⟩ := mem_marked.mp hmj
  have ed := hf _ i j d hj.symm hd
  rw [show mate (mate x i j) i j = x from partner_involution x i (some j)] at ed
  have ec := hf x i j c hj.symm hcx
  have hcd := hu x i j c d hj.symm ec (h.symm d _ _ ed)
  subst d
  have hi : mate x i j i = b := (partner_fixed x i (some j)).trans hx
  rcases (hp _ hi).mp hd with eq | eq
  · have hfar : 2 < hamming x (mate x i j) := lt_of_le_of_lt hr ((h.edges x _).mp ⟨c, ec⟩)
    rw [eq, hamming_self] at hfar
    omega
  · by_contra hjk
    have hdist := hamming_mates x hj.symm hk.symm hjk
    rw [eq, hyk, hamming_self] at hdist
    omega

private theorem mate_flip (x : Vertex n) {k : Fin n} (hk : k ≠ i) :
    mate x i k = antipode (flip x k) i ∧ mate (antipode x i) i k = flip x k := by
  constructor <;> funext a
  all_goals
    by_cases ha : a = i
    · subst a
      simp [mate, antipode, flip, hk.symm]
    by_cases h : a = k
    · subst a
      simp [mate, antipode, flip, hk]
    simp [mate, antipode, flip, ha, h]

/-- In a single layer exactly one coordinate flip changes the mark at each vertex. -/
theorem single_change (hr : 2 ≤ r) (hn : n = r + 3) (h : Cover r E) (hc : Chosen E R)
    (hu : EdgeUnique E) (hf : Forces E R) {i : Fin n} {b : Bool} (hs : SingleLayer R i b) :
    OneChange R i b := by
  intro x hx
  by_cases hm : i ∈ marked R x
  · have change_iff (j : Fin n) (hj : j ≠ i) :
        i ∈ marked R (mate x i j) ↔ i ∉ marked R (flip x j) := by
      rw [(mate_flip x hj).1]
      exact hs _ ((flip_other x hj.symm).trans hx)
    obtain ⟨k, ⟨hk, hmk⟩, uniq⟩ := unique_marked_mate hr hn h hc hu hf hs hx hm
    simp only [hm, not_true, iff_false]
    exact ⟨k, ⟨hk, (change_iff k hk).mp hmk⟩,
      fun j hj => uniq j ⟨hj.1, (change_iff j hj.1).mpr hj.2⟩⟩
  · -- The antipode is marked, and its mates are the flips of x.
    have ha : antipode x i i = b := (partner_fixed x i none).trans hx
    obtain ⟨k, ⟨hk, hmk⟩, uniq⟩ :=
      unique_marked_mate hr hn h hc hu hf hs ha ((hs x hx).mpr hm)
    simp only [hm, not_false_eq_true, iff_true]
    rw [(mate_flip x hk).2] at hmk
    refine ⟨k, ⟨hk, hmk⟩, fun j hj => uniq j ⟨hj.1, ?_⟩⟩
    rw [(mate_flip x hj.1).2]
    exact hj.2

end CubeLayer
