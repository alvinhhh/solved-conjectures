import TightStubs

/-! Local restrictions for a tight realization of a graph with no four-cycle.
A closed square may have a repeated diagonal, so triangles are allowed. -/

namespace TightCayley.Pattern

variable {V D H : Type} (P : Pattern V D)

def SquareFree : Prop :=
  ∀ {x y z w : V} {s t a b : D},
    P.arc x s y → P.arc x t z → P.arc y a w → P.arc z b w → x = w ∨ y = z

open scoped Classical

theorem paired (A : Finset D)
    (h : ∀ s ∈ A, P.rev s ≠ s ∧ P.rev s ∈ A) : A.card % 2 = 0 := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A = ∅
    · simp [ha]
    obtain ⟨s,hs⟩ := Finset.nonempty_iff_ne_empty.mpr ha
    obtain ⟨hn,hr⟩ := h s hs
    have hm : P.rev s ∈ A.erase s := Finset.mem_erase.mpr ⟨hn,hr⟩
    have sub : (A.erase s).erase (P.rev s) ⊂ A := by
      refine ⟨fun _ ht => (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2, ?_⟩
      intro e
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (e hs)).2).1 rfl
    have hj := ih _ sub (by
      intro t ht
      obtain ⟨htr,ht'⟩ := Finset.mem_erase.mp ht
      obtain ⟨hts,htA⟩ := Finset.mem_erase.mp ht'
      refine ⟨(h t htA).1, Finset.mem_erase.mpr ⟨fun e => hts (P.flip.injective e), ?_⟩⟩
      exact Finset.mem_erase.mpr
        ⟨fun e => htr ((P.flip t).symm.trans (congrArg P.rev e)), (h t htA).2⟩)
    have hp := Finset.card_pos.mpr ⟨_, hm⟩
    rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem hs] at hj
    rw [Finset.card_erase_of_mem hs] at hp
    omega

theorem two_choices (A : Finset D) (s : D)
    (ha : ∀ t ∈ A, t = s ∨ t = P.rev s) :
    A.card ≤ 2 ∧ (A.card = 2 → P.rev s ≠ s ∧ P.rev s ∈ A ∧ s ∈ A) := by
  classical
  have sub : A ⊆ {s,P.rev s} := by
    intro t ht
    simpa only [Finset.mem_insert, Finset.mem_singleton] using ha t ht
  have b : ({s,P.rev s} : Finset D).card ≤ 2 := Finset.card_le_two
  refine ⟨(Finset.card_le_card sub).trans b, fun h => ?_⟩
  have he := Finset.eq_of_subset_of_card_le sub (b.trans h.ge)
  rw [he] at h ⊢
  refine ⟨fun e => ?_, by simp, by simp⟩
  simp [e] at h

variable {P} [AddCommGroup H] (L : P.Layout H)

include L in
theorem Layout.edge_choices (hf : P.SquareFree) {x y : V} {s t : D}
    (h : P.arc x s y) (hx : P.Used x t) (hy : P.Used y t) :
    t = s ∨ t = P.rev s := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  have hb : P.arc z s w := by
    rw [L.exact_arc, (L.exact_arc _ _ _).mp hw,
      (L.exact_arc _ _ _).mp h, (L.exact_arc _ _ _).mp hz, add_right_comm]
  rcases hf h hz hw hb with rfl | rfl
  · exact Or.inr (P.unique hw (P.reverse h))
  · exact Or.inl (P.unique hz h)

variable [Fintype D] {k : ℕ}

/-- At a neighbor of a hole, every missing direction is parallel to
the step from that hole. We use a common translate of two neighbors. -/
theorem Layout.hole_choices (hf : P.SquareFree) (hw : L.Boundary)
    (hr : P.Regular k) (hd : Fintype.card D < 2*k)
    {w : H} (hn : ¬∃ v, L.pos v = w) {s t : D} {x : V}
    (hx : L.pos x = w + L.dir s) (ht : ¬ P.Used x t) :
    t = s ∨ t = P.rev s := by
  obtain ⟨y,hy⟩ := hw _ hn t
  obtain ⟨u,hxu,hyu⟩ := common_direction hr hd x y
  obtain ⟨z,hz⟩ := hw _ hn u
  obtain ⟨a,ha⟩ := (L.used_iff _ _).mp hxu
  obtain ⟨b,hb⟩ := (L.used_iff _ _).mp hyu
  have hza : P.arc z s a := by rw [L.exact_arc,ha,hx,hz,add_right_comm]
  have hzb : P.arc z t b := by rw [L.exact_arc,hb,hy,hz,add_right_comm]
  have hat : P.Used a t := by
    obtain ⟨c,hc⟩ := hw _ (mt (L.used_iff x t).mpr ht) u
    exact ⟨c, by rw [L.exact_arc, hc, ha, add_right_comm]⟩
  exact L.edge_choices hf hza ⟨b,hzb⟩ hat

theorem Layout.overlap_bound [Nonempty V] (hf : P.SquareFree) (hw : L.Boundary)
    (hr : P.Regular k) (hk : 0 < k) :
    2*k ≤ Fintype.card D + 2 ∧ (2*k = Fintype.card D + 2 → k % 2 = 0) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  have localBound (s : D) (hs : s ∈ P.directions x) :
      2*k ≤ Fintype.card D + 2 ∧
      (2*k = Fintype.card D + 2 → P.rev s ≠ s ∧ P.rev s ∈ P.directions x) := by
    obtain ⟨y,hy⟩ := (P.mem_directions _ _).mp hs
    have e := L.edge_count hw hr hy
    have b := P.two_choices (P.directions x ∩ P.directions y) s (by
      intro t ht
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp ht
      exact L.edge_choices hf hy ((P.mem_directions _ _).mp ha)
        ((P.mem_directions _ _).mp hb))
    refine ⟨by have := b.1; omega, fun h => ?_⟩
    obtain ⟨hn,hp,_⟩ := b.2 (by omega)
    exact ⟨hn,(Finset.mem_inter.mp hp).1⟩
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < (P.directions x).card by rw [hr x]; exact hk)
  refine ⟨(localBound s hs).1, fun h => ?_⟩
  rw [← hr x]
  exact P.paired _ (fun t ht => (localBound t ht).2 h)

theorem Layout.defect_bound (hf : P.SquareFree) (hw : L.Boundary)
    (hr : P.Regular k) (hd : Fintype.card D < 2*k)
    {w : H} (hn : ¬∃ v, L.pos v = w) :
    Fintype.card D ≤ k + 2 ∧ (Fintype.card D = k + 2 → Fintype.card D % 2 = 0) := by
  classical
  have localBound (s : D) : Fintype.card D ≤ k + 2 ∧
      (Fintype.card D = k + 2 → P.rev s ≠ s) := by
    obtain ⟨x,hx⟩ := hw _ hn s
    have b := P.two_choices (Finset.univ \ P.directions x) s (by
      intro t ht
      have h := (Finset.mem_sdiff.mp ht).2
      exact L.hole_choices hf hw hr hd hn hx (mt (P.mem_directions _ _).mpr h))
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hr x] at b
    exact ⟨by have := b.1; omega, fun h => (b.2 (by omega)).1⟩
  by_cases h : Nonempty D
  · obtain ⟨s⟩ := h
    refine ⟨(localBound s).1, fun he => ?_⟩
    simpa only [Finset.card_univ] using
      P.paired Finset.univ (fun t _ => ⟨(localBound t).2 he,Finset.mem_univ _⟩)
  · have : Fintype.card D = 0 := Nat.eq_zero_of_not_pos (mt Fintype.card_pos_iff.mp h)
    omega

theorem Layout.strict_pairs [Nonempty V] (hf : P.SquareFree) (hw : L.Boundary)
    (hr : P.Regular k) (hl : k < Fintype.card D) (hd : Fintype.card D < 2*k) :
    (k = 2 ∧ Fintype.card D = 3) ∨ (k = 4 ∧ Fintype.card D = 6) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  have hole : ∃ w : H, ¬∃ y : V, L.pos y = w := by
    by_contra bad
    have hall (w : H) : ∃ y, L.pos y = w := by
      by_contra hn
      exact bad ⟨w,hn⟩
    have h : P.directions x = Finset.univ := by
      ext t
      rw [P.mem_directions, L.used_iff]
      exact iff_of_true (hall _) (Finset.mem_univ t)
    have := hr x
    rw [h,Finset.card_univ] at this
    omega
  obtain ⟨w,hw'⟩ := hole
  obtain ⟨a,b⟩ := L.overlap_bound hf hw hr (by omega)
  obtain ⟨c,e⟩ := L.defect_bound hf hw hr hd hw'
  omega

end TightCayley.Pattern
