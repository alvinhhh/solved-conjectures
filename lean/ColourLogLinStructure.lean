import ColourLogStructure
import ColourLogLinMargin
import ColourLogCost

/-! Lemma C: configurations of small weight are reducible. The proof follows `MinCE.no_support`,
with `margin_linear` in place of `margin`. -/
namespace ColourFormal
open Classical
variable {V C : Type*} {G : SimpleGraph V} {L : V → Finset C} {W : Finset V} {k : ℕ}

/-- **Lemma C**: a minimal counterexample has no support subgraph of small weight, of any radius.
All attachments are restored in a single application of the extension lemma. -/
theorem MinCE.no_light (hM : MinCE G L k W) (hk : 16000 ≤ k) {ρ : ℕ}
    {S : Finset V} {r : V} (hS : Support G W S r ρ)
    (hwt : 1122 * ∑ v ∈ S, wgt G W v ≤ k) : False := by
  have hloc := hM.local hk
  have hSW : S ⊆ W := hS.sub.trans core_sub
  let nS : V → Prop := fun v => ∃ s ∈ S, G.Adj v s
  let isZ : V → Prop := fun v => VWeak G W v ∧ nS v
  let isF : V → Prop := fun v => dg G W v = 3 ∧ ∃ z, isZ z ∧ G.Adj v z
  let isP : V → Prop := fun v => Weak G W v ∧ nS v
  let isR : V → Prop := fun v => Weak G W v ∧ ¬ nS v ∧ ∃ u, isP u ∧ G.Adj v u
  set A := W.filter (fun v => isZ v ∨ isF v ∨ isP v ∨ isR v) with hA
  have hAW : A ⊆ W := Finset.filter_subset _ _
  have memA : ∀ v ∈ A, isZ v ∨ isF v ∨ isP v ∨ isR v := fun v hv => (Finset.mem_filter.mp hv).2
  have hFW : ∀ v, isF v → ¬ Weak G W v := by
    rintro v ⟨h3, z, hz, hvz⟩ hw
    exact hloc.star z hz.1 v (mem_nb.mpr ⟨hw.1, hvz.symm⟩) hw
  have hSA : ∀ v ∈ S, v ∉ A := by
    intro v hv hvA
    have h1 := hS.sub hv
    have h2 := core_not_weak h1
    have h3 := (Finset.mem_filter.mp h1).2.1
    rcases memA v hvA with h | h | h | h
    · exact h2.2 h.1
    · have := h.1; omega
    · exact h2.1 h.1
    · exact h2.1 h.1
  set W' := W \ A with hW'
  have hW'W : W' ⊆ W := Finset.sdiff_subset
  have hSW' : S ⊆ W' := fun v hv => Finset.mem_sdiff.mpr ⟨hSW hv, hSA v hv⟩
  set H := S ∪ W'.filter (fun v => dg G W v = 3 ∧ nS v) with hH
  have hSH : S ⊆ H := Finset.subset_union_left
  have hHW' : H ⊆ W' := Finset.union_subset hSW' (Finset.filter_subset _ _)
  have hrH : r ∈ H := hSH hS.mem
  -- vertices of `W'` adjacent to `S` are neither weak nor very weak
  have hnot : ∀ u ∈ W', nS u → ¬ Weak G W u ∧ ¬ VWeak G W u := by
    intro u hu hn
    have h1 := Finset.mem_sdiff.mp hu
    constructor
    · intro hw; exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, Or.inr (Or.inr (Or.inl ⟨hw, hn⟩))⟩)
    · intro hw; exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, Or.inl ⟨hw, hn⟩⟩)
  have hdS : ∀ v ∈ S, dg G W' v ≤ dred G W v ∧ dg G (W' \ H) v + dg G S v ≤ dQ G W v := by
    intro v hv
    constructor
    · refine Finset.card_le_card fun u hu => ?_
      rw [mem_nb] at hu
      exact Finset.mem_filter.mpr ⟨mem_nb.mpr ⟨hW'W hu.1, hu.2⟩, hnot u hu.1 ⟨v, hv, hu.2.symm⟩⟩
    · unfold dQ dg
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun u hu => ?_
        rcases Finset.mem_union.mp hu with hu | hu
        · rw [mem_nb, Finset.mem_sdiff] at hu
          have hn : nS u := ⟨v, hv, hu.2.symm⟩
          have h1 := hW'W hu.1.1
          have h2 := hloc.minDeg u h1
          have h3 : dg G W u ≠ 3 := fun h3 => hu.1.2
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu.1.1, h3, hn⟩))
          exact mem_nb.mpr ⟨Finset.mem_filter.mpr ⟨h1, by omega, (hnot u hu.1.1 hn).2⟩, hu.2⟩
        · rw [mem_nb] at hu
          exact mem_nb.mpr ⟨hS.sub hu.1, hu.2⟩
      · rw [Finset.disjoint_left]
        intro u hu hu'
        rw [mem_nb, Finset.mem_sdiff] at hu
        exact hu.1.2 (hSH (mem_nb.mp hu').1)
  have hcardH : H.card ≤ ∑ v ∈ S, wgt G W v := by
    have c1 : W'.filter (fun v => dg G W v = 3 ∧ nS v) ⊆
        S.biUnion (fun s => (nb G W' s).filter (fun u => dg G W u = 3)) := by
      intro u hu
      obtain ⟨h1, h2, s, hs, hus⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨mem_nb.mpr ⟨h1, hus.symm⟩, h2⟩⟩
    have c2 : ∀ s ∈ S, ((nb G W' s).filter (fun u => dg G W u = 3)).card + dQ G W s ≤
        dred G W s := by
      intro s hs
      unfold dQ dg dred
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card fun u hu => ?_
        rcases Finset.mem_union.mp hu with hu | hu
        · obtain ⟨h1, _⟩ := Finset.mem_filter.mp hu
          rw [mem_nb] at h1
          exact Finset.mem_filter.mpr ⟨mem_nb.mpr ⟨hW'W h1.1, h1.2⟩,
            hnot u h1.1 ⟨s, hs, h1.2.symm⟩⟩
        · rw [mem_nb] at hu
          exact Finset.mem_filter.mpr ⟨mem_nb.mpr ⟨core_sub hu.1, hu.2⟩, core_not_weak hu.1⟩
      · rw [Finset.disjoint_left]
        intro u hu hu'
        have h1 := (Finset.mem_filter.mp hu).2
        have h2 := (Finset.mem_filter.mp (mem_nb.mp hu').1).2.1
        change dg G W u = 3 at h1
        omega
    have c3 := Finset.card_union_le S (W'.filter (fun v => dg G W v = 3 ∧ nS v))
    rw [← hH] at c3
    have c4 := (Finset.card_le_card c1).trans Finset.card_biUnion_le
    have c5 : ∑ s ∈ S, (1 + ((nb G W' s).filter (fun u => dg G W u = 3)).card) ≤
        ∑ s ∈ S, wgt G W s := Finset.sum_le_sum fun s hs => by
      have := c2 s hs; unfold wgt; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at c5
    omega
  apply hM.bad
  intro α β hα hβ
  have hss : W' \ H ⊂ W :=
    lt_of_lt_of_le (Finset.sdiff_ssubset hHW' ⟨r, hrH⟩) hW'W
  obtain ⟨l₀, b1, b2, b3⟩ := hM.min _ hss α β (hα.mono hss.1) (hβ.mono hss.1)
  obtain ⟨l₁, d1, d2, d3, d4⟩ := margin_linear (r := r) (h := ρ + 1) hHW'
    (fun v hv => hM.list v (hW'W hv)) hrH
    (by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨i, hi, hw⟩ := hS.conn v h
        exact ⟨i, by omega, hw.mono hSH⟩
      · obtain ⟨s, hs, hvs⟩ := (Finset.mem_filter.mp h).2.2
        obtain ⟨i, hi, hw⟩ := hS.conn s hs
        exact ⟨i + 1, by omega, .step (hw.mono hSH) hv hvs.symm⟩)
    (by
      intro v hv
      by_cases h : v ∈ S
      · have h1 := hdS v h; have h2 := hS.low v h; have h3 := hS.deg v h; omega
      · have h1 := (Finset.mem_filter.mp ((Finset.mem_union.mp hv).resolve_left h)).2
        obtain ⟨h1, s, hs, hvs⟩ := h1
        have h2 := dg_sdiff G hHW' v
        have h3 := dg_mono G hW'W v
        have h4 : ({s} : Finset V).card ≤ dg G H v := card_le_dg (by simp [hSH hs, hvs])
        simp at h4; omega)
    (by have h1 := hdS r hS.mem; have h2 := hS.low r hS.mem; have h3 := hS.root; omega)
    ((Nat.mul_le_mul_left _ hcardH).trans hwt) (hα.mono hW'W) (hβ.mono hW'W) b1 b2 (fun v _ => b3 v)
  have hcnt : ∀ v, cnt v l₁ ≤ k := by
    intro v
    by_cases hv : v ∈ H
    · have := d4 v hv; omega
    · rw [d3 v hv]; exact b3 v
  -- parents
  have hpar : ∀ v, ∃ w, (isF v → isZ w ∧ G.Adj v w) ∧ (isR v → isP w ∧ G.Adj v w) := by
    intro v
    by_cases h1 : isF v
    · obtain ⟨_, z, hz⟩ := id h1
      exact ⟨z, fun _ => hz, fun h2 => absurd h2.1 (hFW v h1)⟩
    · by_cases h2 : isR v
      · obtain ⟨_, _, z, hz⟩ := id h2
        exact ⟨z, fun h => absurd h h1, fun _ => hz⟩
      · exact ⟨v, fun h => absurd h h1, fun h => absurd h h2⟩
  choose par hp1 hp2 using hpar
  have hZA : ∀ z, isZ z → z ∈ A := fun z hz => Finset.mem_filter.mpr ⟨hz.1.1, Or.inl hz⟩
  have hPA : ∀ z, isP z → z ∈ A := fun z hz =>
    Finset.mem_filter.mpr ⟨hz.1.1, Or.inr (Or.inr (Or.inl hz))⟩
  let p : V → ℕ := fun v => if isF v ∨ isR v then 4 else 0
  let m : V → ℕ := fun v => if isF v ∨ isR v then max (dg G W' v) 1 * k else dg G W' v * k - 30
  have hp0 : ∀ v, 0 < p v → isF v ∨ isR v := by
    intro v h; by_contra h1; simp [p, h1] at h
  have hdeg : ∀ v ∈ A, dg G W v ≤ 4 ∧ dg G W' v + dg G A v = dg G W v := by
    intro v hv
    refine ⟨?_, dg_sdiff G hAW v⟩
    rcases memA v hv with h | h | h | h
    · exact h.1.2.1.le
    · have := h.1; omega
    · have := h.1.2.1; omega
    · have := h.1.2.1; omega
  obtain ⟨l, e1, e2, e3, e4⟩ := extend_to hAW hM.list p m par (fun v hv => (hdeg v hv).1)
    (by
      intro v _ hpv
      rcases hp0 v hpv with h | h
      · exact ⟨hZA _ (hp1 v h).1, (hp1 v h).2⟩
      · exact ⟨hPA _ (hp2 v h).1, (hp2 v h).2⟩) hα hβ d1 d2
    (by
      intro v hv
      by_cases h : isF v ∨ isR v
      · simp only [m, h, ite_true]
        exact (sum_events fun u _ => hcnt u).trans
          (Nat.mul_le_mul_right _ (le_max_left _ _))
      · simp only [m, h, ite_false]
        have hn : nS v := by
          rcases memA v hv with h1 | h1 | h1 | h1
          · exact h1.2
          · exact absurd (Or.inl h1) h
          · exact h1.2
          · exact absurd (Or.inr h1) h
        obtain ⟨s, hs, hvs⟩ := hn
        have := sum_events_gap (G := G) (U := W') (v := v) (s := fun u => cnt u l₁)
          (fun u _ => hcnt u) (hSW' hs) hvs (d4 s (hSH hs))
        change ∑ u ∈ nb G W' v, cnt u l₁ ≤ _
        omega)
    (by
      intro v hv
      by_cases h : isF v ∨ isR v
      · simp only [m, p, h, ite_true]
        have h1 : 1 * k ≤ max (dg G W' v) 1 * k := Nat.mul_le_mul_right _ (le_max_right _ _)
        have h2 : (5 - dg G W v + 1) * 4 ≤ 6 * 4 := Nat.mul_le_mul_right _ (by omega)
        omega
      · simp only [p, h, ite_false]; simp)
  refine ⟨l, e1, e2, fun v => ?_⟩
  by_cases hv : v ∈ A
  swap
  · rw [e3 v hv]; exact hcnt v
  obtain ⟨n, f1, f2, -⟩ := e4 v hv
  obtain ⟨g1, g2⟩ := hdeg v hv
  have hy : ∑ u ∈ A.filter (fun u => par u = v), p u ≤ 4 * dg G A v := by
    unfold dg nb
    rw [Finset.sum_filter, Finset.card_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h1 : par u = v
    · by_cases h2 : isF u ∨ isR u
      · have : G.Adj v u := by
          rcases h2 with h2 | h2
          · have := (hp1 u h2).2; rw [h1] at this; exact this.symm
          · have := (hp2 u h2).2; rw [h1] at this; exact this.symm
        simp [this, h1, p, h2]
      · simp [p, h2]
    · simp [h1]
  have hy0 : isF v ∨ isR v → ∑ u ∈ A.filter (fun u => par u = v), p u = 0 := by
    intro h
    refine Finset.sum_eq_zero fun u hu => ?_
    have h1 := (Finset.mem_filter.mp hu).2
    by_contra h2
    rcases hp0 u (Nat.pos_of_ne_zero h2) with h3 | h3
    · have h4 := (hp1 u h3).1
      rw [h1] at h4
      have h5 := h4.1.2.1
      rcases h with h | h
      · have := h.1; omega
      · have := h.1.2.1; omega
    · have h4 := (hp2 u h3).1
      rw [h1] at h4
      rcases h with h | h
      · exact hFW v h h4.1
      · exact h.2.1 h4.2
  have hA1 : ∀ w, w ∈ A → G.Adj v w → 1 ≤ dg G A v := by
    intro w hw hvw
    have : ({w} : Finset V).card ≤ dg G A v := card_le_dg (by simp [hw, hvw])
    simpa using this
  by_cases hFR : isF v ∨ isR v
  · have h3 : dg G W v = 3 := by
      rcases hFR with h | h
      · exact h.1
      · exact h.1.2.1
    have hA2 : 1 ≤ dg G A v := by
      rcases hFR with h | h
      · exact hA1 _ (hZA _ (hp1 v h).1) (hp1 v h).2
      · exact hA1 _ (hPA _ (hp2 v h).1) (hp2 v h).2
    rw [hy0 hFR] at f1 f2
    simp only [m, p, hFR, ite_true, h3] at f2
    rw [h3] at g2
    have h5 : dg G W' v ≤ 2 := by omega
    generalize dg G W' v = e at *
    interval_cases e <;> simp at f2 <;> omega
  · have hn : nS v := by
      rcases memA v hv with h1 | h1 | h1 | h1
      · exact h1.2
      · exact absurd (Or.inl h1) hFR
      · exact h1.2
      · exact absurd (Or.inr h1) hFR
    obtain ⟨s, hs, hvs⟩ := hn
    have hW1 : ({s} : Finset V).card ≤ dg G W' v := card_le_dg (by simp [hSW' hs, hvs])
    rw [Finset.card_singleton] at hW1
    simp only [m, p, hFR, ite_false] at f2
    generalize ∑ u ∈ A.filter (fun u => par u = v), (if isF u ∨ isR u then 4 else 0) = y at *
    rcases memA v hv with h1 | h1 | h1 | h1
    · have hA3 : (thr G W v).card ≤ dg G A v := card_le_dg fun u hu => by
        obtain ⟨u1, u2, u3⟩ := mem_thr.mp hu
        exact ⟨Finset.mem_filter.mpr ⟨u1, Or.inr (Or.inl ⟨u3, v, h1, u2.symm⟩)⟩, u2⟩
      have h6 : (thr G W v).card = 3 := h1.1.2.2
      have h7 := h1.1.2.1
      rw [h7] at f2 g2
      have h8 : dg G W' v = 1 := by omega
      rw [h8] at f2 g2
      simp at f2; omega
    · exact absurd (Or.inl h1) hFR
    · have h7 := h1.1.2.1
      obtain ⟨u, hu, hu3⟩ := h1.1.2.2
      rw [mem_nb] at hu
      have hwu : Weak G W u := ⟨hu.1, hu3, v, mem_nb.mpr ⟨h1.1.1, hu.2.symm⟩, h7⟩
      have huA : u ∈ A := by
        by_cases hnu : nS u
        · exact hPA u ⟨hwu, hnu⟩
        · exact Finset.mem_filter.mpr
            ⟨hu.1, Or.inr (Or.inr (Or.inr ⟨hwu, hnu, v, h1, hu.2.symm⟩))⟩
      have hA2 := hA1 u huA hu.2
      rw [h7] at f2 g2
      have h5 : dg G W' v ≤ 2 := by omega
      generalize dg G W' v = e at *
      interval_cases e <;> simp at f2 <;> omega
    · exact absurd (Or.inr h1) hFR

end ColourFormal

#print axioms ColourFormal.MinCE.no_light
