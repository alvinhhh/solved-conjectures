import ColourLogMargin
import ColourLogCharge

/-! Sections 2 and 3: structure of a minimal counterexample. -/
namespace ColourFormal
open Classical
variable {V C : Type*} {G : SimpleGraph V} {L : V → Finset C} {W : Finset V} {k : ℕ}

/-- Any two proper colourings of `G[W]` are joined by a sequence with at most `k` moves
per vertex. -/
def Rec (G : SimpleGraph V) (L : V → Finset C) (k : ℕ) (W : Finset V) : Prop :=
  ∀ α β : V → C, Proper G L W α → Proper G L W β →
    ∃ l : List (V × C), Valid G L W α l ∧ (∀ v ∈ W, run α l v = β v) ∧ ∀ v, cnt v l ≤ k

/-- `W` is a minimal counterexample. -/
structure MinCE (G : SimpleGraph V) (L : V → Finset C) (k : ℕ) (W : Finset V) : Prop where
  list : ∀ v ∈ W, 6 ≤ (L v).card
  min : ∀ U ⊂ W, Rec G L k U
  bad : ¬ Rec G L k W

theorem MinCE.no_config (hM : MinCE G L k W) {h : ℕ} (hk : 1000 * 4 ^ h ≤ k) {H : Finset V}
    {r : V} (hHW : H ⊆ W) (hr : r ∈ H) (hH : ∀ v ∈ H, ∃ i ≤ h, Within G H r i v)
    (hd : ∀ v ∈ H, dg G W v ≤ 4 ∧ dg G (W \ H) v + dg G W v ≤ 5)
    (hrs : dg G (W \ H) r + dg G W r < 5) : False := by
  apply hM.bad
  intro α β hα hβ
  have hss : W \ H ⊂ W := Finset.sdiff_ssubset hHW ⟨r, hr⟩
  obtain ⟨l, h1, h2, h3⟩ := hM.min _ hss α β (hα.mono hss.1) (hβ.mono hss.1)
  obtain ⟨l', a1, a2, a3, a4⟩ := margin hHW hM.list hr hH hd hrs hk hα hβ h1 h2 (fun v _ => h3 v)
  refine ⟨l', a1, a2, fun v => ?_⟩
  by_cases hv : v ∈ H
  · have := a4 v hv; omega
  · rw [a3 v hv]; exact h3 v

theorem card_le_dg {H T : Finset V} {v : V} (h : ∀ u ∈ T, u ∈ H ∧ G.Adj v u) :
    T.card ≤ dg G H v :=
  Finset.card_le_card fun u hu => mem_nb.mpr (h u hu)

/-- the 3-neighbours of `v` -/
noncomputable def thr (G : SimpleGraph V) (W : Finset V) (v : V) : Finset V :=
  (nb G W v).filter (fun u => dg G W u = 3)

theorem mem_thr {v u : V} : u ∈ thr G W v ↔ u ∈ W ∧ G.Adj v u ∧ dg G W u = 3 := by
  simp [thr, and_assoc]

theorem ext_three {H : Finset V} (hHW : H ⊆ W) {v u : V} (h3 : dg G W v = 3) (hu : u ∈ H)
    (hvu : G.Adj v u) : dg G W v ≤ 4 ∧ dg G (W \ H) v + dg G W v ≤ 5 := by
  have h1 := dg_sdiff G hHW v
  have h2 : ({u} : Finset V).card ≤ dg G H v := card_le_dg (by simp [hu, hvu])
  simp at h2; omega

theorem ext_star {H : Finset V} (hHW : H ⊆ W) {v : V} (hv : VWeak G W v)
    (hu : thr G W v ⊆ H) : dg G W v ≤ 4 ∧ dg G (W \ H) v + dg G W v ≤ 5 := by
  have h1 := dg_sdiff G hHW v
  have h2 : (thr G W v).card ≤ dg G H v :=
    card_le_dg fun u h => ⟨hu h, (mem_thr.mp h).2.1⟩
  have h3 : (thr G W v).card = 3 := hv.2.2
  have h4 := hv.2.1
  omega

/-- **Lemmas 4 and 5** (the parts that are needed). -/
theorem MinCE.local (hM : MinCE G L k W) (hk : 16000 ≤ k) : Local G W := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    by_contra hd
    have h1 : dg G (W \ {v}) v ≤ dg G W v := dg_mono G Finset.sdiff_subset v
    refine hM.no_config (h := 0) (by omega) (H := {v}) (r := v) (by simpa using hv) (by simp)
      ?_ ?_ (by omega)
    · intro u hu
      rw [Finset.mem_singleton] at hu; subst hu
      exact ⟨0, le_rfl, .root (by simp)⟩
    · intro u hu
      rw [Finset.mem_singleton] at hu; subst hu
      omega
  · intro v hv h3
    by_contra hd
    have h2 : 2 ≤ (thr G W v).card := by unfold thr; unfold t3 at hd; omega
    have hHW : insert v (thr G W v) ⊆ W := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hv
      · exact (mem_thr.mp hu).1
    have hvH : v ∈ insert v (thr G W v) := Finset.mem_insert_self _ _
    refine hM.no_config (h := 1) (by omega) hHW hvH ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact ⟨0, by omega, .root hvH⟩
      · exact ⟨1, le_rfl, .step (.root hvH) hu (mem_thr.mp hu').2.1⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (thr G W u).card)
        exact ext_three hHW h3 (Finset.mem_insert_of_mem hw) (mem_thr.mp hw).2.1
      · exact ext_three hHW (mem_thr.mp hu').2.2 hvH (mem_thr.mp hu').2.1.symm
    · have h4 := dg_sdiff G hHW v
      have h5 : (thr G W v).card ≤ dg G (insert v (thr G W v)) v :=
        card_le_dg fun u h => ⟨Finset.mem_insert_of_mem h, (mem_thr.mp h).2.1⟩
      omega
  · intro v hv r hr hw
    obtain ⟨hrW, hr3, x, hx, hx3⟩ := hw
    rw [mem_nb] at hr hx
    set H := insert v (insert x (thr G W v)) with hH
    have hvH : v ∈ H := by simp [hH]
    have hxH : x ∈ H := by simp [hH]
    have htH : thr G W v ⊆ H := fun u hu => by simp [hH, hu]
    have hrH : r ∈ H := htH (mem_thr.mpr ⟨hrW, hr.2, hr3⟩)
    have hcase : ∀ u ∈ H, u = v ∨ u = x ∨ u ∈ thr G W v := by
      intro u hu; simpa [hH] using hu
    have hHW : H ⊆ W := by
      intro u hu
      rcases hcase u hu with rfl | rfl | hu
      · exact hv.1
      · exact hx.1
      · exact (mem_thr.mp hu).1
    refine hM.no_config (h := 2) (by omega) hHW hrH ?_ ?_ ?_
    · intro u hu
      rcases hcase u hu with rfl | rfl | hu'
      · exact ⟨1, by omega, .step (.root hrH) hvH hr.2.symm⟩
      · exact ⟨1, by omega, .step (.root hrH) hxH hx.2⟩
      · exact ⟨2, le_rfl, .step (.step (.root hrH) hvH hr.2.symm) hu (mem_thr.mp hu').2.1⟩
    · intro u hu
      rcases hcase u hu with rfl | rfl | hu'
      · exact ext_star hHW hv htH
      · exact ext_three hHW hx3 hrH hx.2.symm
      · exact ext_three hHW (mem_thr.mp hu').2.2 hvH (mem_thr.mp hu').2.1.symm
    · have h4 := dg_sdiff G hHW r
      have hvx : v ≠ x := by rintro rfl; have := hv.2.1; omega
      have h5 : ({v, x} : Finset V).card ≤ dg G H r := card_le_dg (by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨hvH, hr.2.symm⟩
        · exact ⟨hxH, hx.2⟩)
      rw [Finset.card_pair hvx] at h5
      omega
  · intro v hv z hz hzw
    rw [mem_nb] at hz
    set H := insert v (insert z (thr G W v ∪ thr G W z)) with hH
    have hvH : v ∈ H := by simp [hH]
    have hzH : z ∈ H := by simp [hH]
    have htv : thr G W v ⊆ H := fun u hu => by simp [hH, hu]
    have htz : thr G W z ⊆ H := fun u hu => by simp [hH, hu]
    have hcase : ∀ u ∈ H, u = v ∨ u = z ∨ u ∈ thr G W v ∨ u ∈ thr G W z := by
      intro u hu; simpa [hH] using hu
    have hHW : H ⊆ W := by
      intro u hu
      rcases hcase u hu with rfl | rfl | hu | hu
      · exact hv.1
      · exact hz.1
      · exact (mem_thr.mp hu).1
      · exact (mem_thr.mp hu).1
    refine hM.no_config (h := 2) (by omega) hHW hvH ?_ ?_ ?_
    · intro u hu
      rcases hcase u hu with rfl | rfl | hu' | hu'
      · exact ⟨0, by omega, .root hvH⟩
      · exact ⟨1, by omega, .step (.root hvH) hzH hz.2⟩
      · exact ⟨1, by omega, .step (.root hvH) hu (mem_thr.mp hu').2.1⟩
      · exact ⟨2, le_rfl, .step (.step (.root hvH) hzH hz.2) hu (mem_thr.mp hu').2.1⟩
    · intro u hu
      rcases hcase u hu with rfl | rfl | hu' | hu'
      · exact ext_star hHW hv htv
      · exact ext_star hHW hzw htz
      · exact ext_three hHW (mem_thr.mp hu').2.2 hvH (mem_thr.mp hu').2.1.symm
      · exact ext_three hHW (mem_thr.mp hu').2.2 hzH (mem_thr.mp hu').2.1.symm
    · have h4 := dg_sdiff G hHW v
      have hzt : z ∉ thr G W v := fun h => by
        have := (mem_thr.mp h).2.2; have := hzw.2.1; omega
      have h5 : (insert z (thr G W v)).card ≤ dg G H v := card_le_dg (by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact ⟨hzH, hz.2⟩
        · exact ⟨htv hu, (mem_thr.mp hu).2.1⟩)
      rw [Finset.card_insert_of_notMem hzt] at h5
      have h6 : (thr G W v).card = 3 := hv.2.2
      have h7 := hv.2.1
      omega

theorem sum_events {U : Finset V} {v : V} {s : V → ℕ} (hs : ∀ u ∈ U, s u ≤ k) :
    ∑ u ∈ nb G U v, s u ≤ dg G U v * k := by
  have := Finset.sum_le_card_nsmul (nb G U v) s k (fun u hu => hs u (mem_nb.mp hu).1)
  simpa [dg] using this

theorem sum_events_gap {U : Finset V} {v x : V} {s : V → ℕ} (hs : ∀ u ∈ U, s u ≤ k)
    (hx : x ∈ U) (hvx : G.Adj v x) (hsx : s x + 30 ≤ k) :
    ∑ u ∈ nb G U v, s u + 30 ≤ dg G U v * k := by
  have hm : x ∈ nb G U v := mem_nb.mpr ⟨hx, hvx⟩
  rw [← Finset.add_sum_erase _ _ hm]
  have h1 : ∑ u ∈ (nb G U v).erase x, s u ≤ _ := Finset.sum_le_card_nsmul ((nb G U v).erase x) s k
    (fun u hu => hs u (mem_nb.mp (Finset.mem_of_mem_erase hu)).1)
  rw [smul_eq_mul] at h1
  have h2 : dg G U v = ((nb G U v).erase x).card + 1 := (Finset.card_erase_add_one hm).symm
  rw [h2, Nat.add_mul]; omega

/-- **Lemmas 6 and 7**: a minimal counterexample has no support subgraph of small radius.
All attachments are restored in a single application of the extension lemma. -/
theorem MinCE.no_support (hM : MinCE G L k W) (hk : 16000 ≤ k) {ρ : ℕ}
    (hρ : 1000 * 4 ^ (ρ + 1) ≤ k) (S : Finset V) (r : V) : ¬ Support G W S r ρ := by
  intro hS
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
  apply hM.bad
  intro α β hα hβ
  have hss : W' \ H ⊂ W :=
    lt_of_lt_of_le (Finset.sdiff_ssubset hHW' ⟨r, hrH⟩) hW'W
  obtain ⟨l₀, b1, b2, b3⟩ := hM.min _ hss α β (hα.mono hss.1) (hβ.mono hss.1)
  obtain ⟨l₁, d1, d2, d3, d4⟩ := margin (r := r) (h := ρ + 1) hHW'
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
    hρ (hα.mono hW'W) (hβ.mono hW'W) b1 b2 (fun v _ => b3 v)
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

#print axioms ColourFormal.Rec
#print axioms ColourFormal.MinCE
#print axioms ColourFormal.MinCE.no_config
#print axioms ColourFormal.card_le_dg
#print axioms ColourFormal.thr
#print axioms ColourFormal.mem_thr
#print axioms ColourFormal.ext_three
#print axioms ColourFormal.ext_star
#print axioms ColourFormal.MinCE.local
#print axioms ColourFormal.sum_events
#print axioms ColourFormal.sum_events_gap
#print axioms ColourFormal.MinCE.no_support
