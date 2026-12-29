import WalkStars

/-! A leaf forces the value for any graph containing a cycle, independently
of the upper bound on the cycle rank used to force the leaf. -/
noncomputable section
namespace WalkExtrema.Graph
open Finset
variable {α : Type*} [DecidableEq α] {G : Graph α} {x y c : α}
variable {m : ℕ} {H : α → α → ℝ}

lemma Connected.nonisolated (hc : G.Connected) (hn : 2 ≤ G.V.card) (hx : x ∈ G.V) :
    1 ≤ G.D x := by
  have hcard := card_erase_add_one hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.V.erase x).card by omega)
  obtain ⟨hyx,hyV⟩ := mem_erase.mp hy
  obtain ⟨v,hv,w,hw,_⟩ := hc y hyV {x} (singleton_subset_iff.mpr hx)
    (singleton_nonempty _) (by simpa using hyx)
  rw [mem_singleton] at hv
  subst v
  exact card_pos.mpr ⟨w,hw⟩

private lemma active_cycle (hm : G.mass G.V = 2*m) (hk : G.V.card ≤ m)
    (hc : c ∈ G.V) : (G.active c).Nonempty := by
  have hd : G.D c < G.V.card := by
    have hsub : G.N c ⊆ G.V.erase c :=
      fun _ h => mem_erase.mpr ⟨(G.adj_ne h).symm,G.sub c h⟩
    exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem hc)
  rw [G.mass_split hc] at hm
  have hp : 0 < G.mass (G.V.erase c) := by omega
  by_contra he
  apply hp.ne'
  apply sum_eq_zero
  intro v hv
  apply card_eq_zero.mpr
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨w,hw⟩
  obtain ⟨hwv,hwV⟩ := mem_inter.mp hw
  exact he ⟨v,mem_filter.mpr ⟨hv,w,mem_erase.mpr ⟨(mem_erase.mp hwV).1,hwv⟩⟩⟩

lemma Hits.leaf_lower (e : G.Hits H) (hm : G.mass G.V = 2*m) (hk : G.V.card ≤ m)
    (hy : y ∈ G.V) (hl : G.N y = {c}) :
    (G.active c).Nonempty ∧ ∀ v ∈ G.active c, 2*(m:ℝ)+1 ≤ H v y := by
  have hn := active_cycle hm hk (G.sub y (show c ∈ G.N y by simp [hl]))
  obtain ⟨v,hv,hmin⟩ := (G.active c).exists_min_image (fun z => H z y) hn
  obtain ⟨_,hd,hv'⟩ := active_minimum hl (e y hy) hv hmin
  have hd' : (2:ℝ) ≤ G.D v := by exact_mod_cast hd
  have hcy := e.center_to_leaf hm hy hl
  refine ⟨hn,?_⟩
  intro z hz
  have hval : (G.D v:ℝ) ≤ H v y - H c y := hv'
  exact le_trans (by linarith only [hval,hd',hcy] : 2*(m:ℝ)+1 ≤ H v y) (hmin z hz)

theorem Hits.leaf_matching (e : G.Hits H) (hm : G.mass G.V = 2*m)
    (hk : G.V.card ≤ m) (hc : G.Connected) (hn : 2 ≤ G.V.card)
    (hy : y ∈ G.V) (hl : G.N y = {c}) (hw : ∀ v ∈ G.V, H v y ≤ 2*(m:ℝ)+1) :
    G.MatchedStar c := by
  have hlow := (e.leaf_lower hm hk hy hl).2
  have hcy := e.center_to_leaf hm hy hl
  have key (v : α) (hv : v ∈ G.active c) : c ∈ G.N v ∧ G.D v = 2 := by
    have bound := hw v (mem_erase.mp (mem_filter.mp hv).1).2
    obtain ⟨ha,hd,hval⟩ := active_minimum hl (e y hy) hv
      (fun z hz => bound.trans (hlow z hz))
    have h : (G.D v:ℝ) ≤ H v y - H c y := hval
    have hu : (G.D v:ℝ) ≤ 2 := by linarith only [h,bound,hcy]
    exact ⟨ha,le_antisymm (by exact_mod_cast hu) hd⟩
  refine ⟨G.sub y (by simp [hl]),?_⟩
  intro v hv hvc
  by_cases ha : v ∈ G.active c
  · obtain ⟨hv',hd⟩ := key v ha
    obtain ⟨z,hzc,hvz⟩ := other_neighbor hv' hd
    have hz : z ∈ G.N v := by simp [hvz]
    have haz := active_other ha (mem_erase.mpr ⟨hzc,hz⟩)
    obtain ⟨hzc',hdz⟩ := key z haz
    obtain ⟨w,_,hzw⟩ := other_neighbor hzc' hdz
    have hmem := G.flip hz
    rw [hzw,mem_insert,mem_singleton] at hmem
    exact Or.inr ⟨z,hzc,(G.adj_ne hz).symm,hvz,by rw [hmem.resolve_left hvc,hzw]⟩
  · left
    apply eq_of_subset_of_card_le
    · intro z hz
      apply mem_singleton.mpr
      exact Classical.byContradiction fun hne =>
        ha (mem_filter.mpr ⟨mem_erase.mpr ⟨hvc,hv⟩,z,mem_erase.mpr ⟨hne,hz⟩⟩)
    · rw [card_singleton]
      exact hc.nonisolated hn hv

lemma Hits.no_leaves (e : G.Hits H) (hm : G.mass G.V = 2*m)
    (hk : G.V.card ≤ m) (hc : G.Connected) (hn : 2 ≤ G.V.card)
    (hw : ∀ x ∈ G.V, ∀ y ∈ G.V, H x y < 2*(m:ℝ)+1) :
    ∀ v ∈ G.V, 2 ≤ G.D v := by
  intro v hv
  have hd := hc.nonisolated hn hv
  by_contra h
  obtain ⟨c,hl⟩ := card_eq_one.mp (show (G.N v).card = 1 from (show G.D v = 1 by omega))
  obtain ⟨⟨x,hx⟩,hx'⟩ := e.leaf_lower hm hk hv hl
  exact (hw x (mem_erase.mp (mem_filter.mp hx).1).2 v hv).not_ge (hx' x hx)

end WalkExtrema.Graph
