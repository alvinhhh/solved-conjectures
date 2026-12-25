import ColourLogWinExt
import ColourLogWithin
import ColourLogCorrection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Lemma B: a margin lemma whose constant is linear in the size of the configuration. -/
namespace ColourFormal
open Classical
variable {V C : Type*} {G : SimpleGraph V} {L : V → Finset C}

/-- Parents, with subtree sizes `P`. -/
theorem exists_subtree {H : Finset V} {r : V} {h : ℕ} (hr : r ∈ H)
    (hH : ∀ v ∈ H, ∃ i ≤ h, Within G H r i v) :
    ∃ (par : V → V) (P : V → ℕ), par r = r ∧
      (∀ v ∈ H, v ≠ r → par v ∈ H ∧ G.Adj v (par v)) ∧
      (∀ v ∈ H, 1 + ∑ u ∈ H.filter (fun u => par u = v ∧ u ≠ r), P u ≤ P v) ∧
      (∀ v ∈ H, P v ≤ H.card) ∧ (∀ v ∈ H, v ≠ r → P v + 1 ≤ H.card) ∧
      (∀ v ∈ H, v ≠ r → (H.filter (fun u => par u = v)).card + 1 ≤ dg G H v) := by
  obtain ⟨δ, par, -, hpr, hpar⟩ := exists_levels hH
  let D : V → Finset V := fun v => H.filter (fun u => δ v ≤ δ u ∧ par^[δ u - δ v] u = v)
  refine ⟨par, fun v => (D v).card, hpr, fun v hv hvr => ⟨(hpar v hv hvr).1, (hpar v hv hvr).2.1⟩,
    ?_, fun v _ => Finset.card_filter_le _ _, ?_, ?_⟩
  · intro v hv
    have hlev : ∀ u ∈ H.filter (fun u => par u = v ∧ u ≠ r), δ u = δ v + 1 := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have := (hpar u hu.1 hu.2.2).2.2
      rwa [hu.2.1] at this
    have hdis : ∀ x ∈ H.filter (fun u => par u = v ∧ u ≠ r),
        ∀ y ∈ H.filter (fun u => par u = v ∧ u ≠ r), x ≠ y → Disjoint (D x) (D y) := by
      intro x hx y hy hxy
      rw [Finset.disjoint_left]
      intro u hu hu'
      have h1 := (Finset.mem_filter.mp hu).2.2
      have h2 := (Finset.mem_filter.mp hu').2.2
      rw [hlev x hx] at h1
      rw [hlev y hy] at h2
      exact hxy (h1.symm.trans h2)
    have hnot : v ∉ (H.filter (fun u => par u = v ∧ u ≠ r)).biUnion D := by
      intro h1
      obtain ⟨u, hu, h2⟩ := Finset.mem_biUnion.mp h1
      have h3 := (Finset.mem_filter.mp h2).2.1
      have := hlev u hu
      omega
    rw [← Finset.card_biUnion hdis, Nat.add_comm, ← Finset.card_insert_of_notMem hnot]
    refine Finset.card_le_card fun w hw => ?_
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_filter.mpr ⟨hv, le_rfl, by simp⟩
    · obtain ⟨u, hu, h2⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.mp h2
      have h6 := hlev u hu
      refine Finset.mem_filter.mpr ⟨h3, by omega, ?_⟩
      rw [show δ w - δ v = (δ w - δ u) + 1 by omega, Function.iterate_succ_apply', h5]
      exact (Finset.mem_filter.mp hu).2.1
  · intro v _ hvr
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨r, hr, fun h1 => ?_⟩)
    have h2 := (Finset.mem_filter.mp h1).2.2
    rw [Function.iterate_fixed hpr] at h2
    exact hvr h2.symm
  · intro v hv hvr
    obtain ⟨hw, hvw, hδw⟩ := hpar v hv hvr
    have hsub : H.filter (fun u => par u = v) ⊆ (nb G H v).erase (par v) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have hur : u ≠ r := by rintro rfl; exact hvr (hu.2.symm.trans hpr)
      obtain ⟨_, h2, h3⟩ := hpar u hu.1 hur
      rw [hu.2] at h2 h3
      rw [Finset.mem_erase, mem_nb]
      refine ⟨?_, hu.1, h2.symm⟩
      intro h4; rw [h4] at h3; omega
    have := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one (s := nb G H v) (a := par v) (by simp [hw, hvw])
    unfold dg; omega

/-- **Lemma B** (linear margin). The radius `h` is arbitrary and does not enter the bound. -/
theorem margin_linear {W H : Finset V} (hHW : H ⊆ W) (hL : ∀ v ∈ W, 6 ≤ (L v).card) {r : V}
    {h k : ℕ} (hr : r ∈ H) (hH : ∀ v ∈ H, ∃ i ≤ h, Within G H r i v)
    (hd : ∀ v ∈ H, dg G W v ≤ 4 ∧ dg G (W \ H) v + dg G W v ≤ 5)
    (hrs : dg G (W \ H) r + dg G W r < 5) (hk : 1122 * H.card ≤ k)
    {α β : V → C} {l : List (V × C)} (hα : Proper G L W α) (hβ : Proper G L W β)
    (hl : Valid G L (W \ H) α l) (hend : ∀ v ∈ W \ H, run α l v = β v)
    (hcnt : ∀ v ∈ W \ H, cnt v l ≤ k) :
    ∃ l' : List (V × C), Valid G L W α l' ∧ (∀ v ∈ W, run α l' v = β v) ∧
      (∀ v, v ∉ H → cnt v l' = cnt v l) ∧ ∀ v ∈ H, cnt v l' + 30 ≤ k := by
  have hde : ∀ v ∈ H, dg G (W \ H) v + dg G H v = dg G W v := fun v _ => dg_sdiff G hHW v
  obtain ⟨par, P, hpr, hpar, hP1, hP2, hP3, hP4⟩ := exists_subtree hr hH
  have hM : ∀ v ∈ H, (ev G l v).length ≤ dg G (W \ H) v * k := by
    intro v _
    refine (ev_length_le hl v).trans ?_
    have := Finset.sum_le_card_nsmul (nb G (W \ H) v) (fun u => cnt u l) k
      (fun u hu => hcnt u (mem_nb.mp hu).1)
    simpa [dg] using this
  -- tight and busy vertices
  let B : V → Prop := fun v => ((dg G W v = 3 ∧ dg G (W \ H) v = 2) ∨
    (dg G W v = 4 ∧ dg G (W \ H) v = 1)) ∧ (5 - dg G W v) * (k - 66 * P v) ≤ (ev G l v).length
  let p : V → ℕ := fun v => if B v then 66 * P v else 0
  have hpB : ∀ v, 0 < p v → B v ∧ p v = 66 * P v := by
    intro v h1
    by_cases h2 : B v
    · exact ⟨h2, by simp [p, h2]⟩
    · simp [p, h2] at h1
  have hpr0 : p r = 0 := by
    have : ¬ B r := fun h => by have := h.1; omega
    simp [p, this]
  have hpne : ∀ v, 0 < p v → v ≠ r := by rintro v h1 rfl; omega
  let T := H.filter (fun v => 0 < p v)
  have hTmem : ∀ v, v ∈ T ↔ v ∈ H ∧ 0 < p v := fun v => Finset.mem_filter
  obtain ⟨lo, hi, w1, w2⟩ := windows (evT G l) par T fun v hv =>
    (hpar v ((hTmem v).mp hv).1 (hpne v ((hTmem v).mp hv).2)).2.ne'
  have hY : ∀ v ∈ H, ∑ u ∈ H.filter (fun u => par u = v), p u + 66 ≤ 66 * P v := by
    intro v hv
    have h1 : ∑ u ∈ H.filter (fun u => par u = v), p u ≤
        ∑ u ∈ H.filter (fun u => par u = v ∧ u ≠ r), 66 * P u := by
      rw [← Finset.filter_filter, Finset.sum_filter (s := H.filter (fun u => par u = v))]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases h2 : u = r
      · subst h2; simp [hpr0]
      · simp only [p, h2, ne_eq, not_false_eq_true, ite_true]; split_ifs <;> omega
    rw [← Finset.mul_sum] at h1
    have := hP1 v hv
    omega
  obtain ⟨l₁, hl₁, hr₁, hc₁⟩ := extensionW hHW hL p lo hi par (fun v hv => (hd v hv).1)
    (fun v hv h1 => hpar v hv (hpne v h1)) (fun v hv h1 _ => w1 v ((hTmem v).mpr ⟨hv, h1⟩)) hα hl
    (by
      intro v hv h1
      obtain ⟨⟨h2, h3⟩, h4⟩ := hpB v h1
      have hvr := hpne v h1
      have a1 := hP3 v hv hvr
      have a2 := hP4 v hv hvr
      have a3 := w2 v
      have a4 := hde v hv
      rw [evT_card] at a3
      have a5 : edg par T v ≤ dg G H v := by
        unfold edg
        have b1 : (T.filter (fun u => u = v)).card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb =>
            (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
        have b2 : (T.filter (fun u => par u = v)).card ≤ (H.filter (fun u => par u = v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        omega
      have a6 := a3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) a5))
      rw [h4]
      rcases h2 with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · have c3 : dg G H v = 1 := by omega
        rw [c1] at h3 ⊢; rw [c3] at a6
        simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reducePow] at *
        omega
      · have c3 : dg G H v = 3 := by omega
        rw [c1] at h3 ⊢; rw [c3] at a6
        simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reducePow] at *
        omega)
  obtain ⟨l₂, hl₂, h0, hr₂, hc₂⟩ := correction hHW hL (fun v hv => (hd v hv).1) (hl₁.proper hα) hβ
    (fun v hv hvH => by rw [(hr₁ v hvH).2, hend v (by simp [hv, hvH])])
  refine ⟨l₁ ++ l₂, valid_append hl₁ hl₂, ?_, ?_, ?_⟩
  · intro v hv
    rw [run_append]
    by_cases hvH : v ∈ H
    · exact hr₂ v hvH
    · rw [run_eq_of_cnt (h0 v hvH), (hr₁ v hvH).2, hend v (by simp [hv, hvH])]
  · intro v hv
    rw [cnt_append, h0 v hv, (hr₁ v hv).1]; rfl
  · intro v hv
    rw [cnt_append]
    obtain ⟨n, b1, b2, b3⟩ := hc₁ v hv
    have b4 := hc₂ v hv
    have a1 := hY v hv
    have a2 := hP2 v hv
    have a3 := hP3 v hv
    have a4 := hP4 v hv
    have a5 := hd v hv
    have a6 := hde v hv
    have a7 := hM v hv
    have a8 : v = r → dg G (W \ H) v + dg G W v < 5 := by rintro rfl; exact hrs
    have hleaf : dg G H v = 1 → v ≠ r → ∑ u ∈ H.filter (fun u => par u = v), p u = 0 := by
      intro h1 h2
      have h3 := a4 h2
      rw [Finset.card_eq_zero.mp (by omega : (H.filter (fun u => par u = v)).card = 0)]
      simp
    have hB1 : B v → p v = 66 * P v := fun h => by simp [p, h]
    have hB2 : ¬ B v → p v = 0 := fun h => by simp [p, h]
    generalize ∑ u ∈ H.filter (fun u => par u = v), p u = y at *
    by_cases hvB : B v
    · have c0 := hB1 hvB
      obtain ⟨h2, h3⟩ := hvB
      have hvr : v ≠ r := fun h => by have := a8 h; omega
      have a3 := a3 hvr
      rcases h2 with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · have c3 : dg G H v = 1 := by omega
        have := hleaf c3 hvr
        rw [c1] at b2; rw [c2] at a7
        simp only [Nat.reduceSub] at b2
        omega
      · have c3 : dg G H v = 3 := by omega
        rw [c1] at b2; rw [c2] at a7
        simp only [Nat.reduceSub] at b2
        omega
    · have b3 := b3 (hB2 hvB)
      by_cases h2 : (dg G W v = 3 ∧ dg G (W \ H) v = 2) ∨ (dg G W v = 4 ∧ dg G (W \ H) v = 1)
      · have h3 : ¬ (5 - dg G W v) * (k - 66 * P v) ≤ (ev G l v).length := fun h => hvB ⟨h2, h⟩
        have hvr : v ≠ r := fun h => by have := a8 h; omega
        have a3 := a3 hvr
        rcases h2 with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · have c3 : dg G H v = 1 := by omega
          have := hleaf c3 hvr
          rw [c1] at b3 h3
          simp only [Nat.reduceSub] at b3 h3
          omega
        · have c3 : dg G H v = 3 := by omega
          rw [c1] at b3 h3
          simp only [Nat.reduceSub] at b3 h3
          omega
      · clear hleaf hB1 hB2 hvB b2 a8 a4 a3
        generalize (ev G l v).length = M at *
        generalize dg G H v = dH at *
        generalize dg G W v = d at *
        generalize dg G (W \ H) v = e at *
        obtain ⟨a5, a5'⟩ := a5
        have hd4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
        have he : e = 0 ∨ e = 1 ∨ e = 2 := by omega
        rcases hd4 with rfl | rfl | rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
          simp only [Nat.reduceSub] at b3 <;> omega

end ColourFormal

#print axioms ColourFormal.exists_subtree
#print axioms ColourFormal.margin_linear
