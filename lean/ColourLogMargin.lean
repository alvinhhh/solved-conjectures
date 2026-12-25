import ColourLogCorrection
import ColourLogWithin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! Lemma 3: the uniform margin lemma. -/
namespace ColourFormal
open Classical
variable {V C : Type*} {G : SimpleGraph V} {L : V → Finset C}

/-- The assistance numbers, by recursion on the co-level. -/
noncomputable def assist (d e : V → ℕ) (H : Finset V) (par : V → V) : ℕ → V → ℕ
  | 0, v => if d v = 3 ∧ e v = 2 then 64 else if d v = 4 ∧ e v = 1 then 34 else 0
  | j + 1, v => if d v = 3 ∧ e v = 2 then 64 else if d v = 4 ∧ e v = 1 then
      2 * ∑ u ∈ H.filter (fun u => par u = v), assist d e H par j u + 34 else 0

theorem exists_assist {H : Finset V} {r : V} {h : ℕ} (d e : V → ℕ) (hr : r ∈ H)
    (hH : ∀ v ∈ H, ∃ i ≤ h, Within G H r i v)
    (hde : ∀ v ∈ H, d v = e v + dg G H v) (hrs : e r + d r < 5) :
    ∃ (par : V → V) (p : V → ℕ),
      (∀ v ∈ H, 0 < p v → par v ∈ H ∧ G.Adj v (par v)) ∧
      (∀ v ∈ H, d v = 3 → e v = 2 → p v = 64) ∧
      (∀ v ∈ H, d v = 4 → e v = 1 →
        p v = 2 * ∑ u ∈ H.filter (fun u => par u = v), p u + 34) ∧
      (∀ v ∈ H, ¬ (d v = 3 ∧ e v = 2) → ¬ (d v = 4 ∧ e v = 1) → p v = 0) ∧
      (∀ v ∈ H, p v + 30 ≤ 100 * 4 ^ h) ∧
      (∀ v ∈ H, ∑ u ∈ H.filter (fun u => par u = v), p u + 30 * (dg G H v - 1) ≤
        (dg G H v - 1) * (100 * 4 ^ h) ∨ v = r) ∧
      ∑ u ∈ H.filter (fun u => par u = r), p u + 30 * dg G H r ≤ dg G H r * (100 * 4 ^ h) := by
  obtain ⟨δ, par, hδ, hpr, hpar⟩ := exists_levels hH
  let p : V → ℕ := fun v => assist d e H par (h - δ v) v
  have p0 : ∀ v, ¬ (d v = 3 ∧ e v = 2) → ¬ (d v = 4 ∧ e v = 1) → p v = 0 := by
    intro v h1 h2
    simp only [p]
    cases h - δ v <;> simp only [assist, h1, h2, ite_false]
  have hpr0 : p r = 0 := p0 r (by omega) (by omega)
  have p1 : ∀ v, d v = 3 → e v = 2 → p v = 64 := by
    intro v h1 h2
    simp only [p]
    cases h - δ v <;> simp [assist, h1, h2]
  have hchild : ∀ u ∈ H, ∀ v, par u = v → v ≠ r → u ≠ r := by
    rintro u _ v h1 h2 rfl; exact h2 (h1.symm.trans hpr)
  have p2 : ∀ v ∈ H, d v = 4 → e v = 1 →
      p v = 2 * ∑ u ∈ H.filter (fun u => par u = v), p u + 34 := by
    intro v hv h1 h2
    have hvr : v ≠ r := by rintro rfl; omega
    have hlev : ∀ u ∈ H.filter (fun u => par u = v), δ u = δ v + 1 ∧ δ u ≤ h := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have := (hpar u hu.1 (hchild u hu.1 v hu.2 hvr)).2.2
      rw [hu.2] at this
      exact ⟨this, hδ u hu.1⟩
    rcases hj : h - δ v with _ | j
    · have : H.filter (fun u => par u = v) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro u hu; have := hlev u hu; omega
      rw [this]
      simp [p, hj, assist, h1, h2]
    · have : ∀ u ∈ H.filter (fun u => par u = v), assist d e H par j u = p u := by
        intro u hu
        have := hlev u hu
        simp only [p]
        rw [show h - δ u = j by omega]
      rw [← Finset.sum_congr rfl this]
      simp only [p, hj, assist, h1, h2]
      simp
  -- children
  have hcard : ∀ v ∈ H, v ≠ r → (H.filter (fun u => par u = v)).card + 1 ≤ dg G H v := by
    intro v hv hvr
    obtain ⟨hw, hvw, hδw⟩ := hpar v hv hvr
    have hsub : H.filter (fun u => par u = v) ⊆ (nb G H v).erase (par v) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      obtain ⟨_, h2, h3⟩ := hpar u hu.1 (hchild u hu.1 v hu.2 hvr)
      rw [hu.2] at h2 h3
      rw [Finset.mem_erase, mem_nb]
      refine ⟨?_, hu.1, h2.symm⟩
      intro h4; rw [h4] at h3; omega
    have := Finset.card_le_card hsub
    have h2 := Finset.card_erase_add_one (s := nb G H v) (a := par v) (by simp [hw, hvw])
    unfold dg; omega
  have sumB : ∀ (s : Finset V) (B : ℕ), (∀ u ∈ s, p u + 30 ≤ B) →
      ∑ u ∈ s, p u + 30 * s.card ≤ s.card * B := by
    intro s B hB
    have := Finset.sum_le_sum hB
    rw [Finset.sum_add_distrib] at this
    simp only [Finset.sum_const, smul_eq_mul] at this
    omega
  have pB : ∀ j, ∀ v ∈ H, h - δ v = j → p v + 30 ≤ 100 * 4 ^ j := by
    intro j
    induction j with
    | zero =>
      intro v hv hj
      simp only [p, hj, assist]
      split_ifs <;> simp
    | succ j ih =>
      intro v hv hj
      have h4 : 1 ≤ 4 ^ j := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]
      by_cases h1 : d v = 3 ∧ e v = 2
      · rw [p1 v h1.1 h1.2]; omega
      by_cases h2 : d v = 4 ∧ e v = 1
      · have hvr : v ≠ r := by rintro rfl; omega
        rw [p2 v hv h2.1 h2.2]
        have h5 := hcard v hv hvr
        have h6 := hde v hv
        have h7 := sumB (H.filter (fun u => par u = v)) (100 * 4 ^ j) (by
          intro u hu
          rw [Finset.mem_filter] at hu
          have := (hpar u hu.1 (hchild u hu.1 v hu.2 hvr)).2.2
          rw [hu.2] at this
          exact ih u hu.1 (by omega))
        have h8 : (H.filter (fun u => par u = v)).card ≤ 2 := by omega
        generalize (H.filter (fun u => par u = v)).card = m at h7 h8
        interval_cases m <;> omega
      · rw [p0 v h1 h2]; omega
  have pBh : ∀ v ∈ H, p v + 30 ≤ 100 * 4 ^ h := by
    intro v hv
    refine (pB _ v hv rfl).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h4h : 1 ≤ 4 ^ h := Nat.one_le_pow _ _ (by norm_num)
  have up : ∀ (s : Finset V) (D : ℕ), s ⊆ H → s.card ≤ D →
      ∑ u ∈ s, p u + 30 * D ≤ D * (100 * 4 ^ h) := by
    intro s D hs hD
    have h1 := sumB s _ (fun u hu => pBh u (hs hu))
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hD
    have : t * 30 ≤ t * (100 * 4 ^ h) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul]; omega
  refine ⟨par, p, ?_, fun v _ => p1 v, p2, fun v _ => p0 v, pBh, ?_, ?_⟩
  · intro v hv hpv
    have hvr : v ≠ r := by rintro rfl; omega
    exact ⟨(hpar v hv hvr).1, (hpar v hv hvr).2.1⟩
  · intro v hv
    by_cases hvr : v = r
    · exact Or.inr hvr
    · exact Or.inl (up _ _ (Finset.filter_subset _ _) (by have := hcard v hv hvr; omega))
  · have h1 : ∑ u ∈ H.filter (fun u => par u = r), p u =
        ∑ u ∈ (H.filter (fun u => par u = r)).erase r, p u := by
      rw [Finset.sum_erase _ hpr0]
    rw [h1]
    refine up _ _ ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _)) ?_
    refine Finset.card_le_card ?_
    intro u hu
    rw [Finset.mem_erase, Finset.mem_filter] at hu
    have := (hpar u hu.2.1 hu.1).2.1
    rw [hu.2.2] at this
    simp [hu.2.1, this.symm]

/-- **Lemma 3** (uniform margin). -/
theorem margin {W H : Finset V} (hHW : H ⊆ W) (hL : ∀ v ∈ W, 6 ≤ (L v).card) {r : V} {h k : ℕ}
    (hr : r ∈ H) (hH : ∀ v ∈ H, ∃ i ≤ h, Within G H r i v)
    (hd : ∀ v ∈ H, dg G W v ≤ 4 ∧ dg G (W \ H) v + dg G W v ≤ 5)
    (hrs : dg G (W \ H) r + dg G W r < 5) (hk : 1000 * 4 ^ h ≤ k)
    {α β : V → C} {l : List (V × C)} (hα : Proper G L W α) (hβ : Proper G L W β)
    (hl : Valid G L (W \ H) α l) (hend : ∀ v ∈ W \ H, run α l v = β v)
    (hcnt : ∀ v ∈ W \ H, cnt v l ≤ k) :
    ∃ l' : List (V × C), Valid G L W α l' ∧ (∀ v ∈ W, run α l' v = β v) ∧
      (∀ v, v ∉ H → cnt v l' = cnt v l) ∧ ∀ v ∈ H, cnt v l' + 30 ≤ k := by
  have hde : ∀ v ∈ H, dg G W v = dg G (W \ H) v + dg G H v := fun v _ => (dg_sdiff G hHW v).symm
  obtain ⟨par, p, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ :=
    exists_assist (fun v => dg G W v) (fun v => dg G (W \ H) v) hr hH hde hrs
  have hM : 100 ≤ 100 * 4 ^ h := Nat.le_mul_of_pos_right _ (by positivity)
  have hk' : 10 * (100 * 4 ^ h) ≤ k := by omega
  generalize 100 * 4 ^ h = M at *
  obtain ⟨l', h1, h2, h3, h4⟩ := extend_to hHW hL p (fun v => dg G (W \ H) v * k) par
    (fun v hv => (hd v hv).1) hp1 hα hβ hl hend
    (by
      intro v _
      have := Finset.sum_le_card_nsmul (nb G (W \ H) v) (fun u => cnt u l) k
        (fun u hu => hcnt u (mem_nb.mp hu).1)
      simpa [dg] using this)
    (by
      intro v hv
      have a1 := hp2 v hv; have a2 := hp4 v hv; have a3 := hp5 v hv
      have a4 := hd v hv
      by_cases c1 : dg G W v = 3 ∧ dg G (W \ H) v = 2
      · rw [a1 c1.1 c1.2, c1.1, c1.2]; omega
      by_cases c2 : dg G W v = 4 ∧ dg G (W \ H) v = 1
      · rw [c2.1, c2.2]; omega
      · rw [a2 c1 c2]; simp)
  refine ⟨l', h1, h2, h3, ?_⟩
  intro v hv
  obtain ⟨n, b1, b2, b3⟩ := h4 v hv
  have a1 := hp2 v hv; have a2 := hp4 v hv; have a3 := hp5 v hv; have a5 := hp3 v hv
  have a4 := hd v hv; have a6 := hde v hv; have a7 := hp6 v hv
  have a8 : ∑ u ∈ H.filter (fun u => par u = v), p u + 30 * dg G H v ≤ dg G H v * M := by
    rcases a7 with a7 | rfl
    · rcases Nat.eq_zero_or_pos (dg G H v) with h0 | h0
      · rw [h0] at a7 ⊢; simpa using a7
      · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt h0
        rw [ht] at a7 ⊢
        simp only [Nat.zero_add, Nat.add_sub_cancel] at a7 ⊢
        rw [Nat.add_mul]; omega
    · exact hp7
  have a9 : v = r → dg G (W \ H) v + dg G W v < 5 := by rintro rfl; exact hrs
  generalize ∑ u ∈ H.filter (fun u => par u = v), p u = y at *
  generalize dg G H v = dH at *
  generalize dg G W v = d at *
  generalize dg G (W \ H) v = e at *
  generalize p v = pv at *
  obtain ⟨a4, a4'⟩ := a4
  subst a6
  by_cases c1 : e + dH = 3 ∧ e = 2
  · obtain ⟨c1, rfl⟩ := c1
    obtain rfl : dH = 1 := by omega
    have := a1 rfl rfl
    rcases a7 with a7 | a7
    · simp at a7 b2; omega
    · have := a9 a7; omega
  by_cases c2 : e + dH = 4 ∧ e = 1
  · obtain ⟨c2, rfl⟩ := c2
    obtain rfl : dH = 3 := by omega
    have := a5 rfl rfl
    simp at b2; omega
  · have := a2 c1 c2
    have he : e ≤ 2 := by omega
    have hdH : dH ≤ 4 := by omega
    interval_cases e <;> interval_cases dH <;> simp at a4 a4' c1 c2 b2 b3 a8 <;> omega

end ColourFormal

#print axioms ColourFormal.assist
#print axioms ColourFormal.exists_assist
#print axioms ColourFormal.margin
