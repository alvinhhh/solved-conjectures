import ColourLogLinStructure
import ColourLogDischarge
import ColourLogMad

/-! The logarithmic bound for 6-list-recolouring. -/
namespace ColourFormal
open Classical
variable {V C : Type*}

/-- `⌊5 log_{3/2}(1/ε)⌋` (zero for `ε ≥ 1`) -/
noncomputable def lg (ε : ℝ) : ℕ := ⌊5 * (Real.log (1 / ε) / Real.log (3 / 2))⌋₊

/-- the bound `4488 (5 + ⌊5 log_{3/2}(1/ε)⌋)` -/
noncomputable def logBound (ε : ℝ) : ℕ := 4488 * (5 + lg ε)

/-- `μ = (2/3)^(1/5)` and the choice of `T = 4 + lg ε`. -/
theorem exists_mu {ε : ℝ} (hε : 0 < ε) : ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ μ ^ 5 = 2 / 3 ∧
    μ ^ (1 + lg ε) < ε := by
  have hμ : 0 < (2 / 3 : ℝ) ^ (1 / 5 : ℝ) := by positivity
  refine ⟨(2 / 3 : ℝ) ^ (1 / 5 : ℝ), hμ, Real.rpow_le_one (by norm_num) (by norm_num)
    (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · refine (Real.log_lt_log_iff (by positivity) hε).mp ?_
    have h1 : Real.log (2 / 3) = -Real.log (3 / 2) := by
      rw [← Real.log_inv]; norm_num
    rw [Real.log_pow, Real.log_rpow (by norm_num), h1]
    have h2 : 5 * (Real.log (1 / ε) / Real.log (3 / 2)) < (lg ε : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h3 := mul_lt_mul_of_pos_right h2 log_three_halves_pos
    rw [mul_assoc, div_mul_cancel₀ _ log_three_halves_pos.ne', one_div, Real.log_inv] at h3
    push_cast
    linarith

/-- Main theorem for induced subgraphs `G[W]`, in terms of lists of moves. -/
theorem rec_log (G : SimpleGraph V) (L : V → Finset C) {ε : ℝ} (hε : 0 < ε) (W : Finset V)
    (hL : ∀ v ∈ W, 6 ≤ (L v).card)
    (hmad : ∀ U ⊆ W, ((∑ v ∈ U, dg G U v : ℕ) : ℝ) ≤ (15 / 4 - ε) * (U.card : ℝ)) :
    Rec G L (logBound ε) W := by
  obtain ⟨μ, m0, m1, m5, mε⟩ := exists_mu hε
  induction W using Finset.strongInduction with
  | H W ih =>
    by_contra hbad
    have hM : MinCE G L (logBound ε) W :=
      ⟨hL, fun U hU => ih U hU (fun v hv => hL v (hU.1 hv)) fun U' h => hmad U' (h.trans hU.1),
        hbad⟩
    have hk : 16000 ≤ logBound ε := by unfold logBound; omega
    have hW : W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hbad fun α β _ _ => ⟨[], trivial, by simp, by simp⟩
    obtain ⟨S, r, ρ, hS, hw⟩ := exists_light (T := 4 + lg ε) m0 m1 m5 (by omega) (hM.local hk) hW
      (hmad W subset_rfl) (by rwa [show 4 + lg ε - 3 = 1 + lg ε by omega])
    exact hM.no_light hk hS (by unfold logBound; omega)

/-- **Main theorem.** If `mad(G) ≤ 15/4 - ε` and all lists have at least 6 colours, any two proper
`L`-colourings are joined by a recolouring sequence recolouring each vertex at most
`4488 (5 + ⌊5 log_{3/2}(1/ε)⌋)` times; its length is at most that times `|V|`. -/
theorem list_recolouring_log [Fintype V] (G : SimpleGraph V) (L : V → Finset C) {ε : ℝ}
    (hε : 0 < ε) (hmad : MadLE G (15 / 4 - ε)) (hL : ∀ v, 6 ≤ (L v).card) (α β : V → C)
    (hα : IsListColouring G L α) (hβ : IsListColouring G L β) :
    ∃ m c, IsRecolouring G L α β m c ∧ (∀ v, recolourings m c v ≤ logBound ε) ∧
      m ≤ logBound ε * Fintype.card V := by
  obtain ⟨l, a1, a2, a3⟩ := rec_log G L hε Finset.univ (fun v _ => hL v)
    (fun U _ => hmad.sum_dg U) α β (proper_univ.mpr hα) (proper_univ.mpr hβ)
  obtain ⟨m, c, hc, hn⟩ := exists_recolouring l α hα a1
  have h4 : run α l = β := funext fun v => a2 v (Finset.mem_univ v)
  rw [h4] at hc
  have h5 : ∀ v, recolourings m c v ≤ logBound ε := fun v => (hn v).trans (a3 v)
  refine ⟨m, c, hc, h5, ?_⟩
  rw [hc.length]
  refine (Finset.sum_le_sum fun v _ => h5 v).trans ?_
  simp [mul_comm]

/-- The main theorem with `mad` as a number, lists of exactly six colours, and the weaker bound
`4488 (6 + ⌊5 log_{3/2}(1/ε)⌋)`. -/
theorem six_list_recolouring_log [Fintype V] [Nonempty V] (G : SimpleGraph V) (L : V → Finset C)
    {ε : ℝ} (hε : 0 < ε) (hmad : mad G ≤ 15 / 4 - ε) (hL : ∀ v, (L v).card = 6) (α β : V → C)
    (hα : IsListColouring G L α) (hβ : IsListColouring G L β) :
    ∃ m c, IsRecolouring G L α β m c ∧
      (∀ v, recolourings m c v ≤ 4488 * (6 + ⌊5 * (Real.log (1 / ε) / Real.log (3 / 2))⌋₊)) ∧
      m ≤ 4488 * (6 + ⌊5 * (Real.log (1 / ε) / Real.log (3 / 2))⌋₊) * Fintype.card V := by
  obtain ⟨m, c, hc, h1, h2⟩ := list_recolouring_log G L hε ((madLE_iff G _).mpr hmad)
    (fun v => (hL v).ge) α β hα hβ
  have h3 : logBound ε ≤ 4488 * (6 + ⌊5 * (Real.log (1 / ε) / Real.log (3 / 2))⌋₊) := by
    unfold logBound lg; omega
  exact ⟨m, c, hc, fun v => (h1 v).trans h3, h2.trans (Nat.mul_le_mul_right _ h3)⟩

/-- The bound without the floor. -/
theorem logBound_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (logBound ε : ℝ) ≤ 4488 * (5 + 5 * (Real.log (1 / ε) / Real.log (3 / 2))) := by
  have h1 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h2 : (lg ε : ℝ) ≤ 5 * (Real.log (1 / ε) / Real.log (3 / 2)) :=
    Nat.floor_le (mul_nonneg (by norm_num) (div_nonneg h1 log_three_halves_pos.le))
  unfold logBound
  push_cast
  linarith

/-- Integrality: `mad(G) < 15/4` gives `mad(G) ≤ 15/4 - 1/(4|V|)`. -/
theorem mad_gap [Fintype V] [Nonempty V] (G : SimpleGraph V) (h : mad G < 15 / 4) :
    mad G ≤ 15 / 4 - 1 / (4 * (Fintype.card V : ℝ)) := by
  rw [← madLE_iff]
  intro H hH
  have h1 := ((madLE_iff G _).mpr le_rfl H hH).trans_lt h
  have h2 : 0 < H.verts.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hH
  have h3 : H.verts.ncard ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  generalize H.edgeSet.ncard = e at *
  generalize H.verts.ncard = a at *
  generalize Fintype.card V = n at *
  have h2' : (0 : ℝ) < a := by exact_mod_cast h2
  have h3' : (a : ℝ) ≤ n := by exact_mod_cast h3
  rw [div_lt_iff₀ h2'] at h1
  have h4 : 8 * e < 15 * a := by
    have : (8 : ℝ) * e < 15 * a := by linarith
    exact_mod_cast this
  have h5 : (8 : ℝ) * e + 1 ≤ 15 * a := by exact_mod_cast h4
  have h6 : 1 / (4 * (n : ℝ)) ≤ 1 / (4 * a) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h7 : 2 * (e : ℝ) / a ≤ 15 / 4 - 1 / (4 * a) := by
    rw [div_le_iff₀ h2', sub_mul, one_div, mul_inv, mul_assoc, inv_mul_cancel₀ h2'.ne']
    linarith
  linarith

/-- **Corollary** (no `ε`). If `mad(G) < 15/4` and all lists have exactly 6 colours, every vertex
is recoloured at most `4488 (5 + 5 log_{3/2}(4n))` times, `n = |V|`, so the total length is
`O(n log n)`. -/
theorem six_list_diameter_log [Fintype V] [Nonempty V] (G : SimpleGraph V) (L : V → Finset C)
    (hmad : mad G < 15 / 4) (hL : ∀ v, (L v).card = 6) (α β : V → C)
    (hα : IsListColouring G L α) (hβ : IsListColouring G L β) :
    ∃ m c, IsRecolouring G L α β m c ∧
      (∀ v, (recolourings m c v : ℝ) ≤
        4488 * (5 + 5 * (Real.log (4 * Fintype.card V) / Real.log (3 / 2)))) ∧
      (m : ℝ) ≤ 4488 * (5 + 5 * (Real.log (4 * Fintype.card V) / Real.log (3 / 2))) *
        Fintype.card V := by
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  have hε : 0 < 1 / (4 * (Fintype.card V : ℝ)) := by positivity
  obtain ⟨m, c, hc, h1, h2⟩ := list_recolouring_log G L hε
    ((madLE_iff G _).mpr (mad_gap G hmad)) (fun v => (hL v).ge) α β hα hβ
  have h3 := logBound_le hε (by rw [div_le_iff₀ (by positivity)]; linarith)
  rw [one_div_one_div] at h3
  refine ⟨m, c, hc, fun v => le_trans (by exact_mod_cast h1 v) h3, ?_⟩
  have h4 : (m : ℝ) ≤ logBound (1 / (4 * (Fintype.card V : ℝ))) * Fintype.card V := by
    exact_mod_cast h2
  exact h4.trans (mul_le_mul_of_nonneg_right h3 (by positivity))

end ColourFormal

#print axioms ColourFormal.lg
#print axioms ColourFormal.logBound
#print axioms ColourFormal.exists_mu
#print axioms ColourFormal.rec_log
#print axioms ColourFormal.list_recolouring_log
#print axioms ColourFormal.six_list_recolouring_log
#print axioms ColourFormal.logBound_le
#print axioms ColourFormal.mad_gap
#print axioms ColourFormal.six_list_diameter_log
