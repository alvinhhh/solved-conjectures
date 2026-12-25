import ColourLogStructure
import ColourLogGrowth
import ColourLogBound
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-! The main theorem, stated with standard notions. -/
namespace ColourFormal
open Classical
variable {V C : Type*}

/-- Main theorem for induced subgraphs `G[W]`, in terms of lists of moves. -/
theorem rec_of_sparse (G : SimpleGraph V) (L : V → Finset C) {ε : ℝ} (hε : 0 < ε) {ρ : ℕ}
    (hρ1 : 1 ≤ ρ) (hρ : 1 + 1 / (3 * ε) ≤ (3 / 2 : ℝ) ^ ρ) (W : Finset V)
    (hL : ∀ v ∈ W, 6 ≤ (L v).card)
    (hmad : ∀ U ⊆ W, ((∑ v ∈ U, dg G U v : ℕ) : ℝ) ≤ (15 / 4 - ε) * (U.card : ℝ)) :
    Rec G L (1000 * 4 ^ (ρ + 1)) W := by
  induction W using Finset.strongInduction with
  | H W ih =>
    by_contra hbad
    have hM : MinCE G L (1000 * 4 ^ (ρ + 1)) W :=
      ⟨hL, fun U hU => ih U hU (fun v hv => hL v (hU.1 hv)) fun U' h => hmad U' (h.trans hU.1),
        hbad⟩
    have hk : 16000 ≤ 1000 * 4 ^ (ρ + 1) := by
      have : 4 ^ 2 ≤ 4 ^ (ρ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hW : W.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      exact hbad fun α β _ _ => ⟨[], trivial, by simp, by simp⟩
    obtain ⟨S, r, hS⟩ := exists_support (hM.local hk) hW hε (hmad W subset_rfl) hρ
    exact hM.no_support hk le_rfl S r hS

/-- `mad(G) ≤ q`: every nonempty subgraph `H` has average degree `2|E(H)|/|V(H)| ≤ q`. -/
def MadLE (G : SimpleGraph V) (q : ℝ) : Prop :=
  ∀ H : G.Subgraph, H.verts.Nonempty → 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ≤ q

/-- `f` is a proper `L`-colouring of `G`. -/
def IsListColouring (G : SimpleGraph V) (L : V → Finset C) (f : V → C) : Prop :=
  (∀ v, f v ∈ L v) ∧ ∀ u v, G.Adj u v → f u ≠ f v

/-- `c 0, …, c m` is a recolouring sequence from `α` to `β`: all terms are proper
`L`-colourings and consecutive terms differ at exactly one vertex. -/
structure IsRecolouring (G : SimpleGraph V) (L : V → Finset C) (α β : V → C) (m : ℕ)
    (c : ℕ → V → C) : Prop where
  start : c 0 = α
  finish : c m = β
  proper : ∀ i ≤ m, IsListColouring G L (c i)
  step : ∀ i < m, ∃! v, c i v ≠ c (i + 1) v

/-- Number of times `v` is recoloured. -/
noncomputable def recolourings (m : ℕ) (c : ℕ → V → C) (v : V) : ℕ :=
  ((Finset.range m).filter (fun i => c i v ≠ c (i + 1) v)).card

theorem proper_univ [Fintype V] {G : SimpleGraph V} {L : V → Finset C} {f : V → C} :
    Proper G L Finset.univ f ↔ IsListColouring G L f := by
  simp [Proper, IsListColouring]

/-- Lists of moves give recolouring sequences (null moves are dropped). -/
theorem exists_recolouring [Fintype V] {G : SimpleGraph V} {L : V → Finset C}
    (l : List (V × C)) : ∀ α : V → C, IsListColouring G L α → Valid G L Finset.univ α l →
      ∃ m c, IsRecolouring G L α (run α l) m c ∧ ∀ v, recolourings m c v ≤ cnt v l := by
  induction l with
  | nil =>
    intro α hα _
    exact ⟨0, fun _ => α, ⟨rfl, rfl, fun _ _ => hα, fun i hi => absurd hi (Nat.not_lt_zero _)⟩,
      fun v => by simp [recolourings]⟩
  | cons q l ih =>
    obtain ⟨x, a⟩ := q
    intro α hα hl
    have hα' : IsListColouring G L (Function.update α x a) :=
      proper_univ.mp ((proper_univ.mpr hα).update hl.1.2.1 hl.1.2.2)
    obtain ⟨m, c, hc, hn⟩ := ih _ hα' hl.2
    by_cases hx : α x = a
    · have h1 : Function.update α x a = α := by rw [← hx]; exact Function.update_eq_self _ _
      rw [h1] at hc
      refine ⟨m, c, by simpa [run, h1] using hc, fun v => (hn v).trans ?_⟩
      rw [cnt_cons]; omega
    · refine ⟨m + 1, fun i => Nat.casesOn i α c, ⟨rfl, hc.finish, ?_, ?_⟩, ?_⟩
      · intro i hi
        cases i with
        | zero => exact hα
        | succ i => exact hc.proper i (by omega)
      · intro i hi
        cases i with
        | zero =>
          refine ⟨x, ?_, ?_⟩
          · simp only [hc.start, Function.update_self]; exact hx
          · intro v hv
            by_contra h2
            simp [hc.start, h2] at hv
        | succ i => exact hc.step i (by omega)
      · intro v
        have h1 := hn v
        unfold recolourings at h1 ⊢
        rw [Finset.card_filter] at h1 ⊢
        rw [Finset.sum_range_succ', cnt_cons]
        refine Nat.add_le_add h1 ?_
        simp only [hc.start]
        by_cases h2 : x = v
        · simp only [h2, ite_true]; split_ifs <;> omega
        · simp [h2, Ne.symm h2]

/-- The degree-sum form of the density hypothesis. -/
theorem MadLE.sum_dg [Fintype V] {G : SimpleGraph V} {q : ℝ} (h : MadLE G q) (U : Finset V) :
    ((∑ v ∈ U, dg G U v : ℕ) : ℝ) ≤ q * (U.card : ℝ) := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · simp
  let H : G.Subgraph := (⊤ : G.Subgraph).induce (U : Set V)
  have hadj : ∀ u v, H.spanningCoe.Adj u v ↔ u ∈ U ∧ v ∈ U ∧ G.Adj u v := by
    intro u v; simp [H]
  have h1 := H.spanningCoe.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v, H.spanningCoe.degree v = ∑ v ∈ U, dg G U v := by
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      unfold dg
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext u
      rw [SimpleGraph.mem_neighborFinset, hadj, mem_nb]
      simp [hv]
    · intro v _ hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rw [SimpleGraph.mem_neighborFinset, hadj] at hu
      exact hv hu.1
  have h3 : H.edgeSet.ncard = H.spanningCoe.edgeFinset.card := by
    rw [← SimpleGraph.Subgraph.edgeSet_spanningCoe, ← SimpleGraph.coe_edgeFinset,
      Set.ncard_coe_finset]
  have h4 := h H (by simpa [H] using hU)
  have h5 : H.verts.ncard = U.card := by simp [H]
  have h6 : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  rw [h5, div_le_iff₀ h6, h3] at h4
  rw [← h2, h1]
  push_cast; exact h4

/-- **Main theorem.** If `mad(G) ≤ 15/4 - ε`, all lists have at least 6 colours, and `α, β` are
proper `L`-colourings, some recolouring sequence from `α` to `β` recolours each vertex at most
`16000 (1 + 1/(3ε))^(log 4 / log (3/2))` times. -/
theorem list_recolouring [Fintype V] (G : SimpleGraph V) (L : V → Finset C) {ε : ℝ}
    (hε : 0 < ε) (hmad : MadLE G (15 / 4 - ε)) (hL : ∀ v, 6 ≤ (L v).card) (α β : V → C)
    (hα : IsListColouring G L α) (hβ : IsListColouring G L β) :
    ∃ m c, IsRecolouring G L α β m c ∧ ∀ v, (recolourings m c v : ℝ) ≤ polyBound ε := by
  obtain ⟨ρ, h1, h2, h3⟩ := exists_radius hε
  obtain ⟨l, a1, a2, a3⟩ := rec_of_sparse G L hε h1 h2 Finset.univ (fun v _ => hL v)
    (fun U _ => hmad.sum_dg U) α β (proper_univ.mpr hα) (proper_univ.mpr hβ)
  obtain ⟨m, c, hc, hn⟩ := exists_recolouring l α hα a1
  have h4 : run α l = β := funext fun v => a2 v (Finset.mem_univ v)
  rw [h4] at hc
  exact ⟨m, c, hc, fun v => le_trans (by exact_mod_cast (hn v).trans (a3 v)) h3⟩

/-- The length of a recolouring sequence is the total number of recolourings. -/
theorem IsRecolouring.length [Fintype V] {G : SimpleGraph V} {L : V → Finset C} {α β : V → C}
    {m : ℕ} {c : ℕ → V → C} (h : IsRecolouring G L α β m c) :
    m = ∑ v, recolourings m c v := by
  unfold recolourings
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ i ∈ Finset.range m, ∑ v, (if c i v ≠ c (i + 1) v then 1 else 0) = 1 := by
    intro i hi
    obtain ⟨x, hx, hu⟩ := h.step i (Finset.mem_range.mp hi)
    rw [← Finset.card_filter, Finset.card_eq_one]
    refine ⟨x, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hv => hu v hv, fun hv => by rw [hv]; exact hx⟩
  rw [Finset.sum_congr rfl this]; simp

/-- **Diameter corollary**: any two proper `L`-colourings are at distance at most
`P(1/ε) |V|`. -/
theorem diameter_bound [Fintype V] (G : SimpleGraph V) (L : V → Finset C) {ε : ℝ}
    (hε : 0 < ε) (hmad : MadLE G (15 / 4 - ε)) (hL : ∀ v, 6 ≤ (L v).card) (α β : V → C)
    (hα : IsListColouring G L α) (hβ : IsListColouring G L β) :
    ∃ m c, IsRecolouring G L α β m c ∧ (m : ℝ) ≤ polyBound ε * Fintype.card V := by
  obtain ⟨m, c, hc, hn⟩ := list_recolouring G L hε hmad hL α β hα hβ
  refine ⟨m, c, hc, ?_⟩
  have h1 : (m : ℝ) = ∑ v, (recolourings m c v : ℝ) := by exact_mod_cast hc.length
  rw [h1]
  refine (Finset.sum_le_sum fun v _ => hn v).trans ?_
  simp [mul_comm]

/-- **Polynomial form**: at most `16000 (1 + 1/(3ε))^4` recolourings per vertex. -/
theorem list_recolouring_poly [Fintype V] (G : SimpleGraph V) (L : V → Finset C) {ε : ℝ}
    (hε : 0 < ε) (hmad : MadLE G (15 / 4 - ε)) (hL : ∀ v, 6 ≤ (L v).card) (α β : V → C)
    (hα : IsListColouring G L α) (hβ : IsListColouring G L β) :
    ∃ m c, IsRecolouring G L α β m c ∧
      ∀ v, (recolourings m c v : ℝ) ≤ 16000 * (1 + 1 / (3 * ε)) ^ 4 := by
  obtain ⟨m, c, hc, hn⟩ := list_recolouring G L hε hmad hL α β hα hβ
  exact ⟨m, c, hc, fun v => (hn v).trans (polyBound_le hε)⟩

end ColourFormal

#print axioms ColourFormal.rec_of_sparse
#print axioms ColourFormal.MadLE
#print axioms ColourFormal.IsListColouring
#print axioms ColourFormal.IsRecolouring
#print axioms ColourFormal.recolourings
#print axioms ColourFormal.proper_univ
#print axioms ColourFormal.exists_recolouring
#print axioms ColourFormal.MadLE.sum_dg
#print axioms ColourFormal.list_recolouring
#print axioms ColourFormal.IsRecolouring.length
#print axioms ColourFormal.diameter_bound
#print axioms ColourFormal.list_recolouring_poly
