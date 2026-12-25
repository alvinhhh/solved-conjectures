import ColourLogWithin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sections 3 and 5: support subgraphs, active arcs, the in-degree bound, Lemma 9. -/
namespace ColourFormal
open Classical
variable {V : Type*} (G : SimpleGraph V) (W : Finset V)

/-- number of 3-neighbours -/
noncomputable def t3 (v : V) : ℕ := ((nb G W v).filter (fun u => dg G W u = 3)).card
/-- a 3-vertex with a 3-neighbour -/
def Weak (v : V) : Prop := v ∈ W ∧ dg G W v = 3 ∧ ∃ u ∈ nb G W v, dg G W u = 3
/-- a 4-vertex with exactly three 3-neighbours -/
def VWeak (v : V) : Prop := v ∈ W ∧ dg G W v = 4 ∧ t3 G W v = 3
/-- the core `Q` -/
noncomputable def core : Finset V := W.filter (fun v => 4 ≤ dg G W v ∧ ¬ VWeak G W v)
/-- reduced degree -/
noncomputable def dred (v : V) : ℕ :=
  ((nb G W v).filter (fun u => ¬ Weak G W u ∧ ¬ VWeak G W u)).card
/-- degree into the core -/
noncomputable def dQ (v : V) : ℕ := dg G (core G W) v

/-- Support subgraph of radius at most `ρ` at `r`; the condition `d_S ≥ need` is written
`d_red + d_Q ≤ d_S + 5`. -/
structure Support (S : Finset V) (r : V) (ρ : ℕ) : Prop where
  sub : S ⊆ core G W
  mem : r ∈ S
  conn : ∀ v ∈ S, ∃ i ≤ ρ, Within G S r i v
  low : ∀ v ∈ S, dred G W v ≤ 4
  deg : ∀ v ∈ S, dred G W v + dQ G W v ≤ dg G S v + 5
  root : dred G W r + dQ G W r + 1 ≤ dg G S r + 5

/-- Active arcs after `t` rounds. -/
def Act : ℕ → V → V → Prop
  | 0, _, _ => False
  | t + 1, v, w => v ∈ core G W ∧ w ∈ core G W ∧ G.Adj v w ∧ dred G W v ≤ 4 ∧
      dred G W v + dQ G W v ≤ ((nb G (core G W) v).filter (fun x => x ≠ w ∧ Act t x v)).card + 6

/-- number of active arcs into `v` -/
noncomputable def inA (t : ℕ) (v : V) : ℕ :=
  ((nb G (core G W) v).filter (fun x => Act G W t x v)).card
/-- number of active arcs out of `v` -/
noncomputable def outA (t : ℕ) (v : V) : ℕ :=
  ((nb G (core G W) v).filter (fun x => Act G W t v x)).card
/-- number of active arcs -/
noncomputable def numA (t : ℕ) : ℕ := ∑ v ∈ core G W, outA G W t v

/-- lower bound for the final charge -/
noncomputable def ch (v : V) : ℤ := 2 * dg G W v + dred G W v + dQ G W v - 15

variable {G W}

theorem Act.core_left {t : ℕ} {v w : V} (h : Act G W t v w) : v ∈ core G W := by
  cases t with
  | zero => exact h.elim
  | succ t => exact h.1

theorem glue {t : ℕ} (ih : ∀ v w, Act G W t v w → ∃ U ⊆ core G W, v ∈ U ∧
      (∀ u ∈ U, ∃ i, i + 1 ≤ t ∧ Within G U v i u) ∧ (∀ u ∈ U, dred G W u ≤ 4) ∧
      (∀ u ∈ U, u ≠ v → dred G W u + dQ G W u ≤ dg G U u + 5) ∧
      dred G W v + dQ G W v ≤ ((nb G U v).filter (fun x => x ≠ w)).card + 6)
    {v : V} (hv : v ∈ core G W) (hlow : dred G W v ≤ 4) (X : Finset V)
    (hX : ∀ x ∈ X, G.Adj v x ∧ Act G W t x v) :
    ∃ U ⊆ core G W, v ∈ U ∧ X ⊆ U ∧ (∀ u ∈ U, ∃ i ≤ t, Within G U v i u) ∧
      (∀ u ∈ U, dred G W u ≤ 4) ∧
      (∀ u ∈ U, u ≠ v → dred G W u + dQ G W u ≤ dg G U u + 5) := by
  have h1 : ∀ x, x ∈ X → _ := fun x hx => ih x v (hX x hx).2
  choose! U hU using h1
  have hsub : ∀ x ∈ X, U x ⊆ insert v (X.biUnion U) := fun x hx u hu =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hx, hu⟩)
  have hvU : v ∈ insert v (X.biUnion U) := Finset.mem_insert_self _ _
  have hcases : ∀ u ∈ insert v (X.biUnion U), u = v ∨ ∃ x ∈ X, u ∈ U x := by
    intro u hu; simpa using hu
  refine ⟨insert v (X.biUnion U), ?_, hvU, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases hcases u hu with rfl | ⟨x, hx, hux⟩
    · exact hv
    · exact (hU x hx).1 hux
  · intro x hx; exact hsub x hx (hU x hx).2.1
  · intro u hu
    rcases hcases u hu with rfl | ⟨x, hx, hux⟩
    · exact ⟨0, Nat.zero_le _, .root hvU⟩
    · obtain ⟨i, hi, hw⟩ := (hU x hx).2.2.1 u hux
      have h2 : Within G (insert v (X.biUnion U)) v 1 x :=
        .step (.root hvU) (hsub x hx (hU x hx).2.1) (hX x hx).1
      exact ⟨1 + i, by omega, h2.trans (hw.mono (hsub x hx))⟩
  · intro u hu
    rcases hcases u hu with rfl | ⟨x, hx, hux⟩
    · exact hlow
    · exact (hU x hx).2.2.2.1 u hux
  · intro u hu huv
    rcases hcases u hu with rfl | ⟨x, hx, hux⟩
    · exact absurd rfl huv
    · by_cases h3 : u = x
      · subst h3
        have h4 := (hU u hx).2.2.2.2.2
        have h5 : insert v ((nb G (U u) u).filter (fun x => x ≠ v)) ⊆
            nb G (insert v (X.biUnion U)) u := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_filter, mem_nb] at hz
          rw [mem_nb]
          rcases hz with rfl | hz
          · exact ⟨hvU, (hX u hx).1.symm⟩
          · exact ⟨hsub u hx hz.1.1, hz.1.2⟩
        have h6 := Finset.card_le_card h5
        rw [Finset.card_insert_of_notMem (by simp)] at h6
        unfold dg; omega
      · have h4 := (hU x hx).2.2.2.2.1 u hux h3
        have := dg_mono G (hsub x hx) u
        omega

theorem arcTree (t : ℕ) : ∀ v w, Act G W t v w → ∃ U ⊆ core G W, v ∈ U ∧
      (∀ u ∈ U, ∃ i, i + 1 ≤ t ∧ Within G U v i u) ∧ (∀ u ∈ U, dred G W u ≤ 4) ∧
      (∀ u ∈ U, u ≠ v → dred G W u + dQ G W u ≤ dg G U u + 5) ∧
      dred G W v + dQ G W v ≤ ((nb G U v).filter (fun x => x ≠ w)).card + 6 := by
  induction t with
  | zero => intro v w h; exact h.elim
  | succ t ih =>
    intro v w h
    obtain ⟨hv, hw, hvw, hlow, hcard⟩ := h
    obtain ⟨U, h1, h2, h3, h4, h5, h6⟩ := glue ih hv hlow
      ((nb G (core G W) v).filter (fun x => x ≠ w ∧ Act G W t x v)) (by
        intro x hx
        rw [Finset.mem_filter, mem_nb] at hx
        exact ⟨hx.1.2, hx.2.2⟩)
    refine ⟨U, h1, h2, ?_, h5, h6, ?_⟩
    · intro u hu
      obtain ⟨i, hi, hw⟩ := h4 u hu
      exact ⟨i, by omega, hw⟩
    · refine hcard.trans (Nat.add_le_add_right (Finset.card_le_card ?_) 6)
      intro x hx
      have hxU := h3 hx
      rw [Finset.mem_filter, mem_nb] at hx ⊢
      exact ⟨⟨hxU, hx.1.2⟩, hx.2.1⟩

/-- **In-degree bound.** Without support subgraphs of radius `≤ ρ`, `i_t(v) ≤ need(v)`. -/
theorem inA_le {ρ t : ℕ} (hS : ∀ S r, ¬ Support G W S r ρ) (ht : t ≤ ρ) {v : V}
    (hv : v ∈ core G W) (hlow : dred G W v ≤ 4) :
    inA G W t v + 5 ≤ dred G W v + dQ G W v := by
  by_contra hcon
  obtain ⟨U, h1, h2, h3, h4, h5, h6⟩ := glue (arcTree t) hv hlow
    ((nb G (core G W) v).filter (fun x => Act G W t x v)) (by
      intro x hx
      rw [Finset.mem_filter, mem_nb] at hx
      exact ⟨hx.1.2, hx.2⟩)
  have h7 : inA G W t v ≤ dg G U v := by
    refine Finset.card_le_card ?_
    intro x hx
    have := h3 hx
    rw [Finset.mem_filter, mem_nb] at hx
    exact mem_nb.mpr ⟨this, hx.1.2⟩
  refine hS U v ⟨h1, h2, ?_, h5, ?_, by omega⟩
  · intro u hu
    obtain ⟨i, hi, hw⟩ := h4 u hu
    exact ⟨i, hi.trans ht, hw⟩
  · intro u hu
    by_cases huv : u = v
    · subst huv; omega
    · exact h6 u hu huv

theorem core_not_weak {v : V} (h : v ∈ core G W) : ¬ Weak G W v ∧ ¬ VWeak G W v := by
  rw [core, Finset.mem_filter] at h
  exact ⟨fun h1 => by have := h1.2.1; omega, h.2.2⟩

theorem core_sub : core G W ⊆ W := Finset.filter_subset _ _

theorem dQ_le_dred (v : V) : dQ G W v ≤ dred G W v := by
  refine Finset.card_le_card ?_
  intro u hu
  rw [mem_nb] at hu
  rw [Finset.mem_filter, mem_nb]
  exact ⟨⟨core_sub hu.1, hu.2⟩, core_not_weak hu.1⟩

theorem dred_le_dg (v : V) : dred G W v ≤ dg G W v := Finset.card_filter_le _ _

/-- A core vertex with `d = d_red = 4` does not have exactly one core neighbour. -/
theorem dQ_ne_one (hδ : ∀ v ∈ W, 3 ≤ dg G W v) {v : V} (hv : v ∈ core G W)
    (h4 : dg G W v = 4) (hr : dred G W v = 4) : dQ G W v ≠ 1 := by
  intro hq
  refine (core_not_weak hv).2 ⟨core_sub hv, h4, ?_⟩
  have hall : (nb G W v).filter (fun u => ¬ Weak G W u ∧ ¬ VWeak G W u) = nb G W v :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      unfold dred at hr; unfold dg at h4; omega)
  have h1 : (nb G W v).filter (fun u => dg G W u = 3) = nb G W v \ nb G (core G W) v := by
    ext u
    rw [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h3 => ?_⟩
      have := (Finset.mem_filter.mp (mem_nb.mp h3).1).2.1
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have h3 := h1
      rw [← hall, Finset.mem_filter] at h3
      by_contra h5
      have h6 := hδ u (mem_nb.mp h1).1
      exact h2 (mem_nb.mpr ⟨Finset.mem_filter.mpr ⟨(mem_nb.mp h1).1, by omega, h3.2.2⟩,
        (mem_nb.mp h1).2⟩)
  have h2 : nb G (core G W) v ⊆ nb G W v := Finset.filter_subset_filter _ core_sub
  unfold t3
  rw [h1, Finset.card_sdiff_of_subset h2]
  unfold dg at h4; unfold dQ dg at hq; omega

/-- **Lemma 9** (key lemma), both parts in one inequality:
`3 * slack_t(v) ≥ o_{t+1}(v) - o_1(v)`, where `o_1(v) = 0` if `need(v) ≥ 2` and
`o_{t+1}(v) = o_1(v)` if `need(v) ≤ 1`. -/
theorem slack (hδ : ∀ v ∈ W, 3 ≤ dg G W v) {t : ℕ} {v : V} (hv : v ∈ core G W)
    (hin : dred G W v ≤ 4 → inA G W t v + 5 ≤ dred G W v + dQ G W v) :
    (outA G W (t + 1) v : ℤ) - outA G W 1 v ≤
      3 * (ch G W v + outA G W (t + 1) v - inA G W t v) := by
  have hq := dQ_le_dred (G := G) (W := W) v
  have hr := dred_le_dg (G := G) (W := W) v
  have hd : 4 ≤ dg G W v := (Finset.mem_filter.mp hv).2.1
  have hi : inA G W t v ≤ dQ G W v := Finset.card_filter_le _ _
  have h1 := dQ_ne_one hδ hv
  by_cases hlow : dred G W v ≤ 4
  swap
  · have : outA G W (t + 1) v = 0 := by
      unfold outA
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hw; exact hlow hw.2.2.2.1
    unfold ch; omega
  have hi2 := hin hlow
  have herase : ∀ w, ((nb G (core G W) v).filter (fun x => x ≠ w ∧ Act G W t x v)) =
      ((nb G (core G W) v).filter (fun x => Act G W t x v)).erase w := by
    intro w; ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  have hactE : ∀ w ∈ nb G (core G W) v, (Act G W (t + 1) v w ↔
      dred G W v + dQ G W v ≤ inA G W t v - (if Act G W t w v then 1 else 0) + 6) := by
    intro w hw
    have h2 : (((nb G (core G W) v).filter (fun x => Act G W t x v)).erase w).card =
        inA G W t v - (if Act G W t w v then 1 else 0) := by
      rw [Finset.card_erase_eq_ite]
      simp only [Finset.mem_filter, hw, true_and]
      unfold inA; split_ifs <;> simp
    rw [← h2, ← herase]
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨hv, (mem_nb.mp hw).1, (mem_nb.mp hw).2, hlow, h⟩⟩
  have F1 : inA G W t v + 5 = dred G W v + dQ G W v → outA G W (t + 1) v = dQ G W v := by
    intro h
    unfold outA
    rw [Finset.filter_true_of_mem]
    · rfl
    · intro w hw; rw [hactE w hw]; split_ifs <;> omega
  have F2 : inA G W t v + 6 = dred G W v + dQ G W v →
      outA G W (t + 1) v + inA G W t v = dQ G W v := by
    intro h
    have h2 : outA G W (t + 1) v =
        ((nb G (core G W) v).filter (fun x => ¬ Act G W t x v)).card := by
      unfold outA
      congr 1
      refine Finset.filter_congr fun w hw => ?_
      rw [hactE w hw]
      by_cases h3 : Act G W t w v
      · have h4 : 0 < inA G W t v :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, h3⟩⟩
        simp only [h3, ite_true, not_true]; constructor
        · intro; omega
        · intro h; exact h.elim
      · simp only [h3, ite_false, not_false_eq_true, iff_true]; omega
    rw [h2, Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have F3 : inA G W t v + 7 ≤ dred G W v + dQ G W v → outA G W (t + 1) v = 0 := by
    intro h
    unfold outA
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw
    rw [hactE w hw]; split_ifs <;> omega
  have F4 : dred G W v + dQ G W v ≤ 6 → outA G W 1 v = dQ G W v := by
    intro h
    unfold outA
    rw [Finset.filter_true_of_mem]
    · rfl
    · intro w hw
      exact ⟨hv, (mem_nb.mp hw).1, (mem_nb.mp hw).2, hlow, by omega⟩
  unfold ch
  omega

theorem sum_inA (t : ℕ) : ∑ v ∈ core G W, inA G W t v = numA G W t := by
  unfold numA inA outA nb
  simp only [Finset.filter_filter, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [G.adj_comm]

/-- One round of geometric growth: `N_{t+1} ≥ (3/2)(N_t + X)` with `N_t = |A_t| - |A_1|`,
`X = -Σ ch`. -/
theorem growth_step (hδ : ∀ v ∈ W, 3 ≤ dg G W v) {ρ t : ℕ}
    (hS : ∀ S r, ¬ Support G W S r ρ) (ht : t ≤ ρ) :
    3 * (((numA G W t : ℤ) - numA G W 1) - ∑ v ∈ core G W, ch G W v) ≤
      2 * ((numA G W (t + 1) : ℤ) - numA G W 1) := by
  have h := Finset.sum_le_sum fun v (hv : v ∈ core G W) =>
    slack hδ (t := t) hv (fun hlow => inA_le hS ht hv hlow)
  rw [← Finset.mul_sum] at h
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  have h1 : ∑ v ∈ core G W, (inA G W t v : ℤ) = numA G W t := by exact_mod_cast sum_inA (G := G) (W := W) t
  have h2 : ∀ s, ∑ v ∈ core G W, (outA G W s v : ℤ) = numA G W s := by
    intro s; unfold numA; push_cast; rfl
  rw [h1, h2, h2] at h
  linarith

theorem numA_le (t : ℕ) : numA G W t ≤ 4 * (core G W).card := by
  unfold numA
  rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hlow : dred G W v ≤ 4
  · exact (Finset.card_filter_le _ _).trans ((dQ_le_dred v).trans hlow)
  · have : outA G W t v = 0 := by
      unfold outA
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _ hw
      cases t with
      | zero => exact hw
      | succ t => exact hlow hw.2.2.2.1
    omega

end ColourFormal

#print axioms ColourFormal.t3
#print axioms ColourFormal.Weak
#print axioms ColourFormal.VWeak
#print axioms ColourFormal.core
#print axioms ColourFormal.dred
#print axioms ColourFormal.dQ
#print axioms ColourFormal.Support
#print axioms ColourFormal.Act
#print axioms ColourFormal.inA
#print axioms ColourFormal.outA
#print axioms ColourFormal.numA
#print axioms ColourFormal.ch
#print axioms ColourFormal.Act.core_left
#print axioms ColourFormal.glue
#print axioms ColourFormal.arcTree
#print axioms ColourFormal.inA_le
#print axioms ColourFormal.core_not_weak
#print axioms ColourFormal.core_sub
#print axioms ColourFormal.dQ_le_dred
#print axioms ColourFormal.dred_le_dg
#print axioms ColourFormal.dQ_ne_one
#print axioms ColourFormal.slack
#print axioms ColourFormal.sum_inA
#print axioms ColourFormal.growth_step
#print axioms ColourFormal.numA_le
