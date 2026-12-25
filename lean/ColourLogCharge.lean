import ColourLogActive

/-! Section 4: the discharging inequality. The weight sent to weak 3-vertices is taken to be 2
instead of 3/2, which keeps everything integral and only helps. -/
namespace ColourFormal
open Classical
variable {V : Type*} {G : SimpleGraph V} {W : Finset V}

/-- Structural facts about the subgraph induced by `W` needed for discharging. -/
structure Local (G : SimpleGraph V) (W : Finset V) : Prop where
  minDeg : ∀ v ∈ W, 3 ≤ dg G W v
  three : ∀ v ∈ W, dg G W v = 3 → t3 G W v ≤ 1
  star : ∀ v, VWeak G W v → ∀ u ∈ nb G W v, ¬ Weak G W u
  center : ∀ v, VWeak G W v → ∀ u ∈ nb G W v, ¬ VWeak G W u

/-- charge sent to `u` by each neighbour of degree at least 4 -/
noncomputable def wt (G : SimpleGraph V) (W : Finset V) (u : V) : ℕ :=
  if Weak G W u ∨ VWeak G W u then 2 else if dg G W u = 3 then 1 else 0

/-- number of neighbours of degree at least 4 -/
noncomputable def big (G : SimpleGraph V) (W : Finset V) (u : V) : ℕ :=
  ((nb G W u).filter (fun x => 4 ≤ dg G W x)).card

theorem sum_send : ∑ v ∈ W, (if 4 ≤ dg G W v then ∑ u ∈ nb G W v, wt G W u else 0) =
    ∑ u ∈ W, wt G W u * big G W u := by
  unfold big nb
  simp only [Finset.card_filter, Finset.sum_filter, Finset.mul_sum]
  have h : ∀ v ∈ W, (if 4 ≤ dg G W v then ∑ u ∈ W, (if G.Adj v u then wt G W u else 0) else 0) =
      ∑ u ∈ W, if 4 ≤ dg G W v ∧ G.Adj v u then wt G W u else 0 := by
    intro v _
    by_cases h : 4 ≤ dg G W v <;> simp [h]
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h1 : 4 ≤ dg G W v <;> by_cases h2 : G.Adj v u <;> simp [h1, h2, G.adj_comm u v]

theorem big_add_t3 (hδ : ∀ v ∈ W, 3 ≤ dg G W v) (u : V) : big G W u + t3 G W u = dg G W u := by
  unfold big t3
  change _ = (nb G W u).card
  rw [← Finset.card_filter_add_card_filter_not (s := nb G W u) (fun x => 4 ≤ dg G W x)]
  congr 2
  refine Finset.filter_congr fun x hx => ?_
  have := hδ x (mem_nb.mp hx).1
  omega

theorem send_core (hδ : ∀ v ∈ W, 3 ≤ dg G W v) (v : V) :
    ∑ u ∈ nb G W v, wt G W u + dred G W v + dQ G W v = 2 * dg G W v := by
  have h1 : dQ G W v = ((nb G W v).filter (fun u => u ∈ core G W)).card := by
    unfold dQ dg
    congr 1; ext u
    simp only [Finset.mem_filter, mem_nb]
    exact ⟨fun h => ⟨⟨core_sub h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [h1]
  unfold dred
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Nat.mul_comm]
  unfold dg
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huW := (mem_nb.mp hu).1
  have h3 := hδ u huW
  by_cases hw : Weak G W u ∨ VWeak G W u
  · have h4 : ¬ (¬ Weak G W u ∧ ¬ VWeak G W u) := by tauto
    have h5 : u ∉ core G W := fun h => h4 (core_not_weak h)
    simp only [wt, hw, h4, h5, ite_true, ite_false]
  · have h4 : ¬ Weak G W u ∧ ¬ VWeak G W u := by tauto
    by_cases h6 : dg G W u = 3
    · have h5 : u ∉ core G W := fun h => by
        have := (Finset.mem_filter.mp h).2.1; omega
      simp [wt, h4, h5, h6]
    · have h5 : u ∈ core G W := Finset.mem_filter.mpr ⟨huW, by omega, h4.2⟩
      simp [wt, h4, h5, h6]

/-- **Lemma 8** (discharging). -/
theorem charge (h : Local G W) :
    ∑ v ∈ core G W, ch G W v ≤ ∑ v ∈ W, (4 * (dg G W v : ℤ) - 15) := by
  have key : ∀ v ∈ W, (if v ∈ core G W then ch G W v else 0) ≤ (4 * (dg G W v : ℤ) - 15) -
      ((if 4 ≤ dg G W v then ∑ u ∈ nb G W v, wt G W u else 0 : ℕ) : ℤ) +
      ((wt G W v * big G W v : ℕ) : ℤ) := by
    intro v hv
    have h1 := big_add_t3 h.minDeg v
    have h3 := h.minDeg v hv
    by_cases hc : v ∈ core G W
    · have h4 := (Finset.mem_filter.mp hc).2.1
      have h2 := send_core h.minDeg v
      simp only [hc, h4, ite_true]
      unfold ch; omega
    by_cases hvw : VWeak G W v
    · have h4 : ∑ u ∈ nb G W v, wt G W u = t3 G W v := by
        unfold t3
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun u hu => ?_
        have := h.star v hvw u hu
        have := h.center v hvw u hu
        simp [wt, *]
      have h5 : wt G W v = 2 := by simp [wt, hvw]
      have h6 := hvw.2.1
      have h7 := hvw.2.2
      simp only [hc, ite_false, h4, h5, h6, h7]
      have : big G W v = 1 := by omega
      rw [this]; norm_num
    · have h4 : dg G W v = 3 := by
        by_contra h5
        exact hc (Finset.mem_filter.mpr ⟨hv, by omega, hvw⟩)
      have h5 := h.three v hv h4
      have h6 : 3 ≤ wt G W v * big G W v := by
        by_cases hw : Weak G W v
        · have : wt G W v = 2 := by simp [wt, hw]
          rw [this]; omega
        · have h7 : t3 G W v = 0 := by
            unfold t3
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu h8
            exact hw ⟨hv, h4, u, hu, h8⟩
          have : wt G W v = 1 := by simp [wt, hw, hvw, h4]
          rw [this]; omega
      have h7 : ¬ (4 ≤ dg G W v) := by omega
      simp only [hc, h7, ite_false]
      rw [h4]; push_cast at h6 ⊢; omega
  have h1 := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
  have h2 : ∑ v ∈ W, (if v ∈ core G W then ch G W v else 0) = ∑ v ∈ core G W, ch G W v := by
    rw [← Finset.sum_filter]
    congr 1
    ext v; simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨core_sub h, h⟩⟩
  have h3 := congrArg (Nat.cast (R := ℤ)) (sum_send (G := G) (W := W))
  push_cast at h1 h3
  rw [h2] at h1
  linarith

end ColourFormal

#print axioms ColourFormal.Local
#print axioms ColourFormal.wt
#print axioms ColourFormal.big
#print axioms ColourFormal.sum_send
#print axioms ColourFormal.big_add_t3
#print axioms ColourFormal.send_core
#print axioms ColourFormal.charge
