import ColourLogCost
import ColourLogDischargeArith
import ColourLogCharge
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

/-! Section 4: static discharging weighted by the cost of a configuration.
`μ` stands for `(2/3)^(1/5)` and `τ = μ^(T-3)` is the truncation error. -/
namespace ColourFormal
open Classical
variable {V : Type*}

/-- value of an arc: `μ^(cost - 4)` if its cost is at most `T`, else `0` -/
noncomputable def gv (G : SimpleGraph V) (W : Finset V) (μ : ℝ) (T : ℕ) (v w : V) : ℝ :=
  if h : ∃ c, c ≤ T ∧ Wit G W c v w then μ ^ (Nat.find h - 4) else 0

variable {G : SimpleGraph V} {W : Finset V} {μ : ℝ} {T : ℕ}

theorem gv_nonneg (h0 : 0 < μ) (v w : V) : 0 ≤ gv G W μ T v w := by
  unfold gv; split_ifs <;> positivity

theorem gv_le_one (h0 : 0 < μ) (h1 : μ ≤ 1) (v w : V) : gv G W μ T v w ≤ 1 := by
  unfold gv; split_ifs
  · exact pow_le_one₀ h0.le h1
  · norm_num

theorem gv_wit {v w : V} (h : gv G W μ T v w ≠ 0) :
    ∃ c ≤ T, Wit G W c v w ∧ gv G W μ T v w = μ ^ (c - 4) := by
  unfold gv at h ⊢
  split_ifs at h ⊢ with h1
  · exact ⟨_, (Nat.find_spec h1).1, (Nat.find_spec h1).2, rfl⟩
  · exact absurd rfl h

theorem le_gv (h0 : 0 < μ) (h1 : μ ≤ 1) {c : ℕ} {v w : V} (h : Wit G W c v w) :
    μ ^ (c - 4) - μ ^ (T - 3) ≤ gv G W μ T v w := by
  by_cases hc : c ≤ T
  · have h2 : ∃ c, c ≤ T ∧ Wit G W c v w := ⟨c, hc, h⟩
    have h3 : gv G W μ T v w = μ ^ (Nat.find h2 - 4) := by unfold gv; rw [dite_eq_left h2]
    have h4 := Nat.find_min' h2 ⟨hc, h⟩
    have h5 : μ ^ (c - 4) ≤ μ ^ (Nat.find h2 - 4) :=
      pow_le_pow_of_le_one h0.le h1 (by omega)
    have h6 : 0 ≤ μ ^ (T - 3) := by positivity
    rw [h3]; linarith
  · have h5 : μ ^ (c - 4) ≤ μ ^ (T - 3) := pow_le_pow_of_le_one h0.le h1 (by omega)
    have := gv_nonneg (G := G) (W := W) (T := T) h0 v w
    linarith

theorem gv_base (hT : 4 ≤ T) {v w : V} (h : Wit G W 4 v w) :
    gv G W μ T v w = 1 := by
  have h2 : ∃ c, c ≤ T ∧ Wit G W c v w := ⟨4, hT, h⟩
  have h4 := Nat.find_min' h2 ⟨hT, h⟩
  unfold gv
  rw [dite_eq_left h2, show Nat.find h2 - 4 = 0 by omega, pow_zero]

/-- Type 3: an outgoing arc is worth at least `2/3` of any other incoming arc, up to `τ`. -/
theorem gv_three (h0 : 0 < μ) (h1 : μ ≤ 1) (h5 : μ ^ 5 = 2 / 3) {v w y : V}
    (hv : v ∈ core G W) (hw : w ∈ core G W) (hvw : G.Adj v w) (h4 : dred G W v ≤ 4)
    (h7 : dred G W v + dQ G W v ≤ 7) (h2 : dred G W v ≤ dQ G W v + 1) (hy : y ≠ w) :
    2 / 3 * gv G W μ T y v - μ ^ (T - 3) ≤ gv G W μ T v w := by
  by_cases h : gv G W μ T y v = 0
  · have h6 : 0 ≤ μ ^ (T - 3) := by positivity
    have := gv_nonneg (G := G) (W := W) (T := T) h0 v w
    rw [h]; linarith
  · obtain ⟨c, _, h8, h9⟩ := gv_wit h
    have a1 := le_gv (T := T) h0 h1 (Wit.three hv hw hvw h4 h7 h2 hy h8)
    have a2 : μ ^ (c - 4 + 5) ≤ μ ^ (c + 2 - 4) := pow_le_pow_of_le_one h0.le h1 (by omega)
    rw [pow_add, h5] at a2
    rw [h9]; linarith

/-- Type 4: values multiply. -/
theorem gv_four (h0 : 0 < μ) (h1 : μ ≤ 1) (h5 : μ ^ 5 = 2 / 3) {v w y z : V}
    (hv : v ∈ core G W) (hw : w ∈ core G W) (hvw : G.Adj v w) (h4 : dred G W v ≤ 4)
    (h8 : dred G W v + dQ G W v ≤ 8) (h2 : dred G W v ≤ dQ G W v) (hy : y ≠ w) (hz : z ≠ w)
    (hyz : y ≠ z) :
    2 / 3 * (gv G W μ T y v * gv G W μ T z v) - μ ^ (T - 3) ≤ gv G W μ T v w := by
  have h6 : 0 ≤ μ ^ (T - 3) := by positivity
  have h7 := gv_nonneg (G := G) (W := W) (T := T) h0 v w
  by_cases h : gv G W μ T y v = 0
  · rw [h]; linarith
  by_cases h' : gv G W μ T z v = 0
  · rw [h']; linarith
  obtain ⟨c, _, a1, a2⟩ := gv_wit h
  obtain ⟨c', _, b1, b2⟩ := gv_wit h'
  have a3 := le_gv (T := T) h0 h1 (Wit.four hv hw hvw h4 h8 h2 hy hz hyz a1 b1)
  have a4 : μ ^ ((c - 4) + (c' - 4) + 5) ≤ μ ^ (c + c' + 1 - 4) :=
    pow_le_pow_of_le_one h0.le h1 (by omega)
  rw [pow_add, pow_add, h5] at a4
  rw [a2, b2]; linarith

/-- **Lemma E**: the surplus of a core vertex is at least `-4τ`. -/
theorem surplus (h0 : 0 < μ) (h1 : μ ≤ 1) (h5 : μ ^ 5 = 2 / 3) (hT : 4 ≤ T)
    (hδ : ∀ v ∈ W, 3 ≤ dg G W v) (hS : NoLight G W T) {v : V} (hv : v ∈ core G W) :
    -(4 * μ ^ (T - 3)) ≤ (ch G W v : ℝ) + ∑ w ∈ nb G (core G W) v, gv G W μ T v w -
      ∑ w ∈ nb G (core G W) v, gv G W μ T w v := by
  have hτ : 0 ≤ μ ^ (T - 3) := by positivity
  have hg0 : ∀ x y, 0 ≤ gv G W μ T x y := gv_nonneg h0
  have hg1 : ∀ x y, gv G W μ T x y ≤ 1 := gv_le_one h0 h1
  have hq := dQ_le_dred (G := G) (W := W) v
  have hr := dred_le_dg (G := G) (W := W) v
  have hd : 4 ≤ dg G W v := (Finset.mem_filter.mp hv).2.1
  have hn1 := dQ_ne_one hδ hv
  have hcard : (nb G (core G W) v).card = dQ G W v := rfl
  have hout0 : 0 ≤ ∑ w ∈ nb G (core G W) v, gv G W μ T v w :=
    Finset.sum_nonneg fun w _ => hg0 v w
  -- the in-sum is at most the number of active entering arcs
  have hinA : ∑ w ∈ nb G (core G W) v, gv G W μ T w v ≤
      (((nb G (core G W) v).filter (fun x => ∃ c ≤ T, Wit G W c x v)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with h
    · exact hg1 w v
    · by_contra h2
      push Not at h2
      obtain ⟨c, h3, h4, _⟩ := gv_wit h2.ne'
      exact h ⟨c, h3, h4⟩
  by_cases hlow : dred G W v ≤ 4
  swap
  · have h2 : ((nb G (core G W) v).filter (fun x => ∃ c ≤ T, Wit G W c x v)).card ≤ dQ G W v :=
      Finset.card_filter_le _ _
    have h3 : (dQ G W v : ℤ) ≤ ch G W v := by unfold ch; omega
    have h4 : (dQ G W v : ℝ) ≤ ch G W v := by exact_mod_cast h3
    have h6 : (((nb G (core G W) v).filter (fun x => ∃ c ≤ T, Wit G W c x v)).card : ℝ) ≤
      dQ G W v := by exact_mod_cast h2
    linarith
  have hD := hS.in_le hT hv hlow
  have hzero : ∀ X ⊆ nb G (core G W) v, dred G W v + dQ G W v < X.card + 5 →
      ∃ x ∈ X, gv G W μ T x v = 0 := by
    intro X hX hXc
    by_contra h
    push Not at h
    have : X.card ≤ ((nb G (core G W) v).filter (fun x => ∃ c ≤ T, Wit G W c x v)).card :=
      Finset.card_le_card fun x hx => Finset.mem_filter.mpr ⟨hX hx, by
        obtain ⟨c, h3, h4, _⟩ := gv_wit (h x hx)
        exact ⟨c, h3, h4⟩⟩
    omega
  by_cases hb : dred G W v + dQ G W v ≤ 6
  · have h2 : ∑ w ∈ nb G (core G W) v, gv G W μ T v w = dQ G W v := by
      rw [Finset.sum_congr rfl fun w hw => gv_base hT
        (Wit.base hv (mem_nb.mp hw).1 (mem_nb.mp hw).2 hlow hb)]
      simp [hcard]
    rw [h2]
    have h3 : (((nb G (core G W) v).filter (fun x => ∃ c ≤ T, Wit G W c x v)).card : ℤ) ≤
        ch G W v + dQ G W v := by unfold ch; omega
    have h4 : (((nb G (core G W) v).filter (fun x => ∃ c ≤ T, Wit G W c x v)).card : ℝ) ≤
        ch G W v + dQ G W v := by exact_mod_cast h3
    linarith
  by_cases h3 : dQ G W v = 3
  · have hr4 : dred G W v = 4 := by omega
    have hch : (0 : ℝ) ≤ ch G W v := by
      have : (0 : ℤ) ≤ ch G W v := by unfold ch; omega
      exact_mod_cast this
    obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp (hcard.trans h3)
    have key : ∀ x ∈ nb G (core G W) v, ∀ y, y ≠ x →
        2 / 3 * gv G W μ T y v - μ ^ (T - 3) ≤ gv G W μ T v x := fun x hx y hy =>
      gv_three h0 h1 h5 hv (mem_nb.mp hx).1 (mem_nb.mp hx).2 hlow (by omega) (by omega) hy
    obtain ⟨z, hz, hz0⟩ := hzero _ subset_rfl (by omega)
    rw [he] at hz key ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz key
    have := type3 hτ (hg0 a v) (hg0 b v) (hg0 c v)
      (by rcases hz with rfl | rfl | rfl <;> simp [hz0])
      (key a (by simp) b hab.symm) (key a (by simp) c hac.symm)
      (key b (by simp) a hab) (key b (by simp) c hbc.symm)
      (key c (by simp) a hac) (key c (by simp) b hbc)
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    linarith
  · have h4 : dQ G W v = 4 := by omega
    have hch : (1 : ℝ) ≤ ch G W v := by
      have : (1 : ℤ) ≤ ch G W v := by unfold ch; omega
      exact_mod_cast this
    have key : ∀ x ∈ nb G (core G W) v, ∀ y z, y ≠ x → z ≠ x → y ≠ z →
        2 / 3 * (gv G W μ T y v * gv G W μ T z v) - μ ^ (T - 3) ≤ gv G W μ T v x :=
      fun x hx y z hy hz hyz =>
      gv_four h0 h1 h5 hv (mem_nb.mp hx).1 (mem_nb.mp hx).2 hlow (by omega) (by omega) hy hz hyz
    obtain ⟨d, hd, hd0⟩ := hzero _ subset_rfl (by omega)
    have hc3 : ((nb G (core G W) v).erase d).card = 3 := by
      have := Finset.card_erase_add_one hd; omega
    obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp hc3
    have hm : ∀ x, x ∈ ({a, b, c} : Finset V) → x ≠ d ∧ x ∈ nb G (core G W) v := by
      intro x hx; rw [← he] at hx; exact Finset.mem_erase.mp hx
    obtain ⟨had, ha⟩ := hm a (by simp)
    obtain ⟨hbd, hb⟩ := hm b (by simp)
    obtain ⟨hcd, hc⟩ := hm c (by simp)
    have := type4_three (hg0 a v) (hg0 b v) (hg0 c v) (hg1 a v) (hg1 b v) (hg1 c v)
      (key a ha b c hab.symm hac.symm hbc) (key b hb a c hab hbc.symm hac)
      (key c hc a b hac hbc hab) (key d hd a b had hbd hab) (key d hd a c had hcd hac)
      (key d hd b c hbd hcd hbc)
    rw [← Finset.add_sum_erase _ _ hd, ← Finset.add_sum_erase _ (fun w => gv G W μ T w v) hd, he,
      Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, hd0]
    linarith

/-- Every arc leaves one vertex and enters one. -/
theorem sum_gv : ∑ v ∈ core G W, ∑ w ∈ nb G (core G W) v, gv G W μ T v w =
    ∑ v ∈ core G W, ∑ w ∈ nb G (core G W) v, gv G W μ T w v := by
  unfold nb
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [G.adj_comm]

/-- **The counting theorem, weighted form.** A nonempty graph of average degree at most
`15/4 - ε` with the local structure has a support subgraph of weight at most `4T + 4`, once
`(2/3)^((T-3)/5) < ε`. -/
theorem exists_light (h0 : 0 < μ) (h1 : μ ≤ 1) (h5 : μ ^ 5 = 2 / 3) (hT : 4 ≤ T)
    (h : Local G W) (hW : W.Nonempty) {ε : ℝ}
    (hmad : (∑ v ∈ W, dg G W v : ℕ) ≤ (15 / 4 - ε) * (W.card : ℝ)) (hε : μ ^ (T - 3) < ε) :
    ∃ S r ρ, Support G W S r ρ ∧ ∑ v ∈ S, wgt G W v ≤ 4 * T + 4 := by
  by_contra hcon
  have hS : NoLight G W T := by
    intro S r ρ h2
    by_contra h3
    exact hcon ⟨S, r, ρ, h2, by omega⟩
  have hn : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hsum : ((∑ v ∈ W, (4 * (dg G W v : ℤ) - 15) : ℤ) : ℝ) =
      4 * ((∑ v ∈ W, dg G W v : ℕ) : ℝ) - 15 * W.card := by
    push_cast
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp; ring
  have hc : ((∑ v ∈ core G W, ch G W v : ℤ) : ℝ) ≤
      ((∑ v ∈ W, (4 * (dg G W v : ℤ) - 15) : ℤ) : ℝ) := by exact_mod_cast charge h
  rw [hsum] at hc
  push_cast at hc hmad
  have hs := Finset.sum_le_sum fun v (hv : v ∈ core G W) => surplus h0 h1 h5 hT h.minDeg hS hv
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_gv, Finset.sum_const, nsmul_eq_mul] at hs
  have h2 : ((core G W).card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_le_card core_sub
  have h3 : 0 ≤ μ ^ (T - 3) := by positivity
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h6 := mul_lt_mul_of_pos_left hε hn
  linarith

end ColourFormal

#print axioms ColourFormal.gv
#print axioms ColourFormal.gv_nonneg
#print axioms ColourFormal.gv_le_one
#print axioms ColourFormal.gv_wit
#print axioms ColourFormal.le_gv
#print axioms ColourFormal.gv_base
#print axioms ColourFormal.gv_three
#print axioms ColourFormal.gv_four
#print axioms ColourFormal.surplus
#print axioms ColourFormal.sum_gv
#print axioms ColourFormal.exists_light
