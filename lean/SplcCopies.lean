import SplcBids
import SplcReduction

/-! Averaging over replicated buyers and projects. Prices and funding may differ
among copies. The mean need not be affordable before it is rescaled. -/
noncomputable section
namespace ThresholdMarket

variable {V E C : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype C]

def meanLevel (z : Good V E → C → ℝ) (j : Good V E) :=
  (∑ l, z j l) / (Fintype.card C : ℝ)

def meanPrice (p : Person V E → C → Good V E → C → ℝ) (i : Person V E)
    (j : Good V E) := (∑ k, ∑ l, p i k j l) / (Fintype.card C : ℝ)

def repeatedValue (G : Graph V E) (i : Person V E) (z : Good V E → C → ℝ) :=
  ∑ j, ∑ l, value G i j (z j l)

def repeatedCost (p : Good V E → C → ℝ) (z : Good V E → C → ℝ) :=
  ∑ j, ∑ l, p j l * z j l

/-- Even the affordability and lower price requirements may be omitted here. -/
structure Copies (G : Graph V E) (e : ℝ) (z : Good V E → C → ℝ)
    (p : Person V E → C → Good V E → C → ℝ) : Prop where
  nonneg : ∀ i k j l, 0 ≤ p i k j l
  levels : ∀ j l, 0 ≤ z j l ∧ z j l ≤ (Fintype.card C : ℝ) * money V E
  total : (∑ j, ∑ l, z j l) ≤ (Fintype.card C : ℝ) * money V E + e
  upper : ∀ j l, (∑ i, ∑ k, p i k j l) ≤ 1
  demand : ∀ i k y, (∀ j l, 0 ≤ y j l ∧ y j l ≤ (Fintype.card C : ℝ) * money V E) →
    repeatedCost (p i k) y ≤ budget i → repeatedValue G i y ≤ repeatedValue G i z + e

/-- Tests on the mean levels and prices, before repairing affordability. -/
structure MeanTests (G : Graph V E) (δ : ℝ) (z : Good V E → ℝ)
    (p : Person V E → Good V E → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ p i j
  levels : ∀ j, 0 ≤ z j
  total : (∑ j, z j) ≤ money V E + δ
  upper : ∀ j, (∑ i, p i j) ≤ 1
  demand : ∀ i y, box (money V E) y → cost (p i) y ≤ budget i →
    util G i y ≤ util G i z + δ

def excess (N δ : ℝ) := (1 + N * R) * δ
def shrink (N δ : ℝ) := c / (c + excess N δ)

theorem MeanTests.price_le {G : Graph V E} {δ : ℝ} {z : Good V E → ℝ}
    {p : Person V E → Good V E → ℝ} (h : MeanTests G δ z p) (i : Person V E)
    (j : Good V E) : p i j ≤ 1 :=
  (Finset.single_le_sum (f := fun k => p k j) (fun k _ => h.nonneg k j)
    (Finset.mem_univ i)).trans (h.upper j)

end ThresholdMarket
end

noncomputable section
namespace ThresholdMarket

variable {V E C : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype C] [Nonempty C]
    {G : Graph V E} {e : ℝ} {z : Good V E → C → ℝ}
    {p : Person V E → C → Good V E → C → ℝ}

private theorem uniformSumDiv {J : Type} [Fintype J] (f : J → ℝ) (a : ℝ) :
    (∑ j, f j) / a = ∑ j, f j / a := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

omit [DecidableEq V] [Nonempty C] in
private theorem uniformCostSum (p : Person V E → C → Good V E → C → ℝ)
    (i : Person V E) (y : Good V E → ℝ) :
    (∑ k, repeatedCost (p i k) (fun j _ => y j)) / (Fintype.card C : ℝ) =
      cost (meanPrice p i) y := by
  unfold repeatedCost cost meanPrice
  rw [Finset.sum_comm]
  simp only [uniformSumDiv, Finset.sum_mul, div_mul_eq_mul_div]

omit [DecidableEq V] in
private theorem uniformAffordable (i : Person V E) (y : Good V E → ℝ)
    (hy : cost (meanPrice p i) y ≤ budget i) :
    ∃ k, repeatedCost (p i k) (fun j _ => y j) ≤ budget i := by
  have hC : 0 < (Fintype.card C : ℝ) := by positivity
  rw [← uniformCostSum, div_le_iff₀ hC] at hy
  by_contra h
  have hlt : (∑ _ : C, budget i) < ∑ k, repeatedCost (p i k) (fun j _ => y j) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ =>
      lt_of_not_ge fun hk => h ⟨k, hk⟩
  exact hy.not_gt (by simpa [mul_comm] using hlt)

private theorem uniformValueBound (G : Graph V E) (i : Person V E)
    (z : Good V E → C → ℝ) :
    repeatedValue G i z / (Fintype.card C : ℝ) ≤ util G i (meanLevel z) := by
  have hC : 0 < (Fintype.card C : ℝ) := by positivity
  unfold repeatedValue util
  rw [uniformSumDiv]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [value, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (kink_nonneg G i j))
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => min_le_left (z j l) 1)
      hC.le
  · rw [div_le_iff₀ hC, one_mul]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun l _ => min_le_right (z j l) 1)

theorem Copies.mean (h : Copies G e z p) :
    MeanTests G (e / (Fintype.card C : ℝ)) (meanLevel z) (meanPrice p) := by
  have hC : 0 < (Fintype.card C : ℝ) := by positivity
  constructor
  · intro i j
    exact div_nonneg (Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun l _ => h.nonneg i k j l) hC.le
  · intro j
    exact div_nonneg (Finset.sum_nonneg fun l _ => (h.levels j l).1) hC.le
  · unfold meanLevel
    rw [← uniformSumDiv]
    have ht := div_le_div_of_nonneg_right h.total hC.le
    rwa [add_div, mul_comm _ (money V E), mul_div_cancel_right₀ _ hC.ne'] at ht
  · intro j
    unfold meanPrice
    rw [← uniformSumDiv, div_le_iff₀ hC, one_mul]
    calc
      _ = ∑ l, ∑ i, ∑ k, p i k j l := by
        rw [Finset.sum_comm (f := fun l i => ∑ k, p i k j l)]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ ≤ ∑ _ : C, (1 : ℝ) := Finset.sum_le_sum fun l _ => h.upper j l
      _ = _ := by simp
  · intro i y hy hcost
    obtain ⟨k, hk⟩ := uniformAffordable i y hcost
    have hone : 1 ≤ (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos (α := C)
    have hbox : ∀ j (_ : C), 0 ≤ y j ∧ y j ≤ (Fintype.card C : ℝ) * money V E := by
      intro j _
      exact ⟨(hy j).1, (hy j).2.trans (le_mul_of_one_le_left
        ((hy j).1.trans (hy j).2) hone)⟩
    have hd := div_le_div_of_nonneg_right (h.demand i k (fun j _ => y j) hbox hk) hC.le
    have heq : repeatedValue G i (fun j (_ : C) => y j) = (Fintype.card C : ℝ) * util G i y := by
      simp only [repeatedValue, util, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [heq, mul_comm _ (util G i y), mul_div_cancel_right₀ _ hC.ne', add_div] at hd
    exact hd.trans (add_le_add (uniformValueBound G i z) le_rfl)

end ThresholdMarket
end

noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {G : Graph V E} {δ : ℝ} {z : Good V E → ℝ} {p : Person V E → Good V E → ℝ}

/-- Buyer gaps and unfunded levels share a single bound because payments cancel. -/
private theorem copyGapBounds (h : MeanTests G δ z p) (hδ : 0 ≤ δ)
    (hs : ∀ i, budget i - cost (p i) z ≤ R * δ) :
    (∀ i, cost (p i) z ≤ budget i + excess (population V E) δ) ∧
    (∀ j, z j * (1 - ∑ i, p i j) ≤ excess (population V E) δ) := by
  let a := fun i => R * δ - (budget i - cost (p i) z)
  let b := fun j => z j * (1 - ∑ i, p i j)
  have ha : ∀ i, 0 ≤ a i := fun i => sub_nonneg.mpr (hs i)
  have hb : ∀ j, 0 ≤ b j := fun j =>
    mul_nonneg (h.levels j) (sub_nonneg.mpr (h.upper j))
  have payments : (∑ i, cost (p i) z) = ∑ j, (∑ i, p i j) * z j := by
    unfold cost
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have funded : (∑ j, b j) = (∑ j, z j) - ∑ i, cost (p i) z := by
    rw [payments, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [b]
    ring
  have bound : (∑ i, a i) + (∑ j, b j) ≤ excess (population V E) δ := by
    rw [funded]
    simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold excess population
    have ht := h.total
    unfold money at ht
    linarith only [ht]
  constructor
  · intro i
    have hi : a i ≤ excess (population V E) δ :=
      (Finset.single_le_sum (f := a) (fun k _ => ha k) (Finset.mem_univ i)).trans
        ((le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => hb j))).trans bound)
    have hr : 0 ≤ R := by norm_num [R]
    dsimp [a] at hi
    linarith only [hi, mul_nonneg hr hδ]
  · intro j
    exact (Finset.single_le_sum (f := b) (fun k _ => hb k) (Finset.mem_univ j)).trans
      ((le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => ha i))).trans bound)

theorem MeanTests.overdraft (h : MeanTests G δ z p) (hδ : 0 ≤ δ)
    (hs : ∀ i, budget i - cost (p i) z ≤ R * δ) (i : Person V E) :
    cost (p i) z ≤ budget i + excess (population V E) δ :=
  (copyGapBounds h hδ hs).1 i

theorem MeanTests.shortfall (h : MeanTests G δ z p) (hδ : 0 ≤ δ)
    (hs : ∀ i, budget i - cost (p i) z ≤ R * δ) (j : Good V E) :
    z j * (1 - ∑ i, p i j) ≤ excess (population V E) δ :=
  (copyGapBounds h hδ hs).2 j

end ThresholdMarket
end

noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {δ : ℝ} {z : Good V E → ℝ}
    {p : Person V E → Good V E → ℝ}

omit [Fintype V] in
private theorem copyScale_slope (G : Graph V E) (i : Person V E) (j : Good V E) :
    line G i j + kink G i j ≤ 5 := by
  rcases i with v | e | e <;> rcases j with w | w | f <;> simp [line, kink]
  · split
    · exact (A_bound G v).2.trans (by norm_num)
    · norm_num
  all_goals split <;> norm_num [c, d, R]

theorem MeanTests.value_bound (h : MeanTests G δ z p) (hδ : δ ≤ 1) (i : Person V E) :
    util G i z ≤ 10 * R * population V E := by
  have hpop : 1 ≤ population V E := by
    unfold population
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hmoney : money V E ≤ R * population V E := by
    calc
      _ ≤ ∑ _ : Person V E, R := by
        apply Finset.sum_le_sum
        intro k _
        rcases k with v | e | e <;> norm_num [budget, c, R]
      _ = _ := by simp [population, mul_comm]
  have hone : 1 ≤ R * population V E :=
    one_le_mul_of_one_le_of_one_le (by norm_num [R]) hpop
  calc
    _ ≤ ∑ j, 5 * z j := by
      apply Finset.sum_le_sum
      intro j _
      calc
        value G i j (z j) ≤ (line G i j + kink G i j) * z j := by
          rw [value, add_mul]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (min_le_left _ _) (kink_nonneg G i j))
        _ ≤ _ := mul_le_mul_of_nonneg_right (copyScale_slope G i j) (h.levels j)
    _ = 5 * ∑ j, z j := (Finset.mul_sum ..).symm
    _ ≤ _ := by linarith only [h.total, hδ, hmoney, hone]

theorem MeanTests.scale_util (h : MeanTests G δ z p) (i : Person V E) (a : ℝ)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    a * util G i z ≤ util G i (fun j => a * z j) := by
  unfold util
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hmin : a * min (z j) 1 ≤ min (a * z j) 1 := by
    refine le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) ha) ?_
    exact (mul_le_mul hb (min_le_right _ _) (le_min (h.levels j) zero_le_one)
      zero_le_one).trans_eq (one_mul _)
  unfold value
  rw [mul_add, mul_left_comm a (line G i j), mul_left_comm a (kink G i j)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin (kink_nonneg G i j))

theorem MeanTests.scale_cost (h : MeanTests G δ z p) (hδ : 0 ≤ δ) (i : Person V E)
    (hc : cost (p i) z ≤ budget i + excess (population V E) δ) :
    cost (p i) (fun j => shrink (population V E) δ * z j) ≤ budget i := by
  have hcost : 0 ≤ cost (p i) z :=
    Finset.sum_nonneg fun j _ => mul_nonneg (h.nonneg i j) (h.levels j)
  have hcpos : 0 < c := by norm_num [c]
  have he : 0 ≤ excess (population V E) δ := by
    unfold excess population R
    positivity
  have hb : c ≤ budget i := by
    rcases i with v | e | e <;> norm_num [budget, c, R]
  have hden := add_pos_of_pos_of_nonneg (budget_pos i) he
  have hs : shrink (population V E) δ ≤ budget i / (budget i + excess (population V E) δ) := by
    rw [shrink, div_le_div_iff₀ (add_pos_of_pos_of_nonneg hcpos he) hden]
    linarith only [mul_le_mul_of_nonneg_right hb he]
  calc
    _ = shrink (population V E) δ * cost (p i) z := by
      unfold cost
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)
    _ ≤ _ := (mul_le_mul hs hc hcost (div_nonneg (budget_pos i).le hden.le)).trans_eq
      (div_mul_cancel₀ _ hden.ne')

end ThresholdMarket
end

/-! A bound on individual budget slack before rescaling. -/
noncomputable section
namespace ThresholdMarket

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {ε : ℝ} {z : Good V E → ℝ} {p : Person V E → Good V E → ℝ}

private theorem mean_vertex_value (G : Graph V E) (v : V) (y : Good V E → ℝ) :
    util G (P v) y = A G v * min (y (X v)) 1 + y (U v) := by
  simp [util, Fintype.sum_sum_type, value, line, kink, P, X, U, ite_mul]

/-- A vertex buyer can spend the entire budget on its reservoir. -/
theorem MeanTests.funding_floor (h : MeanTests G ε z p) (ha : ε ≤ err) (v : V) :
    R - 3 ≤ z (U v) := by
  classical
  have hR : 0 ≤ R := by norm_num [R]
  have hmoney : R ≤ money V E :=
    Finset.single_le_sum (f := budget) (fun i _ => (budget_pos i).le)
      (Finset.mem_univ (P v : Person V E))
  let y : Good V E → ℝ := fun j => if j = U v then R else 0
  have hy : box (money V E) y := by
    intro j
    unfold y
    split
    · exact ⟨hR, hmoney⟩
    · exact ⟨le_rfl, hR.trans hmoney⟩
  have hc : cost (p (P v)) y ≤ R := by
    simp [cost, y, mul_ite]
    exact mul_le_of_le_one_left hR (h.price_le _ _)
  have hu := h.demand (P v) y hy hc
  rw [mean_vertex_value, mean_vertex_value] at hu
  simp [y, X, U] at hu
  have hA := A_bound G v
  have hk := mul_le_of_le_one_right hA.1.le (min_le_right (z (X v)) 1)
  have he := ha
  norm_num [err] at he
  linarith [hA.2]

/-- A distinct reservoir absorbs enough funding to leave a unit of slack. -/
theorem MeanTests.room (h : MeanTests G ε z p) (ha : ε ≤ err) (j : Good V E) :
    z j + 1 ≤ money V E := by
  classical
  obtain ⟨v, w, hvw⟩ := G.two
  have hd : ∃ u : V, j ≠ U u := by
    by_cases hj : j = U v
    · exact ⟨w, by simp [hj, U, hvw]⟩
    · exact ⟨v, hj⟩
  obtain ⟨u, hu⟩ := hd
  have hpair : z j + z (U u) ≤ money V E + ε := by
    calc
      _ = ∑ k ∈ ({j, U u} : Finset (Good V E)), z k := by simp [hu]
      _ ≤ ∑ k, z k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => (h.levels k))
      _ ≤ _ := h.total
  have hf := h.funding_floor ha u
  have he := ha
  norm_num [R] at hf
  norm_num [err] at he
  linarith

private theorem mean_deviation (hz : box (money V E) z) (p : Person V E → Good V E → ℝ) (i : Person V E) (j : Good V E)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ money V E) :
    ∃ y, box (money V E) y ∧
      util G i y - util G i z = value G i j u - value G i j (z j) ∧
      cost (p i) y - cost (p i) z = p i j * (u - z j) := by
  classical
  let y := Function.update z j u
  have hd (f : Good V E → ℝ → ℝ) :
      (∑ k, f k (y k)) - (∑ k, f k (z k)) = f j u - f j (z j) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [y]
    · intro k _ hk
      simp [y, hk]
    · simp
  refine ⟨y, ?_, hd (value G i), ?_⟩
  · intro k
    by_cases hk : k = j
    · subst k
      simpa [y] using And.intro hu hu'
    · simpa [y, hk] using hz k
  · rw [mul_sub]
    exact hd (fun k x => p i k * x)

theorem MeanTests.slack (h : MeanTests G ε z p) (h0 : 0 ≤ ε)
    (ha : ε ≤ err) (i : Person V E) : budget i - cost (p i) z ≤ R * ε := by
  have hR : 0 < R := by norm_num [R]
  by_contra! bad
  let w := min (budget i - cost (p i) z) 1
  have hsmall : R * ε < 1 := by
    norm_num [R, err] at ha ⊢
    linarith
  have hw : R * ε < w := lt_min bad hsmall
  have hp : 0 ≤ w := (mul_nonneg hR.le h0).trans hw.le
  obtain ⟨j, hj, hk⟩ := full_slope G i
  have hz : box (money V E) z := fun j =>
    ⟨h.levels j, (le_add_of_nonneg_right zero_le_one).trans (h.room ha j)⟩
  have hinc : z j + w ≤ money V E :=
    (add_le_add_right (min_le_right _ _) _).trans (h.room ha j)
  obtain ⟨y, hy, hyv, hyc⟩ := mean_deviation (G := G) hz p i j (z j + w)
    (add_nonneg (h.levels j) hp) hinc
  have hcost : cost (p i) y ≤ budget i := by
    rw [add_sub_cancel_left] at hyc
    have hl : w ≤ budget i - cost (p i) z := min_le_left _ _
    linarith only [hyc, hl, mul_le_of_le_one_left hp (h.price_le i j)]
  have hv := h.demand i y hy hcost
  simp [value, hk, mul_add] at hyv
  have hlt : ε < (1 / R) * w := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hR, mul_comm]
    exact hw
  linarith only [hv, hyv, hlt, mul_le_mul_of_nonneg_right hj hp]

end ThresholdMarket
end

/-! A common rescaling repairs all rows at once. -/
noncomputable section
namespace ThresholdMarket

theorem copy_error {N δ : ℝ} (hn : 1 ≤ N) (hd : 0 ≤ δ)
    (he : N ^ 3 * δ ≤ 1 / 10 ^ 70) :
    δ ≤ err ∧ δ ≤ err / N ∧ excess N δ ≤ err / N ∧
    0 ≤ shrink N δ ∧ shrink N δ ≤ 1 ∧
    δ + (1 - shrink N δ) * (10 * R * N) ≤ err / N := by
  have hN : 0 < N := zero_lt_one.trans_le hn
  have hC : 0 < c := by norm_num [c]
  have hR : 0 < R := by norm_num [R]
  have h1 := le_mul_of_one_le_left hd hn
  have h2 := le_mul_of_one_le_left (mul_nonneg hN.le hd) hn
  have h3 := le_mul_of_one_le_left (mul_nonneg hN.le (mul_nonneg hN.le hd)) hn
  have hD : 0 ≤ excess N δ :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg hN.le hR.le)) hd
  have hs : 0 < c + excess N δ := add_pos_of_pos_of_nonneg hC hD
  have hl : 1 - shrink N δ ≤ excess N δ / c := by
    unfold shrink
    rw [one_sub_div hs.ne', add_sub_cancel_left]
    exact div_le_div_of_nonneg_left hD hC (le_add_of_nonneg_right hD)
  refine ⟨?_, ?_, ?_, div_nonneg hC.le hs.le, ?_, ?_⟩
  · norm_num [err]
    linarith only [hd, h1, h2, h3, he]
  · rw [le_div_iff₀ hN]
    norm_num [err]
    linarith only [hd, h1, h2, h3, he]
  · rw [le_div_iff₀ hN]
    norm_num [err, excess, R]
    linarith only [hd, h1, h2, h3, he]
  · exact (div_le_one hs).mpr (le_add_of_nonneg_right hD)
  · apply (add_le_add_right (mul_le_mul_of_nonneg_right hl
      (show 0 ≤ 10 * R * N by positivity)) δ).trans
    rw [le_div_iff₀ hN]
    norm_num [excess, err, R, c]
    linarith only [hd, h1, h2, h3, he]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Graph V E} {δ : ℝ} {z : Good V E → ℝ} {p : Person V E → Good V E → ℝ}

theorem copy_population (G : Graph V E) : 1 ≤ population V E := by
  obtain ⟨v, _, _⟩ := G.two
  unfold population
  exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨(P v : Person V E)⟩)

theorem MeanTests.repair (h : MeanTests G δ z p) (hd : 0 ≤ δ)
    (he : population V E ^ 3 * δ ≤ 1 / 10 ^ 70) :
    Approx G (err / population V E) (fun j => shrink (population V E) δ * z j) p := by
  obtain ⟨hδ, hε, hD, hβ, hβ', hl⟩ := copy_error (copy_population G) hd he
  have hs := h.slack hd hδ
  have hle (j) := mul_le_of_le_one_left (h.levels j) hβ'
  refine ⟨h.nonneg, ?_, ?_, fun i => h.scale_cost hd i (h.overdraft hd hs i),
    ?_, h.upper, ?_⟩
  · intro j
    refine ⟨mul_nonneg hβ (h.levels j), (hle j).trans ?_⟩
    exact (le_add_of_nonneg_right zero_le_one).trans (h.room hδ j)
  · exact (Finset.sum_le_sum (fun j _ => hle j)).trans
      (h.total.trans (add_le_add_right hε _))
  · intro i y hy hc
    have hv := h.value_bound (hδ.trans (by norm_num [err])) i
    have hu := h.scale_util i _ hβ hβ'
    have hb := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hβ')
    linarith only [hb, hu, hl, h.demand i y hy hc]
  · intro j
    exact (mul_le_mul_of_nonneg_right (hle j) (sub_nonneg.mpr (h.upper j))).trans
      ((h.shortfall hd hs j).trans hD)

end ThresholdMarket
end

/-! Constant additive accuracy by replication, with unchanged slopes and individual budgets. -/
noncomputable section
namespace ThresholdMarket

variable {V E C : Type} [Fintype V] [Fintype E] [DecidableEq V] [Fintype C] [Nonempty C]
    {G : Graph V E} {e : ℝ} {z : Good V E → C → ℝ}
    {p : Person V E → C → Good V E → C → ℝ}

private theorem report_mean {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (x y : C → ℝ)
    (h : ∀ l, |y l - x l| ≤ 1 / 100) :
    |a * ((∑ l, y l) / (Fintype.card C : ℝ)) -
      a * ((∑ l, x l) / (Fintype.card C : ℝ))| ≤ 1 / 100 := by
  have hc : 0 < (Fintype.card C : ℝ) := by positivity
  rw [← mul_sub, ← sub_div, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg ha]
  apply (mul_le_of_le_one_left (abs_nonneg _) hb).trans
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun l _ => h l)).trans
  simp [mul_comm]

/-- Every returned pair gives an inverse-linear-accuracy pair on the base graph.
The decoder also works when only approximate copies of the vertex levels are given. -/
theorem Copies.decode (h : Copies G e z p) (he : 0 ≤ e)
    (hm : population V E ^ 3 * (e / (Fintype.card C : ℝ)) ≤ 1 / 10 ^ 70) :
    let a := shrink (population V E) (e / (Fintype.card C : ℝ))
    let x := fun j => a * meanLevel z j
    Approx G (precision V E) x (meanPrice p) ∧ Threshold G (ThresholdMarket.decode x) ∧
      ∀ y : V → C → ℝ, (∀ v l, |y v l - z (X v) l| ≤ 1 / 100) →
        Threshold G (fun v => max 0 (min (a * ((∑ l, y v l) / (Fintype.card C : ℝ))) 1)) := by
  have hd := div_nonneg he (Nat.cast_nonneg (α := ℝ) (Fintype.card C))
  have hx := h.mean.repair hd hm
  obtain ⟨_, hp, hr⟩ := reduction G
  obtain ⟨ht, hy⟩ := hr (precision V E) hp.le le_rfl _ _ hx
  obtain ⟨_, _, _, ha, hb, _⟩ := copy_error (copy_population G) hd hm
  refine ⟨hx, ht, fun y hq => hy _ ?_⟩
  intro v
  exact report_mean ha hb (z (X v)) (y v) (hq v)

/-- A fixed positive error and a cubic number of copies suffice. -/
theorem Copies.constant_error (h : Copies G (1 / 10 ^ 70) z p)
    (hm : (Fintype.card C : ℝ) = population V E ^ 3) :
    let a := shrink (population V E) ((1 / 10 ^ 70) / (Fintype.card C : ℝ))
    Threshold G (ThresholdMarket.decode (fun j => a * meanLevel z j)) := by
  have hc : 0 < (Fintype.card C : ℝ) := by positivity
  refine (h.decode (by norm_num) ?_).2.1
  rw [← hm, mul_div_cancel₀ _ hc.ne']

end ThresholdMarket
end

#print axioms ThresholdMarket.MeanTests.price_le
#print axioms ThresholdMarket.Copies.mean
#print axioms ThresholdMarket.MeanTests.overdraft
#print axioms ThresholdMarket.MeanTests.shortfall
#print axioms ThresholdMarket.MeanTests.value_bound
#print axioms ThresholdMarket.MeanTests.scale_util
#print axioms ThresholdMarket.MeanTests.scale_cost
#print axioms ThresholdMarket.MeanTests.funding_floor
#print axioms ThresholdMarket.MeanTests.room
#print axioms ThresholdMarket.MeanTests.slack
#print axioms ThresholdMarket.copy_error
#print axioms ThresholdMarket.copy_population
#print axioms ThresholdMarket.MeanTests.repair
#print axioms ThresholdMarket.Copies.decode
#print axioms ThresholdMarket.Copies.constant_error
