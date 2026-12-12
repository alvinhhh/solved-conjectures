import SplcDual

/-! Test every affordable deviation by finitely many slope-to-price ratios. -/
noncomputable section
namespace SplcMarket.Market
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (M : Market I J K) (i : I) {p : J → ℝ}

omit [Fintype J] in
def sack (hp : ∀ j, 0 ≤ p j) : Sack (J × K) where
  len a := M.len a.1 a.2
  price a := p a.1
  rate a := M.slope i a.1 a.2
  budget := M.budget i
  len_nonneg _ := M.length_nonneg _ _
  price_nonneg _ := hp _
  rate_nonneg _ := (M.rates _ _ _).1
  budget_nonneg := (M.budget_bounds i).1.le

theorem sack_cost (hp : ∀ j, 0 ≤ p j) (a : J × K → ℝ) :
    (M.sack i hp).spending a = charge p (amount (fun j k => a (j,k))) := by
  simp only [Sack.spending, sack, charge, amount, Fintype.sum_prod_type, Finset.mul_sum]

theorem sack_profit (hp : ∀ j, 0 ≤ p j) (a : J × K → ℝ) :
    (M.sack i hp).profit a = M.value i (fun j k => a (j,k)) := by
  simp only [Sack.profit, sack, value, Fintype.sum_prod_type]

theorem demand_iff (hp : ∀ j, 0 ≤ p j) (target : ℝ) :
    (∀ y, M.box y → charge p y ≤ M.budget i → M.utility i y ≤ target) ↔
      ∃ μ ∈ (M.sack i hp).multipliers, (M.sack i hp).bound μ ≤ target := by
  rw [← Sack.all_iff]
  constructor
  · intro h a ha hb
    rw [M.sack_cost i hp] at hb
    rw [M.sack_profit i hp]
    let z := fun j k => a (j,k)
    have hz : M.fillable z := fun j k => ha (j,k)
    apply le_trans _ (h _ (M.amount_box hz) hb)
    simpa only [one_mul] using M.utility_scale i z hz (amount z)
      (fun _ => le_rfl) 1 ⟨zero_le_one,le_rfl⟩
  · intro h y hy hb
    unfold utility
    apply csSup_le
    · refine ⟨M.value i (fun _ _ => 0), (fun _ _ => 0),
        fun j k => ⟨le_rfl,M.length_nonneg j k⟩,?_,rfl⟩
      intro j
      simpa [amount] using (hy j).1
    rintro _ ⟨a,ha,hc,rfl⟩
    let z : J × K → ℝ := fun jk => a jk.1 jk.2
    have hs : (M.sack i hp).spending z ≤ (M.sack i hp).budget := by
      rw [M.sack_cost i hp]
      exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hp j)).trans hb
    have ht := h z (fun jk => ha jk.1 jk.2) hs
    rwa [M.sack_profit i hp] at ht

/-- The search condition includes exact personal affordability but allows
aggregate slack and incomplete columns, including unfunded projects. -/
def Accepts (ε : ℝ) (x : J → ℝ) (p : I → J → ℝ) : Prop :=
  M.box x ∧ (∑ j, x j) ≤ M.B + ε ∧ (∀ i j, 0 ≤ p i j) ∧
  (∀ i, charge (p i) x ≤ M.budget i) ∧
  (∀ i y, M.box y → charge (p i) y ≤ M.budget i → M.utility i y ≤ M.utility i x + ε) ∧
  (∀ j, ∑ i, p i j ≤ 1) ∧ (∀ j, x j * (1 - ∑ i, p i j) ≤ ε)

variable {M} {ε : ℝ} {x : J → ℝ} {prices : I → J → ℝ}

theorem Solution.accepts (h : M.Solution ε x prices) (he : 0 ≤ ε) :
    M.Accepts ε x prices := by
  refine ⟨h.feasible,h.resources.trans (le_add_of_nonneg_right he),
    h.nonneg, h.affordable,h.demand,fun j => (h.clearing j).le,?_⟩
  intro j
  rw [h.clearing j, sub_self,mul_zero]
  exact he

variable [LinearOrder K]

/-- No optimization over real-valued bundles remains on the right. -/
theorem accepts_iff (ho : ∀ i j, Antitone (M.slope i j)) :
    M.Accepts ε x prices ↔
      M.box x ∧ (∑ j, x j) ≤ M.B + ε ∧
      (∃ hp : ∀ i j, 0 ≤ prices i j,
        (∀ i, charge (prices i) x ≤ M.budget i) ∧
        (∀ i, ∃ μ ∈ (M.sack i (hp i)).multipliers,
          (M.sack i (hp i)).bound μ ≤
            (∑ j, ∑ k, M.slope i j k * front (M.len j) (x j) k) + ε) ∧
        (∀ j, ∑ i, prices i j ≤ 1) ∧ (∀ j, x j * (1 - ∑ i, prices i j) ≤ ε)) := by
  constructor
  · rintro ⟨hx,hb,hp,hc,hd,hf,hg⟩
    refine ⟨hx,hb,hp,hc,fun i => ?_,hf,hg⟩
    rw [← M.prefix_utility i x hx (ho i)]
    exact (M.demand_iff i (hp i) _).mp (hd i)
  · rintro ⟨hx,hb,hp,hc,hd,hf,hg⟩
    refine ⟨hx,hb,hp,hc,fun i => ?_,hf,hg⟩
    rw [M.prefix_utility i x hx (ho i)]
    exact (M.demand_iff i (hp i) _).mpr (hd i)

end SplcMarket.Market
end

#print axioms SplcMarket.Market.sack
#print axioms SplcMarket.Market.sack_cost
#print axioms SplcMarket.Market.sack_profit
#print axioms SplcMarket.Market.demand_iff
#print axioms SplcMarket.Market.Accepts
#print axioms SplcMarket.Market.Solution.accepts
#print axioms SplcMarket.Market.accepts_iff
