import SplcMap

/-! Integer grids for the final approximation. Prices are completed in one
fixed coordinate. No division by the rounded column total occurs. -/
noncomputable section
namespace SplcMarket

def OnGrid (Q : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, x * Q = a

variable {Q : ℕ} {x y : ℝ}

theorem OnGrid.add (hx : OnGrid Q x) (hy : OnGrid Q y) : OnGrid Q (x + y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a+b, by rw [add_mul, ha, hb, Nat.cast_add]⟩

theorem OnGrid.complement (hx : OnGrid Q x) (h : x ≤ 1) : OnGrid Q (1-x) := by
  obtain ⟨a,ha⟩ := hx
  have hq : a ≤ Q := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← ha]
    exact mul_le_of_le_one_left (Nat.cast_nonneg Q) h
  exact ⟨Q-a, by rw [sub_mul, one_mul, ha, Nat.cast_sub hq]⟩

theorem OnGrid.sum {A : Type} [Fintype A] {f : A → ℝ} (h : ∀ a, OnGrid Q (f a)) :
    OnGrid Q (∑ a, f a) := by
  unfold OnGrid at *
  choose v hv using h
  exact ⟨∑ a, v a, by simp only [Finset.sum_mul, hv, Nat.cast_sum]⟩

theorem OnGrid.mul {P : ℕ} (hx : OnGrid P x) (hy : OnGrid Q y) :
    OnGrid (P*Q) (x*y) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  exact ⟨a*b, by rw [Nat.cast_mul, Nat.cast_mul, ← ha, ← hb]; ring⟩

theorem OnGrid.refine (hx : OnGrid Q x) (P : ℕ) : OnGrid (P*Q) x := by
  have ha : OnGrid P 1 := ⟨P,one_mul _⟩
  simpa only [one_mul] using ha.mul hx

def down (Q : ℕ) (x : ℝ) := (⌊x * Q⌋₊ : ℝ) / Q

theorem down_grid (hQ : 0 < Q) (x : ℝ) : OnGrid Q (down Q x) :=
  ⟨⌊x * Q⌋₊, div_mul_cancel₀ _ (by positivity)⟩

theorem down_bounds (hQ : 0 < Q) (hx : 0 ≤ x) :
    0 ≤ down Q x ∧ down Q x ≤ x ∧ x - down Q x ≤ 1 / Q := by
  have h : (0 : ℝ) < Q := by positivity
  unfold down
  refine ⟨by positivity, (div_le_iff₀ h).mpr (Nat.floor_le (by positivity)), ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h, add_comm]
  exact (Nat.lt_floor_add_one (x * Q)).le

variable {I : Type} [Fintype I] [DecidableEq I]

def column (Q : ℕ) (u : I) (v : I → ℝ) (i : I) :=
  down Q (v i) + if i = u then 1 - ∑ j, down Q (v j) else 0

theorem column_sum (Q : ℕ) (u : I) (v : I → ℝ) : ∑ i, column Q u v i = 1 := by
  simp only [column, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem column_bounds (hQ : 0 < Q) (u : I) {v : I → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1) (i : I) :
    0 ≤ column Q u v i ∧ OnGrid Q (column Q u v i) ∧
      |v i - column Q u v i| ≤ (Fintype.card I : ℝ) / Q := by
  have hd := fun a => down_bounds hQ (hv a)
  have h₁ : ∑ a, down Q (v a) ≤ 1 :=
    (Finset.sum_le_sum (fun a _ => (hd a).2.1)).trans_eq hs
  have h₂ : 1 - ∑ a, down Q (v a) ≤ (Fintype.card I : ℝ) / Q := by
    rw [← hs, ← Finset.sum_sub_distrib]
    apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ => (hd a).2.2)).trans_eq
    simp [div_eq_mul_inv]
  have hn : 1 / (Q : ℝ) ≤ Fintype.card I / Q := by
    let : Nonempty I := ⟨u⟩
    exact div_le_div_of_nonneg_right (by exact_mod_cast Fintype.card_pos (α := I)) (by positivity)
  have hg : OnGrid Q (1 - ∑ a, down Q (v a)) :=
    (OnGrid.sum (fun a => down_grid hQ (v a))).complement h₁
  obtain ⟨ha,hb,hc⟩ := hd i
  unfold column
  split_ifs with hi
  · exact ⟨add_nonneg ha (sub_nonneg.mpr h₁), (down_grid hQ _).add hg,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [add_zero]
    exact ⟨ha,down_grid hQ _, by rw [abs_of_nonneg (sub_nonneg.mpr hb)]; exact hc.trans hn⟩

end SplcMarket
end

#print axioms SplcMarket.OnGrid
#print axioms SplcMarket.OnGrid.add
#print axioms SplcMarket.OnGrid.complement
#print axioms SplcMarket.OnGrid.sum
#print axioms SplcMarket.OnGrid.mul
#print axioms SplcMarket.OnGrid.refine
#print axioms SplcMarket.down
#print axioms SplcMarket.down_grid
#print axioms SplcMarket.down_bounds
#print axioms SplcMarket.column
#print axioms SplcMarket.column_sum
#print axioms SplcMarket.column_bounds
