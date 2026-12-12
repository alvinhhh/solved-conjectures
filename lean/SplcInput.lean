import SplcLimits

/-! Derive the constants and the verifier from a rational common subdivision. -/
namespace SplcMarket.Table

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder K]

structure Valid (D : Table I J K) : Prop where
  positive : ∀ i, 0 < D.budget i
  total : ∑ i, D.budget i = D.B
  nonneg : ∀ j k, 0 ≤ D.len j k
  capacity : ∀ j, ∑ k, D.len j k = D.B
  slopes : ∀ i j k, 0 ≤ D.slope i j k
  decreasing : ∀ i j, Antitone (D.slope i j)

variable [Nonempty I] [Nonempty J] [Nonempty K] (D : Table I J K)

def floorBudget := (Finset.univ.image D.budget).min' (Finset.univ_nonempty.image _)

def peak := (Finset.univ.image (fun a : I × J × K => D.slope a.1 a.2.1 a.2.2)).max'
  (Finset.univ_nonempty.image _)

def verify (ε : ℚ) (x : J → ℚ) (p : I → J → ℚ) :=
  D.check D.floorBudget D.peak ε x p

omit [Fintype J] [Fintype K] [LinearOrder K] [Nonempty J] [Nonempty K] in
theorem floorBudget_le (i : I) : D.floorBudget ≤ D.budget i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

omit [LinearOrder K] in
theorem le_peak (i : I) (j : J) (k : K) : D.slope i j k ≤ D.peak :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem
    (fun a : I × J × K => D.slope a.1 a.2.1 a.2.2) (Finset.mem_univ (i,j,k)))

variable {D}

omit [Fintype J] [Nonempty J] [Nonempty K] in
theorem Valid.floor_pos (h : D.Valid) : 0 < D.floorBudget := by
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp
    (Finset.min'_mem _ (Finset.univ_nonempty.image D.budget))
  exact (h.positive i).trans_eq he

noncomputable def Valid.market (h : D.Valid) : Market I J K where
  budget i := D.budget i
  len j k := D.len j k
  slope i j k := D.slope i j k
  B := D.B
  b := D.floorBudget
  W := D.peak
  B_pos := Rat.cast_pos.mpr ((Finset.sum_pos (fun i _ => h.positive i)
    Finset.univ_nonempty).trans_eq h.total)
  b_pos := Rat.cast_pos.mpr h.floor_pos
  W_nonneg := by
    obtain ⟨i⟩ : Nonempty I := inferInstance
    obtain ⟨j⟩ : Nonempty J := inferInstance
    obtain ⟨k⟩ : Nonempty K := inferInstance
    exact Rat.cast_nonneg.mpr ((h.slopes i j k).trans (D.le_peak i j k))
  total := by rw [← Rat.cast_sum,h.total]
  lower i := Rat.cast_le.mpr (D.floorBudget_le i)
  length_nonneg j k := Rat.cast_nonneg.mpr (h.nonneg j k)
  capacity j := by rw [← Rat.cast_sum,h.capacity]
  rates i j k := ⟨Rat.cast_nonneg.mpr (h.slopes i j k), Rat.cast_le.mpr (D.le_peak i j k)⟩

theorem Valid.represents (h : D.Valid) : D.Represents h.market :=
  ⟨rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,
    fun i j _ _ hk => Rat.cast_le.mpr (h.decreasing i j hk)⟩

theorem Valid.verify_iff (h : D.Valid) (ε : ℚ) (x : J → ℚ) (p : I → J → ℚ) :
    D.verify ε x p = true ↔
      let d := h.market.limit D.B D.floorBudget D.peak ε
      let u := ⌈max 1 h.market.B * d⌉₊
      h.market.Accepts ε (fun j => (x j : ℝ)) (fun i j => (p i j : ℝ)) ∧
      (∀ j, (x j).den ≤ d ∧ (x j).num.natAbs ≤ u) ∧
      (∀ i j, (p i j).den ≤ d ∧ (p i j).num.natAbs ≤ u) :=
  h.represents.check_iff rfl rfl ε x p

end SplcMarket.Table

#print axioms SplcMarket.Table.Valid
#print axioms SplcMarket.Table.floorBudget
#print axioms SplcMarket.Table.peak
#print axioms SplcMarket.Table.verify
#print axioms SplcMarket.Table.floorBudget_le
#print axioms SplcMarket.Table.le_peak
#print axioms SplcMarket.Table.Valid.floor_pos
#print axioms SplcMarket.Table.Valid.market
#print axioms SplcMarket.Table.Valid.represents
#print axioms SplcMarket.Table.Valid.verify_iff
