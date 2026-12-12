import SplcEvaluate

/-! Compute the same rounded report without choosing a real maximizer. -/
namespace SplcMarket.Table

open Market

def floorQ (m : ℕ) (x : ℚ) := (⌊x*m⌋₊ : ℚ) / m

theorem floor_cast (x : ℚ) : ⌊(x : ℝ)⌋₊ = ⌊x⌋₊ := by
  rcases le_total x 0 with hx | hx
  · rw [Nat.floor_of_nonpos (Rat.cast_nonpos.mpr hx), Nat.floor_of_nonpos hx]
  have h : (0:ℝ) ≤ x := Rat.cast_nonneg.mpr hx
  apply le_antisymm
  · apply Nat.le_floor
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_natCast]
    exact Nat.floor_le h
  · apply Nat.le_floor
    rw [← Rat.cast_natCast, Rat.cast_le]
    exact Nat.floor_le hx

theorem floorQ_cast (m : ℕ) (x : ℚ) :
    (floorQ m x : ℝ) = down m (x : ℝ) := by
  rw [floorQ,down,Rat.cast_div,Rat.cast_natCast, Rat.cast_natCast,
    ← floor_cast (x * (m:ℚ)),Rat.cast_mul,Rat.cast_natCast]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] (D : Table I J K)

def precisionQ (ε : ℚ) : ℕ :=
  ⌈2 * (Fintype.card I : ℚ) * (1 + D.lipschitz D.floorBudget D.peak) /
      D.allowance D.floorBudget D.peak ε⌉₊

variable (ε : ℚ) (w : Key I J K → ℚ)

def roundedPrice [DecidableEq I] (u i : I) (j : J) :=
  let r a := floorQ (D.precisionQ ε) (D.priceQ w a j)
  r i + if i=u then 1 - ∑ a, r a else 0

def roundedLevel (i : I) (j : J) :=
  ∑ k, floorQ (D.precisionQ ε) (D.fillQ w i j k)

def topLevel (j : J) :=
  (Finset.univ.image (fun i => D.roundedLevel ε w i j)).max'
    (Finset.univ_nonempty.image _)

def roundedAmount (j : J) := beta (Fintype.card J) D.B D.floorBudget D.peak ε * D.topLevel ε w j

variable [LinearOrder K] {D} (h : D.Valid)

theorem Valid.precision_cast :
    D.precisionQ ε = h.market.mesh (h.market.accuracy ε) := by
  rw [precisionQ,← ceil_cast]
  simp only [mesh,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_natCast,h.represents.lipschitz_eq rfl rfl,
    h.represents.allowance_eq rfl rfl]

noncomputable def Valid.rounded [DecidableEq I] (h : D.Valid) (ε : ℚ) (w : Key I J K → ℚ)
    (u : I) := quantize (h.market.fromCube (fun t => w t)) (h.market.mesh (h.market.accuracy ε)) u

variable [DecidableEq I]

theorem Valid.price_exact (u i : I) (j : J) :
    (D.roundedPrice ε w u i j : ℝ) = (h.rounded ε w u).p i j := by
  simp only [roundedPrice, Rat.cast_add, apply_ite Rat.cast, Rat.cast_sub, Rat.cast_sum,
    Rat.cast_zero,Rat.cast_one,floorQ_cast,h.price_cast,h.precision_cast,rounded,quantize,column]

theorem Valid.level_exact (u i : I) (j : J) :
    (D.roundedLevel ε w i j : ℝ) = amount ((h.rounded ε w u).y i) j := by
  simp only [roundedLevel, Rat.cast_sum,floorQ_cast,h.fill_cast,h.precision_cast,
    amount,rounded,quantize]

omit [Fintype J] [Nonempty J] [Nonempty K] [LinearOrder K] [DecidableEq I] in
theorem largest_ge (s : State I J K) (i : I) (j : J) :
    amount (s.y i) j ≤ amount (s.y (largest s j)) j := by
  have h : ∃ v : I, ∀ a, amount (s.y a) j ≤ amount (s.y v) j := by
    obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ
      (fun a : I => amount (s.y a) j) Finset.univ_nonempty
    exact ⟨v,fun a => hv a (Finset.mem_univ _)⟩
  exact Classical.choose_spec h i

theorem Valid.top_exact (u : I) (j : J) :
    (D.topLevel ε w j : ℝ) =
      amount ((h.rounded ε w u).y (largest (h.rounded ε w u) j)) j := by
  let a (i : I) := D.roundedLevel ε w i j
  let S := Finset.univ.image a
  have ht : S.Nonempty := Finset.univ_nonempty.image _
  apply le_antisymm
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Finset.max'_mem S ht)
    change (D.topLevel ε w j : ℝ) ≤ _
    change D.roundedLevel ε w i j = D.topLevel ε w j at hi
    rw [← hi,h.level_exact ε w u]
    exact largest_ge _ _ _
  · rw [← h.level_exact ε w u, Rat.cast_le]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem a (Finset.mem_univ _))

theorem Valid.amount_exact (u : I) (j : J) :
    (D.roundedAmount ε w j : ℝ) =
      h.market.allocation (h.rounded ε w u) (h.market.tolerance ε) j := by
  rw [roundedAmount,Rat.cast_mul,h.top_exact ε w u,beta_eq
    (M := h.market) rfl rfl rfl,allocation]

end SplcMarket.Table

#print axioms SplcMarket.Table.floorQ
#print axioms SplcMarket.Table.floor_cast
#print axioms SplcMarket.Table.floorQ_cast
#print axioms SplcMarket.Table.precisionQ
#print axioms SplcMarket.Table.roundedPrice
#print axioms SplcMarket.Table.roundedLevel
#print axioms SplcMarket.Table.topLevel
#print axioms SplcMarket.Table.roundedAmount
#print axioms SplcMarket.Table.Valid.precision_cast
#print axioms SplcMarket.Table.Valid.rounded
#print axioms SplcMarket.Table.Valid.price_exact
#print axioms SplcMarket.Table.Valid.level_exact
#print axioms SplcMarket.Table.largest_ge
#print axioms SplcMarket.Table.Valid.top_exact
#print axioms SplcMarket.Table.Valid.amount_exact
