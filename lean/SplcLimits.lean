import SplcVerifier

/-! The size limits can be computed entirely with rational arithmetic. -/
namespace SplcMarket.Table

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (D : Table I J K)

def allowance (b W ε : ℚ) : ℚ :=
  let n := (Fintype.card I : ℚ)
  let m := (Fintype.card J : ℚ)
  let k := (Fintype.card K : ℚ)
  let u := m * D.B * W
  let l := 2 * (u + 1) / b
  let d := m + 2 / l
  let loss := 2 + d * u / b
  let factor := m*k*(D.B+W+l) + (l+m*D.B+D.B) + n*D.B
  min 1 (ε/loss) / factor

def lipschitz (b W : ℚ) :=
  let m := (Fintype.card J : ℚ)
  let k := (Fintype.card K : ℚ)
  let l := 2 * (m*D.B*W+1) / b
  max (2+l) (max (1+m*(D.B+k)) (3+4*k/D.B))

def denominator (b W ε : ℚ) : ℕ :=
  (Market.beta (Fintype.card J) D.B b W ε).den *
    ⌈2 * (Fintype.card I : ℚ) * (1 + D.lipschitz b W) / D.allowance b W ε⌉₊

def numerator (b W ε : ℚ) : ℕ :=
  ⌈max 1 D.B * D.denominator b W ε⌉₊

def small (b W ε r : ℚ) : Prop :=
  r.den ≤ D.denominator b W ε ∧ r.num.natAbs ≤ D.numerator b W ε

variable [LinearOrder K]

/-- Inputs here are parsed and padded tables, prices and allocations.
Only the problem's size inequalities are required of the reported fractions. -/
def check (b W ε : ℚ) (x : J → ℚ) (p : I → J → ℚ) : Bool :=
  D.test x p ε && @decide ((∀ j, D.small b W ε (x j)) ∧
    (∀ i j, D.small b W ε (p i j))) (by unfold small; infer_instance)

theorem ceil_cast (a : ℚ) : ⌈(a : ℝ)⌉₊ = ⌈a⌉₊ := by
  have aux (n : ℕ) : (a : ℝ) ≤ n ↔ a ≤ n := by
    rw [← Rat.cast_natCast, Rat.cast_le]
  exact le_antisymm (Nat.ceil_le.mpr ((aux _).mpr (Nat.le_ceil _)))
    (Nat.ceil_le.mpr ((aux _).mp (Nat.le_ceil _)))

variable {D} {M : Market I J K} {b W ε : ℚ}

theorem Represents.allowance_eq (h : D.Represents M) (hb : (b : ℝ) = M.b)
    (hW : (W : ℝ) = M.W) (ε : ℚ) : (D.allowance b W ε : ℝ) = M.accuracy ε := by
  simp only [allowance, Market.accuracy, Market.tolerance, Market.factor,
    Market.demandFactor, Market.budgetFactor, Market.priceFactor, Market.loss,
    Market.D, Market.L, Market.U, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_min,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one, h.total,hb,hW]

theorem Represents.lipschitz_eq (h : D.Represents M) (hb : (b : ℝ) = M.b)
    (hW : (W : ℝ) = M.W) : (D.lipschitz b W : ℝ) = M.modulus := by
  simp only [lipschitz, Market.modulus, Market.L, Market.U, Rat.cast_add, Rat.cast_mul,
    Rat.cast_div, Rat.cast_max,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one,h.total,hb,hW]

theorem Represents.denominator_eq (h : D.Represents M) (hb : (b : ℝ) = M.b)
    (hW : (W : ℝ) = M.W) (ε : ℚ) :
    D.denominator b W ε = M.limit D.B b W ε := by
  unfold denominator Market.limit Market.mesh
  rw [← ceil_cast, Rat.cast_div, Rat.cast_mul,Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_natCast, Rat.cast_add, Rat.cast_one,h.lipschitz_eq hb hW,h.allowance_eq hb hW]

theorem Represents.numerator_eq (h : D.Represents M) (hb : (b : ℝ) = M.b)
    (hW : (W : ℝ) = M.W) (ε : ℚ) :
    D.numerator b W ε = ⌈max 1 M.B * M.limit D.B b W ε⌉₊ := by
  unfold numerator
  rw [← ceil_cast, Rat.cast_mul, Rat.cast_max, Rat.cast_one, h.total,
    Rat.cast_natCast, h.denominator_eq hb hW]

/-- Exact equivalence with the bounded search relation, including the
universal quantifier over real alternatives at the reported prices. -/
theorem Represents.check_iff (h : D.Represents M) (hb : (b : ℝ) = M.b)
    (hW : (W : ℝ) = M.W) (ε : ℚ) (x : J → ℚ) (p : I → J → ℚ) :
    D.check b W ε x p = true ↔
      let d := M.limit D.B b W ε
      let u := ⌈max 1 M.B * d⌉₊
      M.Accepts ε (fun j => (x j : ℝ)) (fun i j => (p i j : ℝ)) ∧
      (∀ j, (x j).den ≤ d ∧ (x j).num.natAbs ≤ u) ∧
      (∀ i j, (p i j).den ≤ d ∧ (p i j).num.natAbs ≤ u) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, h.test_iff, small,
    h.numerator_eq hb hW,h.denominator_eq hb hW]

theorem Represents.check_short (h : D.Represents M) (hb : (b : ℝ) = M.b)
    (hW : (W : ℝ) = M.W) (he : 0 < ε) {x : J → ℚ} {p : I → J → ℚ}
    (hp : M.ShortPair ε (M.limit D.B b W ε) x p) : D.check b W ε x p = true := by
  apply (h.check_iff hb hW _ _ _).mpr
  exact ⟨hp.solution.accepts (Rat.cast_nonneg.mpr he.le),
    fun j => ⟨(hp.allocation_size j).denominator,(hp.allocation_size j).numerator⟩,
    fun i j => ⟨(hp.price_size i j).denominator,(hp.price_size i j).numerator⟩⟩

end SplcMarket.Table

#print axioms SplcMarket.Table.allowance
#print axioms SplcMarket.Table.lipschitz
#print axioms SplcMarket.Table.denominator
#print axioms SplcMarket.Table.numerator
#print axioms SplcMarket.Table.small
#print axioms SplcMarket.Table.check
#print axioms SplcMarket.Table.ceil_cast
#print axioms SplcMarket.Table.Represents.allowance_eq
#print axioms SplcMarket.Table.Represents.lipschitz_eq
#print axioms SplcMarket.Table.Represents.denominator_eq
#print axioms SplcMarket.Table.Represents.numerator_eq
#print axioms SplcMarket.Table.Represents.check_iff
#print axioms SplcMarket.Table.Represents.check_short
