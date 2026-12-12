import SplcInput

/-! The cube update over rational numbers. All maps are evaluated locally,
with a fixed number of nested sums. -/
namespace SplcMarket.Table

open Market

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [Nonempty I] [Nonempty J] [Nonempty K] (D : Table I J K)

def cap := 2 * ((Fintype.card J : ℚ) * D.B * D.peak + 1) / D.floorBudget

def height := max 1 (max D.B D.cap)

def balanceQ (v : I → ℚ) (i : I) :=
  let s := ∑ j, v j
  v i / max 1 s + (max 1 s - s) / Fintype.card I

variable (w : Key I J K → ℚ)

def fillQ (i : I) (j : J) (k : K) :=
  min (D.height * w (.inl (i,j,k))) (D.len j k)

def multiplierQ (i : I) := min (D.height * w (.inr (.inl i))) D.cap

def priceQ (i : I) (j : J) :=
  balanceQ (fun a => D.height * w (.inr (.inr (a,j)))) i

def levelQ (i : I) (j : J) := ∑ k, D.fillQ w i j k

def updateQ : Key I J K → ℚ
  | .inl (i,j,k) =>
      max 0 (min (D.fillQ w i j k + (D.slope i j k - D.multiplierQ w i * D.priceQ w i j))
        (D.len j k)) / D.height
  | .inr (.inl i) =>
      max 0 (min (D.multiplierQ w i +
        ((∑ j, D.priceQ w i j * D.levelQ w i j) - D.budget i)) D.cap) / D.height
  | .inr (.inr (i,j)) =>
      (D.priceQ w i j +
       (∑ a, (D.priceQ w a j * max (D.levelQ w i j - D.levelQ w a j) 0 -
         D.priceQ w i j * max (D.levelQ w a j - D.levelQ w i j) 0)) /
        ((Fintype.card I : ℚ) * D.B)) / D.height

variable [LinearOrder K] {D} (h : D.Valid)

theorem Valid.cap_cast (h : D.Valid) : (D.cap : ℝ) = h.market.L := by
  simp only [cap,Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_one,
    Rat.cast_ofNat,Rat.cast_natCast]
  rfl

theorem Valid.height_cast (h : D.Valid) : (D.height : ℝ) = h.market.height := by
  simp only [height,Rat.cast_max,Rat.cast_one,h.cap_cast]
  rfl

theorem Valid.fill_cast (i : I) (j : J) (k : K) :
    (D.fillQ w i j k : ℝ) = (h.market.fromCube (fun a => w a)).y i j k := by
  simp only [fillQ,Rat.cast_min,Rat.cast_mul,h.height_cast]
  rfl

theorem Valid.price_cast (i : I) (j : J) :
    (D.priceQ w i j : ℝ) = (h.market.fromCube (fun a => w a)).p i j := by
  simp only [priceQ,balanceQ,Rat.cast_max,Rat.cast_div,Rat.cast_mul,
    Rat.cast_sum,Rat.cast_sub,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,h.height_cast]
  rfl

theorem Valid.multiplier_cast (i : I) :
    (D.multiplierQ w i : ℝ) = (h.market.fromCube (fun a => w a)).l i := by
  simp only [multiplierQ,Rat.cast_min,Rat.cast_mul,h.height_cast,h.cap_cast]
  rfl

theorem Valid.level_cast (i : I) (j : J) :
    (D.levelQ w i j : ℝ) = amount ((h.market.fromCube (fun a => w a)).y i) j := by
  simp only [levelQ,Rat.cast_sum,h.fill_cast,amount]

theorem Valid.update_cast (t : Key I J K) :
    (D.updateQ w t : ℝ) = h.market.onCube (fun a => w a) t := by
  rcases t with ⟨i,j,k⟩ | i | ⟨i,j⟩ <;>
    simp only [updateQ,Rat.cast_min,Rat.cast_max,Rat.cast_div,Rat.cast_mul,Rat.cast_zero,
      Rat.cast_sum,Rat.cast_sub,Rat.cast_natCast,Rat.cast_add,h.height_cast,h.cap_cast,
      h.fill_cast,h.price_cast,h.multiplier_cast,h.level_cast] <;> rfl

end SplcMarket.Table

#print axioms SplcMarket.Table.cap
#print axioms SplcMarket.Table.height
#print axioms SplcMarket.Table.balanceQ
#print axioms SplcMarket.Table.fillQ
#print axioms SplcMarket.Table.multiplierQ
#print axioms SplcMarket.Table.priceQ
#print axioms SplcMarket.Table.levelQ
#print axioms SplcMarket.Table.updateQ
#print axioms SplcMarket.Table.Valid.cap_cast
#print axioms SplcMarket.Table.Valid.height_cast
#print axioms SplcMarket.Table.Valid.fill_cast
#print axioms SplcMarket.Table.Valid.price_cast
#print axioms SplcMarket.Table.Valid.multiplier_cast
#print axioms SplcMarket.Table.Valid.level_cast
#print axioms SplcMarket.Table.Valid.update_cast
