import LineMarket

/-! Clear all market coefficients once. Only the number of explicit
entries matters for the product of denominators. -/
namespace SplcMarket.Table
open Market

def factor (s : Finset ℚ) := ∏ x ∈ s, x.den

theorem factor_pos (s : Finset ℚ) : 0 < factor s :=
  Finset.prod_pos fun x _ => x.den_pos

theorem clear_eq {s : Finset ℚ} {x : ℚ} (hx : x ∈ s) (hn : 0 ≤ x) :
    (⌊x * factor s⌋₊ : ℚ) = x * factor s := by
  obtain ⟨k,e⟩ : x.den ∣ factor s := Finset.dvd_prod_of_mem Rat.den hx
  have ha : 0 ≤ x.num := Rat.num_nonneg.mpr hn
  have he : x * (factor s : ℚ) = ((x.num.natAbs * k : ℕ) : ℚ) := by
    rw [e,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num,Nat.cast_mul]
    rw [← Int.cast_natCast x.num.natAbs,Int.natCast_natAbs,abs_of_nonneg ha]
  rw [he,Nat.floor_natCast]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Nonempty I] [Nonempty J] [Nonempty K] (D : Table I J K)

def entries (g : ℕ) : Finset ℚ :=
  insert (D.height / g) (insert D.B (insert D.cap
    ((Finset.univ.image D.budget) ∪
     (Finset.univ.image (fun a : J × K => D.len a.1 a.2)) ∪
     (Finset.univ.image (fun a : I × J × K => D.slope a.1 a.2.1 a.2.2)))))

def den (g : ℕ) : ℕ := factor (D.entries g)
def tick (g : ℕ) (x : ℚ) : ℕ := ⌊x * D.den g⌋₊
def unit (g : ℕ) : ℕ := D.tick g (D.height / g)

theorem den_pos (g : ℕ) : 0 < D.den g := factor_pos _

theorem height_pos : 0 < D.height :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem unit_cast (g : ℕ) : (D.unit g : ℚ) = (D.height / g) * D.den g :=
  clear_eq (Finset.mem_insert_self _ _) (div_nonneg D.height_pos.le (by positivity))

variable [LinearOrder K] {D : Table I J K} (h : D.Valid) (g : ℕ)
include h

omit [Fintype J] [Nonempty J] [Nonempty K] in
theorem Valid.sum_pos : 0 < D.B :=
  (Finset.sum_pos (fun i _ => h.positive i) Finset.univ_nonempty).trans_eq h.total

theorem Valid.mult_cap : 0 < D.cap := by
  obtain ⟨i⟩ : Nonempty I := inferInstance
  obtain ⟨j⟩ : Nonempty J := inferInstance
  obtain ⟨k⟩ : Nonempty K := inferInstance
  have := (h.slopes i j k).trans (D.le_peak i j k)
  have := h.sum_pos
  have := h.floor_pos
  unfold cap
  positivity

theorem Valid.tick_cap : (D.tick g D.cap : ℚ) = D.cap * D.den g :=
  clear_eq (by simp [entries]) h.mult_cap.le

theorem Valid.tick_total : (D.tick g D.B : ℚ) = D.B * D.den g :=
  clear_eq (by simp [entries]) h.sum_pos.le

theorem Valid.tick_budget (i : I) : (D.tick g (D.budget i) : ℚ) = D.budget i * D.den g := by
  apply clear_eq (s:=D.entries g) _ (h.positive i).le
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem D.budget (Finset.mem_univ i))))))

theorem Valid.tick_length (j : J) (k : K) :
    (D.tick g (D.len j k) : ℚ) = D.len j k * D.den g := by
  apply clear_eq (s:=D.entries g) _ (h.nonneg j k)
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun a : J × K => D.len a.1 a.2) (Finset.mem_univ (j,k)))))))

theorem Valid.tick_rate (i : I) (j : J) (k : K) :
    (D.tick g (D.slope i j k) : ℚ) = D.slope i j k * D.den g := by
  apply clear_eq (s:=D.entries g) _ (h.slopes i j k)
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun a : I × J × K => D.slope a.1 a.2.1 a.2.2) (Finset.mem_univ (i,j,k))))))

end SplcMarket.Table

#print axioms SplcMarket.Table.factor
#print axioms SplcMarket.Table.factor_pos
#print axioms SplcMarket.Table.clear_eq
#print axioms SplcMarket.Table.entries
#print axioms SplcMarket.Table.den
#print axioms SplcMarket.Table.tick
#print axioms SplcMarket.Table.unit
#print axioms SplcMarket.Table.den_pos
#print axioms SplcMarket.Table.height_pos
#print axioms SplcMarket.Table.unit_cast
#print axioms SplcMarket.Table.Valid.sum_pos
#print axioms SplcMarket.Table.Valid.mult_cap
#print axioms SplcMarket.Table.Valid.tick_cap
#print axioms SplcMarket.Table.Valid.tick_total
#print axioms SplcMarket.Table.Valid.tick_budget
#print axioms SplcMarket.Table.Valid.tick_length
#print axioms SplcMarket.Table.Valid.tick_rate
