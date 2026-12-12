import SplcInput
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Lattice.Fold

/-! An input before common subdivision. A terminal slope and a finite
list of nonnegative drops encode one concave polygonal curve. -/
namespace SplcMarket

structure Pieces (I J T : Type) where
  B : ℚ
  budget : I → ℚ
  base : I → J → ℚ
  stop : I → J → T → ℚ
  drop : I → J → T → ℚ

namespace Pieces

variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] (P : Pieces I J T)

structure Valid : Prop where
  positive : 0 < P.B
  budgets : ∀ i, 0 < P.budget i
  total : ∑ i, P.budget i = P.B
  tail : ∀ i j, 0 ≤ P.base i j
  endpoint : ∀ i j t, 0 ≤ P.stop i j t ∧ P.stop i j t ≤ P.B
  decrease : ∀ i j t, 0 ≤ P.drop i j t

def breaks (j : J) : Finset ℚ :=
  insert P.B ((Finset.univ.image (fun a : I × T => P.stop a.1 j a.2)).erase 0)

/-- Use the largest number of distinct positive endpoints in one project. -/
def width : ℕ := Finset.univ.sup (fun j => (P.breaks j).card)

def cut (j : J) : ℕ → ℚ
  | 0 => 0
  | k+1 => if h : k < (P.breaks j).card then
      (P.breaks j).orderEmbOfFin rfl ⟨k,h⟩ else P.B

theorem width_ge (j : J) : (P.breaks j).card ≤ P.width :=
  Finset.le_sup (f := fun q => (P.breaks q).card) (Finset.mem_univ j)

theorem width_pos [Nonempty J] : 0 < P.width := by
  obtain ⟨j⟩ : Nonempty J := inferInstance
  exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨P.B, Finset.mem_insert_self _ _⟩) (P.width_ge j)

theorem width_bound : P.width ≤ Fintype.card I * Fintype.card T + 1 := by
  apply Finset.sup_le
  intro j _
  apply (Finset.card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact Finset.card_erase_le.trans (Finset.card_image_le.trans
    (by rw [Finset.card_univ,Fintype.card_prod]))

omit [Fintype J] in
theorem hit (j : J) {b : ℚ} (hb : b ∈ P.breaks j) :
    ∃ r, P.cut j r = b ∧ r ≤ (P.breaks j).card := by
  let s := P.breaks j
  have h : b ∈ Set.range (s.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hb
  obtain ⟨k,he⟩ := h
  exact ⟨k.val+1,by rw [cut,dite_eq_left k.isLt]; exact he,k.isLt⟩

variable {P} (h : P.Valid)

omit [Fintype J] in
theorem Valid.break_valid (h : P.Valid) (j : J) {b : ℚ} (hb : b ∈ P.breaks j) :
    0 < b ∧ b ≤ P.B := by
  rcases Finset.mem_insert.mp hb with rfl | hm
  · exact ⟨h.positive,le_rfl⟩
  obtain ⟨hn,hd⟩ := Finset.mem_erase.mp hm
  obtain ⟨⟨i,t⟩,_,rfl⟩ := Finset.mem_image.mp hd
  exact ⟨lt_of_le_of_ne (h.endpoint i j t).1 (Ne.symm hn),(h.endpoint i j t).2⟩

omit [Fintype J] in
theorem Valid.cut_bounds (h : P.Valid) (j : J) (k : ℕ) :
    0 ≤ P.cut j k ∧ P.cut j k ≤ P.B := by
  cases k
  · exact ⟨le_rfl,h.positive.le⟩
  · rw [cut]
    split
    · exact (h.break_valid j ((P.breaks j).orderEmbOfFin_mem rfl _)).imp_left le_of_lt
    · exact ⟨h.positive.le,le_rfl⟩

omit [Fintype J] in
theorem Valid.cut_mono (h : P.Valid) (j : J) : Monotone (P.cut j) := by
  intro a b hab
  cases a
  · exact (h.cut_bounds j b).1
  rename_i m
  cases b
  · omega
  rename_i n
  by_cases hs : n < (P.breaks j).card
  · have hm : m < (P.breaks j).card := by omega
    rw [cut,cut,dite_eq_left hm,dite_eq_left hs]
    exact ((P.breaks j).orderEmbOfFin rfl).monotone (Nat.le_of_succ_le_succ hab)
  · exact (h.cut_bounds j (m+1)).2.trans_eq (by rw [cut,dite_eq_right hs])

theorem Valid.final (h : P.Valid) (j : J) : P.cut j P.width = P.B := by
  obtain ⟨r,hr,hl⟩ := P.hit j (Finset.mem_insert_self P.B _)
  exact le_antisymm (h.cut_bounds j _).2 (hr ▸ h.cut_mono j (hl.trans (P.width_ge j)))

omit [Fintype J] in
theorem stop_hit (P : Pieces I J T) (i : I) (j : J) (t : T) :
    ∃ k, P.cut j k = P.stop i j t := by
  by_cases he : P.stop i j t = 0
  · exact ⟨0,he.symm⟩
  have hs : P.stop i j t ∈ P.breaks j := by
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨he,Finset.mem_image.mpr ⟨(i,t),Finset.mem_univ _,rfl⟩⟩)
  obtain ⟨k,hk,_⟩ := P.hit j hs
  exact ⟨k,hk⟩

end Pieces
end SplcMarket

#print axioms SplcMarket.Pieces
#print axioms SplcMarket.Pieces.Valid
#print axioms SplcMarket.Pieces.breaks
#print axioms SplcMarket.Pieces.width
#print axioms SplcMarket.Pieces.cut
#print axioms SplcMarket.Pieces.width_ge
#print axioms SplcMarket.Pieces.width_pos
#print axioms SplcMarket.Pieces.width_bound
#print axioms SplcMarket.Pieces.hit
#print axioms SplcMarket.Pieces.Valid.break_valid
#print axioms SplcMarket.Pieces.Valid.cut_bounds
#print axioms SplcMarket.Pieces.Valid.cut_mono
#print axioms SplcMarket.Pieces.Valid.final
#print axioms SplcMarket.Pieces.stop_hit
