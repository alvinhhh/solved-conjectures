import ShareModel
import Mathlib.Tactic.FinCases

/-! Each bundle gets a low-order mark of 512. Non-leading goods in
its three possible positions use successive powers of eight. -/
namespace PairShares

def marks : Market := three
  (twelve 510 1 1 488 8 8 8 256 64 64 64 64)
  (twelve 488 8 320 509 1 8 64 1 1 8 64 64)
  (twelve 488 256 8 8 64 510 64 1 64 64 1 8)

def leader : Person → Person → Item := three
  (three 0 3 7)
  (three 3 0 2)
  (three 5 0 1)

theorem indicator_le (i j : Person) : inBundle i j ≤ 1 := by
  unfold inBundle
  split <;> decide

private theorem digits {n a b c d e f : ℕ}
    (h : 512 * n + a + 8*b + 64*c = 512 + d + 8*e + 64*f)
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4)
    (hd : d ≤ 4) (he : e ≤ 4) (hf : f ≤ 4) :
    a = d ∧ b = e ∧ c = f := by
  have hn : n = 1 := by omega
  have cf : c = f := by omega
  have be : b = e := by omega
  exact ⟨by omega, be, cf⟩

private theorem constant_four {x y z t r : ℕ}
    (h : x+y+z+t = 4*r) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ht : t ≤ 1) : x = r ∧ y = r ∧ z = r ∧ t = r := by
  by_cases hr : r = 0 <;> omega

private theorem constant_three {x y z r : ℕ}
    (h : x+y+z = 3*r) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    x = r ∧ y = r ∧ z = r := by
  by_cases hr : r = 0 <;> omega

private theorem constant_two {x y r : ℕ} (h : x+y = 2*r) (hx : x ≤ 1)
    (hy : y ≤ 1) : x = r ∧ y = r := by
  by_cases hr : r = 0 <;> omega


private theorem mark_a (x : Partition) (r : Person)
    (h : value (marks 0) x r = 512) (g : Item) :
    inBundle (x g) r = inBundle (x (leader 0 (intended 0 g))) r := by
  let w (t : Item) := inBundle (x t) r
  rw [value, sum_items] at h
  change 510 * w 0 + 1 * w 1 + 1 * w 2 + 488 * w 3 + 8 * w 4 + 8 * w 5 + 8 * w 6 + 256 * w 7 + 64 * w 8 + 64 * w 9 + 64 * w 10 + 64 * w 11 = 512 at h
  have u0 : w 0 ≤ 1 := indicator_le _ _
  have u1 : w 1 ≤ 1 := indicator_le _ _
  have u2 : w 2 ≤ 1 := indicator_le _ _
  have u3 : w 3 ≤ 1 := indicator_le _ _
  have u4 : w 4 ≤ 1 := indicator_le _ _
  have u5 : w 5 ≤ 1 := indicator_le _ _
  have u6 : w 6 ≤ 1 := indicator_le _ _
  have u7 : w 7 ≤ 1 := indicator_le _ _
  have u8 : w 8 ≤ 1 := indicator_le _ _
  have u9 : w 9 ≤ 1 := indicator_le _ _
  have u10 : w 10 ≤ 1 := indicator_le _ _
  have u11 : w 11 ≤ 1 := indicator_le _ _
  obtain ⟨ha,hb,hc⟩ := digits (n := w 0 + w 3 + w 7)
    (a := w 1 + w 2) (b := w 4 + w 5 + w 6) (c := w 8 + w 9 + w 10 + w 11)
    (d := 2 * w 0) (e := 3 * w 3) (f := 4 * w 7)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨e1, e2⟩ := constant_two ha u1 u2
  obtain ⟨e4, e5, e6⟩ := constant_three hb u4 u5 u6
  obtain ⟨e8, e9, e10, e11⟩ := constant_four hc u8 u9 u10 u11
  fin_cases g
  · rfl
  · exact e1
  · exact e2
  · rfl
  · exact e4
  · exact e5
  · exact e6
  · rfl
  · exact e8
  · exact e9
  · exact e10
  · exact e11


private theorem mark_b (x : Partition) (r : Person)
    (h : value (marks 1) x r = 512) (g : Item) :
    inBundle (x g) r = inBundle (x (leader 1 (intended 1 g))) r := by
  let w (t : Item) := inBundle (x t) r
  rw [value, sum_items] at h
  change 488 * w 0 + 8 * w 1 + 320 * w 2 + 509 * w 3 + 1 * w 4 + 8 * w 5 + 64 * w 6 + 1 * w 7 + 1 * w 8 + 8 * w 9 + 64 * w 10 + 64 * w 11 = 512 at h
  have u0 : w 0 ≤ 1 := indicator_le _ _
  have u1 : w 1 ≤ 1 := indicator_le _ _
  have u2 : w 2 ≤ 1 := indicator_le _ _
  have u3 : w 3 ≤ 1 := indicator_le _ _
  have u4 : w 4 ≤ 1 := indicator_le _ _
  have u5 : w 5 ≤ 1 := indicator_le _ _
  have u6 : w 6 ≤ 1 := indicator_le _ _
  have u7 : w 7 ≤ 1 := indicator_le _ _
  have u8 : w 8 ≤ 1 := indicator_le _ _
  have u9 : w 9 ≤ 1 := indicator_le _ _
  have u10 : w 10 ≤ 1 := indicator_le _ _
  have u11 : w 11 ≤ 1 := indicator_le _ _
  obtain ⟨ha,hb,hc⟩ := digits (n := w 3 + w 0 + w 2)
    (a := w 4 + w 7 + w 8) (b := w 1 + w 5 + w 9) (c := w 6 + w 10 + w 11)
    (d := 3 * w 3) (e := 3 * w 0) (f := 3 * w 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨e4, e7, e8⟩ := constant_three ha u4 u7 u8
  obtain ⟨e1, e5, e9⟩ := constant_three hb u1 u5 u9
  obtain ⟨e6, e10, e11⟩ := constant_three hc u6 u10 u11
  fin_cases g
  · rfl
  · exact e1
  · rfl
  · rfl
  · exact e4
  · exact e5
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11


private theorem mark_c (x : Partition) (r : Person)
    (h : value (marks 2) x r = 512) (g : Item) :
    inBundle (x g) r = inBundle (x (leader 2 (intended 2 g))) r := by
  let w (t : Item) := inBundle (x t) r
  rw [value, sum_items] at h
  change 488 * w 0 + 256 * w 1 + 8 * w 2 + 8 * w 3 + 64 * w 4 + 510 * w 5 + 64 * w 6 + 1 * w 7 + 64 * w 8 + 64 * w 9 + 1 * w 10 + 8 * w 11 = 512 at h
  have u0 : w 0 ≤ 1 := indicator_le _ _
  have u1 : w 1 ≤ 1 := indicator_le _ _
  have u2 : w 2 ≤ 1 := indicator_le _ _
  have u3 : w 3 ≤ 1 := indicator_le _ _
  have u4 : w 4 ≤ 1 := indicator_le _ _
  have u5 : w 5 ≤ 1 := indicator_le _ _
  have u6 : w 6 ≤ 1 := indicator_le _ _
  have u7 : w 7 ≤ 1 := indicator_le _ _
  have u8 : w 8 ≤ 1 := indicator_le _ _
  have u9 : w 9 ≤ 1 := indicator_le _ _
  have u10 : w 10 ≤ 1 := indicator_le _ _
  have u11 : w 11 ≤ 1 := indicator_le _ _
  obtain ⟨ha,hb,hc⟩ := digits (n := w 5 + w 0 + w 1)
    (a := w 7 + w 10) (b := w 2 + w 3 + w 11) (c := w 4 + w 6 + w 8 + w 9)
    (d := 2 * w 5) (e := 3 * w 0) (f := 4 * w 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨e7, e10⟩ := constant_two ha u7 u10
  obtain ⟨e2, e3, e11⟩ := constant_three hb u2 u3 u11
  obtain ⟨e4, e6, e8, e9⟩ := constant_four hc u4 u6 u8 u9
  fin_cases g
  · rfl
  · rfl
  · exact e2
  · exact e3
  · exact e4
  · rfl
  · exact e6
  · exact e7
  · exact e8
  · exact e9
  · exact e10
  · exact e11

/-- Every exact split of the marks keeps the intended bundles intact. -/
theorem mark_rigidity (i : Person) (x : Partition) (h : ∀ r, value (marks i) x r = 512)
    (g k : Item) (hs : intended i g = intended i k) : x g = x k := by
  have eq (j : Item) : inBundle (x j) (x g) =
      inBundle (x (leader i (intended i j))) (x g) := by
    rcases three_cases i with rfl | rfl | rfl
    · exact mark_a _ _ (h _) j
    · exact mark_b _ _ (h _) j
    · exact mark_c _ _ (h _) j
  have e := eq g
  rw [hs, ← eq k] at e
  by_contra hne
  simp [inBundle, Ne.symm hne] at e

end PairShares

#print axioms PairShares.marks
#print axioms PairShares.leader
#print axioms PairShares.indicator_le
#print axioms PairShares.mark_rigidity
