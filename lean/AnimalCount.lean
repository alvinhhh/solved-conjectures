import AnimalBridge
import AnimalJump
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Finite.Sigma

/-! Count all site sets at a given area, with no prescribed row bounds or source position. -/

namespace DirectedAnimals.Quota

open Finset Acute
open scoped Classical

abbrev OfArea (d n : ℕ) := {A : Shape // AnimalAt d A ∧ A.card = n}

def rows (A : Shape) : Finset ℤ := A.image Prod.snd

/-- Intervals containing zero with at most n rows. The endpoints may be zero. -/
def intervals (n : ℕ) : Finset (Finset ℤ) :=
  ((range n ×ˢ range n).filter (fun k => k.1+k.2 < n)).image
    (fun k => Icc (-(k.1 : ℤ)) (k.2 : ℤ))

variable {d n : ℕ} {s : Finset ℤ} {A : Shape}

theorem zero_mem (hs : s ∈ intervals n) : (0 : ℤ) ∈ s := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hs
  rw [mem_Icc]
  omega

theorem rows_occupied (A : Shape) : occupied (absolute A 0) (rows A) := by
  intro y
  simp only [rows,mem_image,absolute,sub_zero,pop,card_pos,Finset.Nonempty,mem_filter]

/-- The missing-row lemma forces the support to be the entire interval
between the extreme rows, even when the shape lies on a single side. -/
theorem rows_interval (hd : 0 < d) (ha : AnimalAt d A) :
    rows A ∈ intervals A.card := by
  have z : (0 : ℤ) ∈ rows A := mem_image.mpr ⟨origin,ha.root,rfl⟩
  have ne : (rows A).Nonempty := ⟨0,z⟩
  let a := (rows A).min' ne
  let b := (rows A).max' ne
  have az : a ≤ 0 := min'_le _ _ z
  have bz : 0 ≤ b := le_max' _ _ z
  have ha' : a ∈ rows A := min'_mem _ ne
  have hb' : b ∈ rows A := max'_mem _ ne
  obtain ⟨l,e,_,h⟩ := list_exists (P := pop A) ⟨A,ha,fun _ => rfl⟩
  change l.toFinset = A at e
  have m (y : ℤ) : y ∈ rows A ↔ y ∈ labels l := by
    rw [← e]
    simp [rows,labels]
  have eq : Icc a b = rows A := by
    ext y
    rw [mem_Icc]
    constructor
    · intro v
      apply (m y).mpr
      by_contra no
      have g := h.wall hd no ((m a).mp ha')
      have j := h.wall hd no ((m b).mp hb')
      have ny : y ≠ 0 := fun u => no ((m y).mp (u.symm ▸ z))
      omega
    · exact fun hy => ⟨min'_le _ _ hy,le_max' _ _ hy⟩
  have bound : (Icc a b).card ≤ A.card := by
    rw [eq]
    exact card_image_le
  rw [Int.card_Icc] at bound
  refine mem_image.mpr ⟨((-a).toNat,b.toNat),?_,?_⟩
  · simp only [mem_filter,mem_product,mem_range]
    omega
  · rw [show -(((-a).toNat : ℕ) : ℤ) = a by omega,
        show (b.toNat : ℤ) = b by omega,eq]

theorem finite_fixed (hd : 0 < d) (n : ℕ) {i : ℤ} (hi : i ∈ s) :
    Finite (Fixed d n s i) := by
  have f (P : profiles s n) : Finite (AtProfile d (view P.val i)) := by
    have h := (mem_profiles.mp P.property).1
    exact finite_profile (view_active h i) hd (by simpa [view] using (h i).mp hi)
  exact Finite.of_equiv _ (Equiv.ofBijective _ (profile_bijective d n s i)).symm

def splitRows (hd : 0 < d) (n : ℕ) :
    OfArea d n ≃ ((s : intervals n) × Fixed d n s.val 0) where
  toFun a := ⟨⟨rows a.val,by simpa only [a.property.2] using rows_interval hd a.property.1⟩,
    a.val,a.property.1,a.property.2,rows_occupied a.val⟩
  invFun b := ⟨b.2.val,b.2.property.1,b.2.property.2.1⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨s,hs⟩,A,h,g,u⟩
    have e : s = rows A := by
      ext y
      exact (u y).trans ((rows_occupied A) y).symm
    subst s
    rfl

theorem finite_area (hd : 0 < d) (n : ℕ) : Finite (OfArea d n) := by
  have f (s : intervals n) : Finite (Fixed d n s.val 0) :=
    finite_fixed hd n (zero_mem s.property)
  exact Finite.of_equiv _ (splitRows hd n).symm

/-- Sum the independent adjacent-row factors over every profile and every
allowed pair of extents. A one-row animal contributes the empty product. -/
theorem total_count (hd : 0 < d) (n : ℕ) :
    Nat.card (OfArea d n) =
      ∑ s ∈ intervals n, ∑ P ∈ profiles s n, ∏ y ∈ s.erase 0, ways d (P (parRow y)) (P y) := by
  have f (s : intervals n) : Finite (Fixed d n s.val 0) :=
    finite_fixed hd n (zero_mem s.property)
  rw [Nat.card_congr (splitRows hd n),Nat.card_sigma,
    sum_coe_sort (intervals n) (fun s => Nat.card (Fixed d n s 0))]
  apply sum_congr rfl
  intro s hs
  rw [by_profile hd n (zero_mem hs)]
  apply sum_congr rfl
  intro P hp
  rw [root_product (mem_profiles.mp hp).1 hd (zero_mem hs)]
  rfl

/-- The two-earlier-neighbor condition on the triangular lattice. -/
theorem acute_count (n : ℕ) :
    Nat.card {A : Shape // Animal A ∧ A.card = n} =
      ∑ s ∈ intervals n, ∑ P ∈ profiles s n, ∏ y ∈ s.erase 0, ways 2 (P (parRow y)) (P y) := by
  rw [← total_count (by decide : 0 < 2) n]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun A => and_congr_left' (acute_iff A).symm)

/-- At a prescribed lower and upper extent, the row product enumerates
the progressive bridges themselves. The three initial steps are UDU. -/
theorem bridge_count (n K H : ℕ) :
    Nat.card (Bridges n K H) =
      ∑ P ∈ profiles (Icc (-(K : ℤ)) H) (n+2),
        ∏ y ∈ (Icc (-(K : ℤ)) H).erase 0, ways 2 (P (parRow y)) (P y) := by
  have e : Nat.card (Shapes (n+2) K H) =
      Nat.card (Fixed 2 (n+2) (Icc (-(K : ℤ)) H) 0) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro A
    simp only [acute_iff,occupied,mem_Icc,absolute,sub_zero,pop,card_pos,
      Finset.Nonempty,mem_filter]
    exact ⟨fun h => ⟨h.2.1,h.1,fun y => (h.2.2 y).symm⟩,
      fun h => ⟨h.2.1,h.1,fun y => (h.2.2 y).symm⟩⟩
  have z : (0 : ℤ) ∈ Icc (-(K : ℤ)) H := by rw [mem_Icc]; omega
  rw [← Nat.card_congr (animalBridge n K H),e,by_profile (by decide : 0 < 2) _ z]
  apply sum_congr rfl
  intro P hp
  exact root_product (mem_profiles.mp hp).1 (by decide : 0 < 2) z

/-- Count at span w and source index k, measured from the bottom row. -/
noncomputable def sourceCount (n w k : ℕ) := Nat.card (Shapes n k (w-k))

/-- Translate both candidate source positions to the same frame.
In the site representation the origin always stays at (0,0). -/
theorem count_frame (n k r j : ℕ) (hj : j ≤ 1) :
    sourceCount n (2*k+r+2) (k+j) = Nat.card (Fixed 2 n (frame k r) j) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro A
  have pos (y : ℤ) : 0 < absolute A j y ↔ ∃ p ∈ A, p.2 = y - j := by
    simp only [absolute,pop,card_pos,Finset.Nonempty,mem_filter]
  simp only [acute_iff,occupied,mem_frame,pos]
  constructor
  · rintro ⟨h,a,e⟩
    refine ⟨a,h,fun y => ?_⟩
    rw [e]
    omega
  · rintro ⟨a,h,e⟩
    refine ⟨h,a,fun y => ?_⟩
    have g := e (y+j)
    rw [add_sub_cancel_right] at g
    exact g.symm.trans (by omega)

/-- Every comparison strictly toward the center has a sharp area
threshold. The first gain is one at the boundary and two elsewhere. -/
theorem acute_step (n w k : ℕ) (h : 2*k+1 < w) :
    (sourceCount n w k = sourceCount n w (k+1) ↔ n < 2*w+k) ∧
    (sourceCount n w k < sourceCount n w (k+1) ↔ 2*w+k ≤ n) ∧
    (n = 2*w+k → sourceCount n w (k+1) = sourceCount n w k + (if k = 0 then 1 else 2)) := by
  obtain ⟨r,rfl⟩ : ∃ r, w = 2*k+r+2 := ⟨w-2*k-2,by omega⟩
  have lo := count_frame n k r 0 (by decide)
  have hi := count_frame n k r 1 (by decide)
  simp only [Nat.add_zero,Nat.cast_zero] at lo
  rw [Nat.cast_one] at hi
  rw [lo,hi]
  have cut : threshold 2 k r = 2*(2*k+r+2)+k := by simp [threshold]; omega
  have e := source_threshold (by decide : 0 < 2) k r n
  dsimp only at e
  rw [cut] at e
  refine ⟨e.1,e.2,?_⟩
  intro g
  rw [← cut] at g
  subst n
  simpa using first_difference (by decide : 0 < 2) k r

end DirectedAnimals.Quota
