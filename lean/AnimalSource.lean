import AnimalProfile
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Moving the root changes one order. The conditional source law is proportional to a binomial coefficient. -/

namespace DirectedAnimals.Quota

open List Acute
open scoped Classical

def occupied (P : Pops) (s : Finset ℤ) : Prop := ∀ y, y ∈ s ↔ 0 < P y

def view (P : Pops) (k : ℤ) : Pops := fun y => P (k+y)

def toward (k y : ℤ) := if k < y then y-1 else y+1

noncomputable def rooted (d : ℕ) (P : Pops) (k : ℤ) :=
  Nat.card (AtProfile d (view P k))

def term (d : ℕ) (P : Pops) (k y : ℤ) := ways d (P (toward k y)) (P y)

variable {P : Pops} {s : Finset ℤ} {d : ℕ} {i j k : ℤ}

theorem view_active (hs : occupied P s) (k : ℤ) :
    active (view P k) ((s.erase k).image fun y => y-k) := by
  intro y
  simp only [Finset.mem_image,Finset.mem_erase,view]
  constructor
  · rintro ⟨z,⟨e,f⟩,rfl⟩
    rw [show k+(z-k) = z by omega]
    exact ⟨by omega,(hs _).mp f⟩
  rintro ⟨a,b⟩
  exact ⟨k+y,⟨by omega,(hs _).mpr b⟩,by omega⟩

theorem root_product (hs : occupied P s) (hd : 0 < d) (hk : k ∈ s) :
    rooted d P k = ∏ y ∈ s.erase k, term d P k y := by
  have h := view_active hs k
  rw [rooted,profile_count h hd (by simpa [view] using (hs k).mp hk)]
  rw [Finset.prod_image (by intro a _ b _ e; dsimp at e; omega)]
  apply Finset.prod_congr rfl
  intro y _
  have e : k+parRow (y-k) = toward k y := by unfold parRow toward; split_ifs <;> omega
  simp only [view,term,e,show k+(y-k)=y by omega]

theorem reverse_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (d : ℕ) :
    ways d a b * b.choose d = ways d b a * a.choose d := by
  by_cases e : d ≤ a
  · by_cases f : d ≤ b
    · simp only [ways,ite_eq_right (Nat.ne_of_gt ha),ite_eq_right (Nat.ne_of_gt hb),
        ite_eq_left e,ite_eq_left f]
      rw [Nat.choose_mul f,Nat.choose_mul e,show b-d+a = a-d+b by omega]
      exact congrArg _ (Nat.choose_symm_of_eq_add (by omega : a-d+b-d = (b-d)+(a-d)))
    simp [ways,f,Nat.ne_of_gt ha,Nat.choose_eq_zero_of_lt (by omega : b < d)]
  simp [ways,e,Nat.ne_of_gt hb,Nat.choose_eq_zero_of_lt (by omega : a < d)]

theorem edge (hs : occupied P s) (hd : 0 < d) (hi : i ∈ s) (hj : i+1 ∈ s) :
    rooted d P i * (P (i+1)).choose d = rooted d P (i+1) * (P i).choose d := by
  have a : i+1 ∈ s.erase i := Finset.mem_erase.mpr ⟨by omega,hj⟩
  have b : i ∈ s.erase (i+1) := Finset.mem_erase.mpr ⟨by omega,hi⟩
  have same : (∏ y ∈ (s.erase i).erase (i+1), term d P i y) =
      ∏ y ∈ (s.erase (i+1)).erase i, term d P (i+1) y := by
    rw [Finset.erase_right_comm]
    refine Finset.prod_congr rfl ?_
    intro y hy
    simp only [Finset.mem_erase] at hy
    have e : toward i y = toward (i+1) y := by unfold toward; split_ifs <;> omega
    simp [term,e]
  rw [root_product hs hd hi,root_product hs hd hj,← Finset.prod_erase_mul _ _ a,
      ← Finset.prod_erase_mul _ (term d P (i+1)) b,same,mul_assoc,mul_assoc]
  have x : toward i (i+1) = i := by unfold toward; split <;> omega
  have y : toward (i+1) i = i+1 := by unfold toward; split <;> omega
  apply congrArg (_ * ·)
  simp only [term,x,y]
  exact reverse_pair ((hs _).mp hi) ((hs _).mp hj) d

theorem enough (hs : occupied P s) (hd : 0 < d) (hi : i ∈ s)
    (hj : j ∈ s) (ne : j ≠ i) (nz : rooted d P i ≠ 0) : d ≤ P (toward i j) := by
  by_contra h
  apply nz
  rw [root_product hs hd hi,← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨ne,hj⟩)]
  simp [term,ways,h,Nat.ne_of_gt ((hs j).mp hj)]

private theorem link {A B C x y z : ℕ} (h : 0 < y)
    (f : A*y = B*x) (g : B*z = C*y) : A*z = C*x := by
  apply Nat.eq_of_mul_eq_mul_right h
  rw [mul_right_comm A z y,f,mul_right_comm B x z,g,mul_right_comm]

theorem ordered_exchange {i j : ℤ} (hs : occupied P s) (hd : 0 < d) (hi : i ∈ s) (hj : j ∈ s)
    (le : i ≤ j) :
    rooted d P i * (P j).choose d = rooted d P j * (P i).choose d := by
  by_cases eq : i = j
  · rw [eq]
  by_cases adj : j = i+1
  · subst j; exact edge hs hd hi hj
  by_cases v : rooted d P i = 0
  · by_cases u : rooted d P j = 0
    · rw [u,v,zero_mul,zero_mul]
    have a := enough hs hd hj hi eq u
    rw [show toward j i = i+1 by unfold toward; split <;> omega] at a
    have t : i+1 ∈ s := (hs _).mpr (by omega)
    exact link (Nat.choose_pos a) (edge hs hd hi t)
      (ordered_exchange hs hd t hj (by omega))
  have a := enough hs hd hi hj (Ne.symm eq) v
  rw [show toward i j = j-1 by unfold toward; split <;> omega] at a
  have t : j-1 ∈ s := (hs _).mpr (by omega)
  have b : j-1+1 ∈ s := by simpa
  have e := edge hs hd t b
  rw [show j-1+1=j by omega] at e
  exact link (Nat.choose_pos a) (ordered_exchange hs hd hi t (by omega)) e
termination_by (j-i).toNat
decreasing_by all_goals omega

theorem exchange (hs : occupied P s) (hd : 0 < d) (hi : i ∈ s) (hj : j ∈ s) :
    rooted d P i * (P j).choose d = rooted d P j * (P i).choose d := by
  rcases le_total i j with h|h
  · exact ordered_exchange hs hd hi hj h
  exact (ordered_exchange hs hd hj hi h).symm

/-- Conditional source probabilities, with the denominators cleared. -/
theorem source_law (hs : occupied P s) (hd : 0 < d) (hi : i ∈ s) :
    rooted d P i * (∑ j ∈ s, (P j).choose d) =
    (∑ j ∈ s, rooted d P j) * (P i).choose d := by
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ hj => exchange hs hd hi hj

/-- Both normalizing factors are positive for a realized profile of at least two rows. -/
theorem denominators (hs : occupied P s) (hd : 0 < d)
    (hi : i ∈ s) (hj : j ∈ s) (ne : j ≠ i) (A : AtProfile d (view P i)) :
    0 < (∑ y ∈ s, rooted d P y) ∧ 0 < ∑ y ∈ s, (P y).choose d := by
  have h : 0 < rooted d P i :=
    realizable_count (view_active hs i) hd (by simpa [view] using (hs i).mp hi) A
  have g := enough hs hd hi hj ne (Nat.ne_of_gt h)
  have u : toward i j ∈ s := (hs _).mpr (hd.trans_le g)
  constructor
  · rw [← Finset.add_sum_erase _ _ hi]
    exact Nat.add_pos_left h _
  rw [← Finset.add_sum_erase _ _ u]
  exact Nat.add_pos_left (Nat.choose_pos g) _

end DirectedAnimals.Quota
