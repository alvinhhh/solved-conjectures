import AnimalSource
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Partitioning a fixed-area set of animals by all its row populations. -/

namespace DirectedAnimals.Quota

open List Acute
open scoped Classical

open Finset

def absolute (A : Shape) (i : ℤ) : Pops := fun y => pop A (y-i)

abbrev Fixed (d n : ℕ) (s : Finset ℤ) (i : ℤ) :=
  {A : Shape // AnimalAt d A ∧ A.card = n ∧ occupied (absolute A i) s}

def extend (s : Finset ℤ) (n : ℕ) (f : s → Fin (n+1)) : Pops :=
  fun y => if h : y ∈ s then (f ⟨y,h⟩).val else 0

noncomputable def profiles (s : Finset ℤ) (n : ℕ) : Finset Pops :=
  (Finset.univ.image (extend s n)).filter (fun P => occupied P s ∧ ∑ y ∈ s, P y = n)

variable {d n : ℕ} {i : ℤ} {s : Finset ℤ} {A : Shape} {P : Pops}

theorem mem_profiles :
    P ∈ profiles s n ↔ occupied P s ∧ ∑ y ∈ s, P y = n := by
  rw [profiles,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨hp,hm⟩
  have small (y : s) : P y ≤ n := by
    rw [← hm]
    exact Finset.single_le_sum (fun z _ => Nat.zero_le (P z)) y.property
  let f : s → Fin (n+1) := fun y => ⟨P y, Nat.lt_succ_of_le (small y)⟩
  refine Finset.mem_image.mpr ⟨f,Finset.mem_univ _,?_⟩
  funext y
  by_cases h : y ∈ s
  · simp [extend,h,f]
  have : P y = 0 := Nat.eq_zero_of_not_pos (fun b => h ((hp y).mpr b))
  simp [extend,h,this]

theorem site_pop (A : Shape) (i y : ℤ) :
    absolute A i y = (A.filter (fun p => i+p.2 = y)).card := by
  unfold absolute pop
  congr 1
  ext p
  simp only [Finset.mem_filter,show p.2 = y-i ↔ i+p.2 = y by omega]

theorem absolute_sum (h : occupied (absolute A i) s) :
    ∑ y ∈ s, absolute A i y = A.card := by
  have ok (p : Site) (hp : p ∈ A) : i+p.2 ∈ s := by
    rw [h,site_pop,Finset.card_pos]
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  simp_rw [site_pop]
  rw [Finset.sum_card_fiberwise_eq_card_filter A s (fun p => i+p.2),
      Finset.filter_true_of_mem ok]

theorem alignment (h : ∀ y, pop A y = view P i y) :
    absolute A i = P := by
  funext y
  simp only [absolute,h,view,show i+(y-i) = y by omega]

abbrev ByProfile (d n : ℕ) (s : Finset ℤ) (i : ℤ) :=
  (P : profiles s n) × AtProfile d (view P.val i)

noncomputable def split_by_profile (a : Fixed d n s i) : ByProfile d n s i :=
  ⟨⟨absolute a.val i,mem_profiles.mpr ⟨a.property.2.2,
    (absolute_sum a.property.2.2).trans a.property.2.1⟩⟩,
    a.val,a.property.1,fun y => by simp [view,absolute]⟩

theorem profile_bijective (d n : ℕ) (s : Finset ℤ) (i : ℤ) :
    Function.Bijective (split_by_profile (d:=d) (n:=n) (s:=s) (i:=i)) := by
  constructor
  · intro a b e
    exact Subtype.ext (congrArg (fun x : ByProfile d n s i => x.2.val) e)
  · rintro ⟨⟨P,hP⟩,A,g,h⟩
    have eq : absolute A i = P := alignment h
    subst P
    obtain ⟨b,e⟩ := mem_profiles.mp hP
    exact ⟨⟨A,g,(absolute_sum b).symm.trans e,b⟩,rfl⟩

theorem by_profile (hd : 0 < d) (n : ℕ) (hi : i ∈ s) :
    Nat.card (Fixed d n s i) = ∑ P ∈ profiles s n, rooted d P i := by
  have f (P : profiles s n) : Finite (AtProfile d (view P.val i)) := by
    have h := (mem_profiles.mp P.property).1
    exact finite_profile (view_active h i) hd (by simpa [view] using (h i).mp hi)
  rw [Nat.card_congr (Equiv.ofBijective _ (profile_bijective d n s i)),Nat.card_sigma]
  exact Finset.sum_coe_sort (profiles s n) (fun P => rooted d P i)

end DirectedAnimals.Quota
