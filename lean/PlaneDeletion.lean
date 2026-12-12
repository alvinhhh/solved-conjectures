import PlaneIncidence
import Mathlib.Data.Nat.Choose.Bounds

/-! Counting sets with at least two collinear triples by deleting one point. -/

namespace SteinerTime
open Finset
noncomputable section
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

def badSlice (D : Family α) (k : ℕ) : Family α :=
  (full α k).filter fun E => 1 < col D 3 E

private def triples (D : Family α) (E : Finset α) : Family α :=
  (E.powersetCard 3).filter fun T => 0 < through D T

private def pairPoints (D : Family α) (P : Finset α) : Finset α :=
  (D.filter (P ⊆ ·)).biUnion id

private def extendPair (D : Family α) (S : Finset α) : Family α :=
  (S.powersetCard 2).biUnion fun P => (pairPoints D P).image (fun x => insert x S)

private def marked (D : Family α) (k : ℕ) : Family α :=
  (full α k).filter fun E => 0 < col D 3 E

variable (D : Family α) (s : ℕ) (hd : Steiner D s)

private theorem marked_le (k : ℕ) :
    (marked D k).card ≤ ∑ S ∈ full α k, col D 3 S := by
  have he : (marked D k).card = ∑ S ∈ full α k, if 0 < col D 3 S then 1 else 0 := by
    unfold marked
    rw [sum_boole, Nat.cast_id]
  rw [he]
  exact sum_le_sum fun S _ => by split <;> omega

include hd

private theorem triples_card (E : Finset α) : (triples D E).card = col D 3 E := by
  rw [col_through]
  have he : (triples D E).card = ∑ T ∈ E.powersetCard 3, if 0 < through D T then 1 else 0 := by
    unfold triples
    rw [sum_boole, Nat.cast_id]
  rw [he]
  apply sum_congr rfl
  intro T hT
  have h := through_le D s hd T (by rw [(mem_powersetCard.mp hT).2]; decide)
  split <;> omega

private theorem pairPoints_card (P : Finset α) (hP : P.card = 2) :
    (pairPoints D P).card ≤ s := by
  calc
    _ ≤ ∑ L ∈ D.filter (P ⊆ ·), L.card := card_biUnion_le
    _ = ∑ _L ∈ D.filter (P ⊆ ·), s :=
      sum_congr rfl fun L hL => hd.uniform L (mem_filter.mp hL).1
    _ = _ := by
      rw [sum_const, smul_eq_mul]
      change through D P * s = s
      rw [hd.pair P hP, one_mul]

private theorem extendPair_card (S : Finset α) :
    (extendPair D S).card ≤ S.card.choose 2 * s := by
  calc
    _ ≤ ∑ P ∈ S.powersetCard 2, ((pairPoints D P).image (fun x => insert x S)).card :=
      card_biUnion_le
    _ ≤ ∑ _P ∈ S.powersetCard 2, s := sum_le_sum fun P hP =>
      card_image_le.trans (pairPoints_card D s hd P (mem_powersetCard.mp hP).2)
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard]

private theorem bad_subset (k : ℕ) :
    badSlice D (k+1) ⊆ (marked D k).biUnion (extendPair D) := by
  intro E hE
  obtain ⟨hE,ht⟩ := mem_filter.mp hE
  have he := (mem_powersetCard.mp hE).2
  rw [← triples_card D s hd E] at ht
  obtain ⟨T,hT,U,hU,hne⟩ := one_lt_card.mp ht
  obtain ⟨hT,hT'⟩ := mem_filter.mp hT
  obtain ⟨hU,hU'⟩ := mem_filter.mp hU
  obtain ⟨ht,hct⟩ := mem_powersetCard.mp hT
  obtain ⟨hu,hcu⟩ := mem_powersetCard.mp hU
  have hdiff : ∃ x ∈ U, x ∉ T := by
    by_contra hn
    apply hne
    symm
    apply eq_of_subset_of_card_le _ (by omega)
    intro x hx
    by_contra hn'
    exact hn ⟨x,hx,hn'⟩
  obtain ⟨x,hx,hx'⟩ := hdiff
  have he' := hu hx
  refine mem_biUnion.mpr ⟨E.erase x, mem_filter.mpr ⟨?_,?_⟩, ?_⟩
  · exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem he', he]; omega⟩
  · rw [← triples_card D s hd]
    exact card_pos.mpr ⟨T,mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_erase.mpr ⟨ht,hx'⟩,hct⟩,hT'⟩⟩
  · unfold through at hU'
    obtain ⟨L,hL⟩ := card_pos.mp hU'
    obtain ⟨hL,hUL⟩ := mem_filter.mp hL
    have hP : U.erase x ∈ (E.erase x).powersetCard 2 :=
      mem_powersetCard.mpr ⟨erase_subset_erase x hu, by rw [card_erase_of_mem hx,hcu]⟩
    have hxL : x ∈ pairPoints D (U.erase x) :=
      mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨hL,(erase_subset x U).trans hUL⟩,hUL hx⟩
    exact mem_biUnion.mpr ⟨U.erase x,hP,mem_image.mpr ⟨x,hxL,insert_erase he'⟩⟩

/-- Every bad set of size k+1 is obtained by extending a k-set which still
contains a collinear triple. The added point lies on the line of a pair. -/
theorem deletion_count (k : ℕ) :
    (badSlice D (k+1)).card ≤ (∑ S ∈ full α k, col D 3 S) * (k.choose 2 * s) := by
  calc
    _ ≤ ((marked D k).biUnion (extendPair D)).card := card_le_card (bad_subset D s hd k)
    _ ≤ ∑ S ∈ marked D k, (extendPair D S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ marked D k, k.choose 2 * s := by
      refine sum_le_sum fun S hS => ?_
      have hc : S.card = k := (mem_powersetCard.mp (mem_filter.mp hS).1).2
      simpa only [hc] using extendPair_card D s hd S
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (marked_le D k)

end
end SteinerTime

/-! The deletion bound normalized by the size of the uniform slice. -/

namespace SteinerTime
open Finset
noncomputable section
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

theorem choose_major (i k h : ℕ) (hik : i ≤ k) :
    (i.choose h : ℝ) ≤ (1+(k:ℝ))^h := by
  have hi : (i:ℝ) ≤ k := by exact_mod_cast hik
  have he : (i.choose h : ℝ) ≤ (i:ℝ)^h := by exact_mod_cast Nat.choose_le_pow i h
  exact he.trans (pow_le_pow_left₀ (Nat.cast_nonneg i) (by linarith) h)

variable (D : Family α) (s : ℕ) (hd : Steiner D s)
include hd

theorem avg_three (k : ℕ) (hk : k ≤ Fintype.card α) :
    avg k (fun E => (col D 3 E : ℝ)) = (k.choose 3 : ℝ) * tau α s := by
  have h3 := hd.small.trans hd.proper.le
  rw [(avg_col D s hd k 3 hk (by decide) h3).1, density_three D s hd]

private theorem transport_count (k : ℕ) (hk : 2*(k+1) ≤ Fintype.card α) :
    ((Fintype.card α).choose k : ℝ) * s ≤
      ((Fintype.card α).choose (k+1) : ℝ) * (1 + ((k+1 : ℕ) : ℝ)) * (4 / rep α s) := by
  let n := Fintype.card α
  have hr := rep_pos D s hd
  have h₁ : (2:ℝ) * rep α s < n := (size_bounds D s hd).1
  have h₂ : rep α s * ((s:ℝ)-1) = (n:ℝ)-1 := rep_mul D s hd
  have hk' : (2:ℝ) * ((k:ℝ)+1) ≤ n := by exact_mod_cast hk
  have hm : (s:ℝ) * rep α s ≤ 4 * ((n-k:ℕ) : ℝ) := by
    rw [Nat.cast_sub (show k ≤ n by unfold n; omega)]
    linarith
  have hc : (n.choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) =
      (n.choose k : ℝ) * ((n-k : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n k
  rw [← mul_div_assoc, le_div_iff₀ hr]
  calc
    _ = (n.choose k : ℝ) * ((s:ℝ) * rep α s) := mul_assoc _ _ _
    _ ≤ (n.choose k : ℝ) * (4 * ((n-k:ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (n.choose (k+1) : ℝ) * ((k+1 : ℕ) : ℝ) * 4 := by rw [hc]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : ((k+1 : ℕ) : ℝ) ≤ 1+((k+1 : ℕ) : ℝ))
        (by positivity)) (by positivity)

theorem bad_mass (k : ℕ) (hk : 2*k ≤ Fintype.card α) :
    ((badSlice D k).card : ℝ) ≤
      ((Fintype.card α).choose k : ℝ) * (4 * (1+(k:ℝ))^6 / (rep α s)^2) := by
  cases k with
  | zero =>
    have he : badSlice D 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro E hE
      obtain ⟨he,ht⟩ := mem_filter.mp hE
      have h := col_le D s hd 3 (by decide) E
      rw [(mem_powersetCard.mp he).2] at h
      simp at h
      omega
    rw [he, card_empty, Nat.cast_zero]
    positivity
  | succ k =>
    let X : ℝ := 1 + ((k+1 : ℕ) : ℝ)
    let B : ℝ := (Fintype.card α).choose k
    let A : ℝ := (Fintype.card α).choose (k+1)
    have hx : 0 ≤ X := by unfold X; positivity
    have ha : 0 ≤ A := Nat.cast_nonneg _
    have hr := rep_pos D s hd
    have ht : 0 ≤ tau α s := (show 0 ≤ 1 / (2 * rep α s) by positivity).trans
      (tau_bounds D s hd).1
    have hk' : k ≤ Fintype.card α := by omega
    have hb : 0 < B := by unfold B; exact_mod_cast Nat.choose_pos hk'
    have hsum : ((∑ S ∈ full α k, col D 3 S : ℕ) : ℝ) = (k.choose 3 : ℝ) * tau α s * B := by
      rw [Nat.cast_sum]
      exact (div_eq_iff hb.ne').mp (avg_three D s hd k hk')
    have hdels : ((badSlice D (k+1)).card : ℝ) ≤
        ((∑ S ∈ full α k, col D 3 S : ℕ) : ℝ) * ((k.choose 2 : ℝ) * s) := by
      exact_mod_cast deletion_count D s hd k
    rw [hsum] at hdels
    have hc : (k.choose 3 : ℝ) * (k.choose 2 : ℝ) ≤ X^3 * X^2 :=
      mul_le_mul (choose_major k (k+1) 3 (by omega)) (choose_major k (k+1) 2 (by omega))
        (by positivity) (pow_nonneg hx _)
    have hs : B * (s:ℝ) ≤ A * X * (4 / rep α s) := transport_count D s hd k hk
    calc
      _ ≤ (k.choose 3 : ℝ) * tau α s * B * ((k.choose 2 : ℝ) * s) := hdels
      _ = B * s * ((k.choose 3 : ℝ) * (k.choose 2 : ℝ)) * tau α s := by ring
      _ ≤ (A * X * (4 / rep α s)) * (X^3 * X^2) * (1 / rep α s) :=
        mul_le_mul (mul_le_mul hs hc (by positivity) (by positivity))
          (tau_bounds D s hd).2 ht (by positivity)
      _ = A * (4 * X^6 / (rep α s)^2) := by ring

end
end SteinerTime

#print axioms SteinerTime.deletion_count
#print axioms SteinerTime.choose_major
#print axioms SteinerTime.avg_three
#print axioms SteinerTime.bad_mass
