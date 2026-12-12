import SplcDemand
import Mathlib.Data.Rat.BigOperators

/-! Rational arithmetic for a market already written on its common
subdivision. The certification of a report will not require a real oracle. -/
namespace SplcMarket

structure Table (I J K : Type) where
  B : ℚ
  budget : I → ℚ
  len : J → K → ℚ
  slope : I → J → K → ℚ

namespace Table

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder K]
    {M : Market I J K} (D : Table I J K)

structure Represents (M : Market I J K) : Prop where
  total : (D.B : ℝ) = M.B
  budget : ∀ i, (D.budget i : ℝ) = M.budget i
  len : ∀ j k, (D.len j k : ℝ) = M.len j k
  slope : ∀ i j k, (D.slope i j k : ℝ) = M.slope i j k
  order : ∀ i j, Antitone (M.slope i j)

def payment (p x : J → ℚ) := ∑ j, p j * x j

def utility (i : I) (x : J → ℚ) := ∑ j, ∑ k,
  D.slope i j k * min (D.len j k)
    (max (x j - ∑ u ∈ Finset.univ.filter (fun a => a < k), D.len j u) 0)

/-- Rational division has value zero at denominator zero. This duplicates
the baseline candidate and does not create another slope. -/
def candidate (i : I) (p : J → ℚ) : Option (J × K) → ℚ
  | none => 0
  | some (j,k) => D.slope i j k / p j

def bound (i : I) (p : J → ℚ) (μ : ℚ) :=
  μ * D.budget i + ∑ j, ∑ k, max 0 (D.slope i j k - μ * p j) * D.len j k

def demand (i : I) (x p : J → ℚ) (ε : ℚ) : Prop :=
  ∃ a : Option (J × K), D.bound i p (D.candidate i p a) ≤ D.utility i x + ε

variable {D} {i : I}

theorem payment_cast (p x : J → ℚ) :
    (payment p x : ℝ) = charge (fun j => p j) (fun j => x j) := by
  simp only [payment,charge,Rat.cast_sum,Rat.cast_mul]

theorem Represents.utility_cast (h : D.Represents M) (i : I) (x : J → ℚ) :
    (D.utility i x : ℝ) =
      ∑ j, ∑ k, M.slope i j k * front (M.len j) (x j) k := by
  simp only [utility,front,Rat.cast_sum,Rat.cast_mul,Rat.cast_min,Rat.cast_max,
    Rat.cast_sub,Rat.cast_zero,h.slope,h.len]

theorem Represents.candidate_set (h : D.Represents M) (i : I) (p : J → ℚ)
    (hp : ∀ j, 0 ≤ (p j : ℝ)) (μ : ℝ) :
    μ ∈ (M.sack i hp).multipliers ↔ ∃ a, μ = (D.candidate i p a : ℝ) := by
  rw [Sack.multipliers,Finset.mem_insert]
  constructor
  · rintro (rfl | ht)
    · exact ⟨none, by simp [candidate]⟩
    obtain ⟨⟨j,k⟩,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨some (j,k), by simp only [candidate,Rat.cast_div,h.slope,Market.sack]⟩
  · rintro ⟨_ | ⟨j,k⟩,rfl⟩
    · left
      simp [candidate]
    · right
      exact Finset.mem_image.mpr ⟨(j,k),Finset.mem_univ _,
        by simp only [candidate,Rat.cast_div,h.slope,Market.sack]⟩

theorem Represents.bound_cast (h : D.Represents M) (i : I) (p : J → ℚ)
    (hp : ∀ j, 0 ≤ (p j : ℝ)) (μ : ℚ) :
    (D.bound i p μ : ℝ) = (M.sack i hp).bound μ := by
  simp only [bound,Sack.bound,Market.sack,Rat.cast_add,Rat.cast_mul,Rat.cast_sum,
    Rat.cast_max,Rat.cast_sub,Rat.cast_zero,h.budget,h.slope,h.len,Fintype.sum_prod_type]

theorem Represents.demand_iff (h : D.Represents M) (i : I) (p x : J → ℚ)
    (hp : ∀ j, 0 ≤ (p j : ℝ)) (ε : ℚ) :
    D.demand i x p ε ↔ ∃ μ ∈ (M.sack i hp).multipliers, (M.sack i hp).bound μ ≤
      (∑ j, ∑ k, M.slope i j k * front (M.len j) (x j) k) + (ε : ℝ) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨_,(h.candidate_set i p hp _).mpr ⟨a,rfl⟩,?_⟩
    rw [← h.bound_cast i p hp,← h.utility_cast i x,← Rat.cast_add]
    exact Rat.cast_le.mpr ha
  · rintro ⟨μ,hμ,hb⟩
    obtain ⟨a,rfl⟩ := (h.candidate_set i p hp μ).mp hμ
    refine ⟨a,(Rat.cast_le (K := ℝ)).mp ?_⟩
    rw [h.bound_cast i p hp,Rat.cast_add,h.utility_cast i x]
    exact hb

end Table
end SplcMarket

#print axioms SplcMarket.Table
#print axioms SplcMarket.Table.Represents
#print axioms SplcMarket.Table.payment
#print axioms SplcMarket.Table.utility
#print axioms SplcMarket.Table.candidate
#print axioms SplcMarket.Table.bound
#print axioms SplcMarket.Table.demand
#print axioms SplcMarket.Table.payment_cast
#print axioms SplcMarket.Table.Represents.utility_cast
#print axioms SplcMarket.Table.Represents.candidate_set
#print axioms SplcMarket.Table.Represents.bound_cast
#print axioms SplcMarket.Table.Represents.demand_iff
