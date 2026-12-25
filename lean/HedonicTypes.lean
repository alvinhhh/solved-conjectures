import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nash deviations on four neighborhood types

The two independent classes are Y and A. Fix the coalition containing X.
The outside coalitions have Y and A counts p and b. Stability against
joining X gives the two pointwise inequalities in no_split, even if an
outside coalition also contains the W clique.
-/
namespace HedonicTypes
open Finset

/-- The possible number O of outside A vertices is squeezed between
    consecutive integers when Q is positive. -/
theorem window {k s a y Q O : ℕ}
    (ha : a = k*(s+1)+1) (hgap : (k+2)*y < s) (hQ : Q ≤ y)
    (lo : Q*a ≤ (s+1)*O) (hi : s*O ≤ Q*(a+1)) : Q = 0 ∧ O = 0 := by
  subst a
  have hs : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hgap
  have less : O < k*Q+1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le s)
    linarith [Nat.mul_le_mul_left (k+2) hQ]
  have le : O ≤ k*Q := by omega
  have hz : Q = 0 := by
    have h := Nat.mul_le_mul_left (s+1) le
    nlinarith
  rw [hz] at le
  simp only [Nat.mul_zero] at le
  exact ⟨hz, Nat.eq_zero_of_le_zero le⟩

/-- Cross-multiplied Nash tests for all outside coalitions force both
    independent classes into X if W is away. The remaining X-to-W
    deviation rules out this separation. -/
theorem no_split {I : Type} [Fintype I] {k x y a w r u : ℕ} (p b : I → ℕ)
    (hy : r + ∑ i, p i = y) (ha : u + ∑ i, b i = a)
    (modulus : a = k*(x+y+1)+1) (gap : (k+2)*y < x+y)
    (threat : a+(x+y) < (y+1)*(w+1))
    (leaves : ∀ i, (x+r)*b i ≤ p i*(u+1))
    (buyers : ∀ i, p i*u ≤ (x+r+1)*b i)
    (clique : r = y → u = a → (y+1)*(w+1) ≤ a+(x+y)) : False := by
  have h₁ := sum_le_sum (s := univ) (fun i _ => leaves i)
  have h₂ := sum_le_sum (s := univ) (fun i _ => buyers i)
  rw [← mul_sum, ← sum_mul] at h₁
  rw [← sum_mul, ← mul_sum] at h₂
  have hq : ∑ i, p i ≤ y := by omega
  have lo : (∑ i, p i)*a ≤ (x+y+1)*(∑ i, b i) := by
    rw [← ha, ← hy]
    linarith
  have hi : (x+y)*(∑ i, b i) ≤ (∑ i, p i)*(a+1) := by
    rw [← hy, ← ha]
    linarith
  obtain ⟨hY,hA⟩ := window modulus gap hq lo hi
  exact (not_le_of_gt threat) (clique (by omega) (by omega))

/-- When the cliques are together, the indicated large coalition already
    contains at least a vertices from W and A. -/
theorem dilution {I : Type} [Fintype I] {l w x y a r u : ℕ} (p b : I → ℕ)
    (hy : r + ∑ i, p i = y) (ha : u + ∑ i, b i = a) (py : 0 < y)
    (hx : x = (l+2)*y) (cap : a+w+1 ≤ (l+3)*w)
    (leaves : ∀ i, (x+r)*b i ≤ p i*(w+u+1)) : a ≤ w+u := by
  have hh := sum_le_sum (s := univ) (fun i _ => leaves i)
  rw [← mul_sum, ← sum_mul] at hh
  have hq : ∑ i, p i ≤ y := by omega
  have t : x*(∑ i, b i) ≤ y*(w+u+1) :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right x r))
      (le_trans hh (Nat.mul_le_mul_right _ hq))
  rw [hx] at t
  have u1 : (l+2)*(∑ i, b i) ≤ w+u+1 := by
    apply le_of_mul_le_mul_left _ py
    linarith
  rw [← ha] at cap
  have u2 : (l+3)*(∑ i, b i) ≤ (l+3)*w := by linarith
  have u3 := le_of_mul_le_mul_left u2 (by omega : 0 < l+3)
  omega

/-- A family of integral parameters witnessing the strict gap. -/
theorem parameters {m : ℕ} (hm : 5 ≤ m) :
    let k := m^2
    let x := (k+2)*m
    let a := k*(x+m+1)+1
    let w := m^4
    (k+2)*m < x+m ∧ a+(x+m) < (m+1)*(w+1) ∧
    a+w+1 ≤ (k+3)*w ∧ w+x+m+a ≤ 2*m^5 ∧
    4*m^4 > m*(3*m^3+6*m) := by
  dsimp only
  have h₂ : 5*m ≤ m^2 := by nlinarith
  have h₃ : 5*m^2 ≤ m^3 := by nlinarith [Nat.mul_le_mul_right (m^2) hm]
  have h₄ : 5*m^3 ≤ m^4 := by nlinarith [Nat.mul_le_mul_right (m^3) hm]
  have h₅ : 5*m^4 ≤ m^5 := by nlinarith [Nat.mul_le_mul_right (m^4) hm]
  have h₆ : 5*m^5 ≤ m^6 := by nlinarith [Nat.mul_le_mul_right (m^5) hm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Exclusion of separate cliques for the displayed infinite family. -/
theorem four_types {I : Type} [Fintype I] {m r u : ℕ} (hm : 5 ≤ m) (p b : I → ℕ)
    (hy : r + ∑ i, p i = m)
    (ha : u + ∑ i, b i = m^2*((m^2+2)*m+m+1)+1)
    (leaves : ∀ i, ((m^2+2)*m+r)*b i ≤ p i*(u+1))
    (buyers : ∀ i, p i*u ≤ ((m^2+2)*m+r+1)*b i)
    (clique : r = m → u = m^2*((m^2+2)*m+m+1)+1 →
      (m+1)*(m^4+1) ≤ m^2*((m^2+2)*m+m+1)+1+((m^2+2)*m+m)) : False := by
  obtain ⟨gap,threat,_⟩ := parameters hm
  exact no_split (k := m^2) (w := m^4) (x := (m^2+2)*m)
    p b hy ha rfl gap threat leaves buyers clique

/-- A path vertex on the large side of a boundary has at most two
    friends on that side. It would strictly prefer crossing. -/
theorem feedback_boundary {N large small inside across : ℕ}
    (hl : 2*N+2 ≤ large) (hs : small < N) (hi : inside ≤ 2) (ha : 1 ≤ across) :
    inside*(small+1) < across*large := by
  have h₁ := Nat.mul_le_mul_right (small+1) hi
  have h₂ := Nat.mul_le_mul_right large ha
  linarith

/-- The matching count in triangle-free graphs with no K₂,₃.
    A partition into m nontrivial stars has welfare at least m. -/
theorem repack {m l edges : ℕ} (hm : 2 ≤ m)
    (h : edges ≤ m^2+l) : 2*edges ≤ m*(2*m+l) := by
  linarith [Nat.mul_le_mul_right l hm]


/-- The four potentially binding deviation tests when an independent
    middle class is split. x and y count the non-middle vertices. -/
theorem balanced {b₁ b₂ x y : ℕ}
    (lower : b₁*(x+y+1) < (b₁+b₂)*(x+1))
    (upper : (b₁+b₂)*x ≤ b₁*(x+y+1))
    (hx : b₂ ≤ x) (hy : b₁ ≤ y) :
    b₂*(x+b₁) ≤ b₁*(y+b₂+1) ∧
    b₁*(y+b₂) ≤ b₂*(x+b₁+1) ∧
    y*(x+b₁) ≤ x*(y+b₂+1) ∧
    x*(y+b₂) ≤ y*(x+b₁+1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Size, number of friends, and a welfare change in units of 1/30.
    For a departure this is the loss, for a destination a lower bound
    on the gain after repartitioning. -/
abbrev Row := ℕ × ℕ × ℕ

def origins : List Row :=
  [(1,0,0), (2,1,30), (3,1,10), (4,1,5), (4,1,0), (5,2,12)]

def destinations : List Row :=
  [(1,1,30), (2,1,10), (2,2,30),
   (3,1,5), (3,2,20), (3,3,35),
   (4,1,25), (4,2,25), (4,3,25),
   (3,1,0), (3,2,15), (3,3,30),
   (4,1,10), (4,2,30), (4,3,30),
   (4,1,15), (4,2,15),
   (5,1,18), (5,2,18), (5,3,18)]

def better (a b : Row) : Prop :=
  a.2.2 < b.2.2 ∨
    (a = (1,0,0) ∧ b = (3,1,0)) ∨ (a = (2,1,30) ∧ b = (2,2,30))

instance decidableBetter (a b : Row) : Decidable (better a b) := by
  unfold better
  infer_instance

/-- Under the degree cap, a strictly profitable move increases welfare
    after repartitioning or is one of the two paw-producing ties. -/
theorem local_table {a b : Row} (ha : a ∈ origins) (hb : b ∈ destinations)
    (cap : a.2.1 + b.2.1 ≤ 3) (strict : a.2.1 * (b.1+1) < b.2.1 * a.1) :
    better a b := by
  have matrix : origins.all (fun u => destinations.all (fun v =>
      decide (u.2.1 + v.2.1 ≤ 3 → u.2.1 * (v.1+1) < v.2.1 * u.1 → better u v))) =
      true := by decide +kernel
  have row := List.all_eq_true.mp matrix a ha
  have cell := List.all_eq_true.mp row b hb
  exact of_decide_eq_true cell cap strict

end HedonicTypes

#print axioms HedonicTypes.window
#print axioms HedonicTypes.no_split
#print axioms HedonicTypes.dilution
#print axioms HedonicTypes.parameters
#print axioms HedonicTypes.four_types
#print axioms HedonicTypes.feedback_boundary
#print axioms HedonicTypes.repack
#print axioms HedonicTypes.balanced
#print axioms HedonicTypes.Row
#print axioms HedonicTypes.origins
#print axioms HedonicTypes.destinations
#print axioms HedonicTypes.better
#print axioms HedonicTypes.decidableBetter
#print axioms HedonicTypes.local_table
