import NestedHits

/-! Track the number of uses of each vertex to bound both the degree and the excluded set. -/
noncomputable section
namespace ReplacementPF.Nested
open Finset
open scoped Classical

variable {X Y I : Type} {L R j q D t m : ℕ}


def limit (q : ℕ) := 16 * q * 4^q
def degree (q : ℕ) := 1 + q * limit q
def total (m q : ℕ) := 2 * 4^q * m

variable [Fintype X]

structure Ledger (q t : ℕ) (w : X → Finset X) (n : X → ℕ) : Prop where
  sum : ∑ x, n x ≤ t * q
  top : ∀ x, n x ≤ limit q
  cost : ∀ x, (w x).card ≤ 1 + q * n x

variable {w : X → Finset X} {n : X → ℕ}

theorem Ledger.cap (a : Ledger q t w n) (x : X) : (w x).card ≤ degree q :=
  (a.cost x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (a.top x)) _)

theorem Ledger.few (a : Ledger q t w n) (pos : 0 < q)
    (steps : t ≤ total (Fintype.card X) q) :
    8 * (univ.filter (fun x => limit q ≤ n x)).card ≤ Fintype.card X := by
  let Z := univ.filter (fun x => limit q ≤ n x)
  have c : Z.card * limit q ≤ t * q := by
    calc
      _ = ∑ _ ∈ Z, limit q := by simp
      _ ≤ ∑ x ∈ Z, n x := sum_le_sum (fun _ h => (mem_filter.mp h).2)
      _ ≤ ∑ x, n x := sum_le_sum_of_subset (subset_univ Z)
      _ ≤ _ := a.sum
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*q*4^q by positivity)
  change 8 * Z.card * _ ≤ _
  calc
    _ = Z.card * limit q := by unfold limit; ring
    _ ≤ total (Fintype.card X) q * q := c.trans (Nat.mul_le_mul_right _ steps)
    _ = _ := by unfold total; ring

theorem Ledger.next (a : Ledger q t w n) {A : Finset X} (card : A.card = q)
    (ok : ∀ x ∈ A, n x < limit q) :
    Ledger q (t+1) (extend w A) (fun x => n x + if x ∈ A then 1 else 0) := by
  constructor
  · rw [sum_add_distrib,← sum_filter]
    have eq : univ.filter (fun x => x ∈ A) = A := by ext; simp
    rw [eq, sum_const,nsmul_eq_mul,mul_one,card,Nat.succ_mul]
    exact Nat.add_le_add_right a.sum _
  · intro x
    by_cases h : x ∈ A
    · rw [ite_eq_left h]; exact ok x h
    rw [ite_eq_right h,add_zero]; exact a.top _
  · intro x
    by_cases h : x ∈ A
    · rw [extend,ite_eq_left h,ite_eq_left h,Nat.mul_succ,← add_assoc]
      exact (card_union_le _ _).trans (Nat.add_le_add (a.cost x) card.le)
    rw [extend,ite_eq_right h,ite_eq_right h,add_zero]
    exact a.cost _

end ReplacementPF.Nested

#print axioms ReplacementPF.Nested.limit
#print axioms ReplacementPF.Nested.degree
#print axioms ReplacementPF.Nested.total
#print axioms ReplacementPF.Nested.Ledger
#print axioms ReplacementPF.Nested.Ledger.cap
#print axioms ReplacementPF.Nested.Ledger.few
#print axioms ReplacementPF.Nested.Ledger.next
