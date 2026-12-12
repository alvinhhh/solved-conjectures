import LineChain

/-! Bounded tests for the port predicate. The inverse of an injection
on a finite interval is found by searching that interval. -/
namespace KuhnLine
open Equiv
variable {d n : ℕ}

def distinct {k : ℕ} (r : Fin k → Fin k) : Bool :=
  decide (∀ i j, r i = r j → i = j)

theorem distinct_iff {k : ℕ} (r : Fin k → Fin k) :
    distinct r = true ↔ Function.Injective r := by
  rw [distinct,decide_eq_true_eq]
  exact ⟨fun h _ _ => h _ _,fun h _ _ he => h he⟩

def inverseOrder {k : ℕ} (r : Fin k → Fin k) (h : distinct r = true) : Order k :=
  let inj := (distinct_iff r).mp h
  let sur := Finite.surjective_of_injective inj
  { toFun := r
    invFun := fun j => Fin.find (fun i => r i = j) (sur j)
    left_inv := fun i => inj (Fin.find_spec (sur (r i)))
    right_inv := fun j => Fin.find_spec (sur j) }

/-- Count inversions rather than searching over all permutations. -/
def parity (π : Order d) : ℤ := Perm.signAux π

theorem parity_eq (π : Order d) : parity π = (Perm.sign π : ℤ) := by
  unfold parity
  have he : Perm.signAux π = Perm.sign π := by
    induction π using Perm.swap_induction_on with
    | one => simp
    | swap_mul σ x y nxy ih =>
      rw [Perm.signAux_mul,Perm.sign_mul,Perm.signAux_swap nxy,Perm.sign_swap nxy,ih]
  rw [he]

def checkOrder (π : Order d) (r : Colors d) (s : ℤ) : Bool :=
  if h : distinct r = true then
    decide ((-1:ℤ)^d * parity π * parity (inverseOrder r h) = s)
  else false

theorem checkOrder_iff (π : Order d) (r : Colors d) (s : ℤ) :
    checkOrder π r s = true ↔ ∃ P : Order (d+1), (∀ i, P i = r i) ∧ direction π P = s := by
  constructor
  · unfold checkOrder
    split
    · next h =>
      rw [decide_eq_true_eq,parity_eq,parity_eq]
      exact fun he => ⟨_,fun _ => rfl,he⟩
    · simp
  · rintro ⟨P,a,t⟩
    have h : distinct r = true := by
      rw [← funext a,distinct_iff]
      exact P.injective
    have hp : inverseOrder r h = P := by ext i : 1; exact (a i).symm
    rw [checkOrder,dite_eq_left h,decide_eq_true_eq,hp,parity_eq,parity_eq]
    exact t

def testPort (n : ℕ) (L : Colors d) (π : Order d) (s : ℤ) :
    Option (Fin (d+1)) → Bool
  | none => decide (d < n) && checkOrder π L (-s)
  | some h => decide (0 < d) && checkOrder π (fun i => if i = h then Fin.last d else L i) s

theorem testPort_iff (L : Colors d) (π : Order d) (s : ℤ) (i : Option (Fin (d+1))) :
    testPort n L π s i = true ↔ Incident n L π s i := by
  cases i with
  | some h =>
    rw [testPort,Bool.and_eq_true,decide_eq_true_eq,checkOrder_iff]
    rfl
  | none =>
    rw [testPort,Bool.and_eq_true,decide_eq_true_eq,checkOrder_iff,Incident]
    simp only [neg_eq_iff_eq_neg]

end KuhnLine

#print axioms KuhnLine.distinct
#print axioms KuhnLine.distinct_iff
#print axioms KuhnLine.inverseOrder
#print axioms KuhnLine.parity
#print axioms KuhnLine.parity_eq
#print axioms KuhnLine.checkOrder
#print axioms KuhnLine.checkOrder_iff
#print axioms KuhnLine.testPort
#print axioms KuhnLine.testPort_iff
