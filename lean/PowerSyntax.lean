import PowerSpectrum
import Mathlib.ModelTheory.Semantics
import Mathlib.Algebra.Group.Conj

/-!
# An antichain in the first-order language with one binary operation

Translate the small positive fragment into Mathlib's first-order logic.
The two free variables are indexed by Fin 2. Bound variables in the
positive fragment enter on the left, so the environment records the
index of each variable in Mathlib's right-growing tuple.
-/

namespace PowerRelation

inductive Symbol : ℕ → Type
  | product : Symbol 2

def signature : FirstOrder.Language where
  Functions := Symbol
  Relations := fun _ => Empty

instance algebra (S : Type) [Mul S] : signature.Structure S where
  funMap := fun {n} f =>
    match n,f with
    | _,.product => fun a => a 0 * a 1
  RelMap := fun {_} f => nomatch f

abbrev times : signature.Functions 2 := Symbol.product
abbrev Env (n : ℕ) := ℕ → Fin 2 ⊕ Fin n

variable {S : Type} [Semigroup S] {n : ℕ}

def Term.interpret (ρ : Env n) : Term → signature.Term (Fin 2 ⊕ Fin n)
  | var i => .var (ρ i)
  | mul a b => times.apply₂ (a.interpret ρ) (b.interpret ρ)

def shiftEnv (ρ : Env n) : Env (n+1) :=
  push (.inr (Fin.last n)) (Sum.map id Fin.castSucc ∘ ρ)

def Formula.interpret : Formula → {n : ℕ} → Env n → signature.BoundedFormula (Fin 2) n
  | atom a b,_,ρ => (a.interpret ρ).bdEqual (b.interpret ρ)
  | both p q,_,ρ => p.interpret ρ ⊓ q.interpret ρ
  | either p q,_,ρ => p.interpret ρ ⊔ q.interpret ρ
  | bind p,_,ρ => (p.interpret (shiftEnv ρ)).ex

theorem Term.realization (t : Term) (ρ : Env n) (v : Fin 2 → S) (xs : Fin n → S) :
    (t.interpret ρ).realize (Sum.elim v xs) = t.eval (Sum.elim v xs ∘ ρ) := by
  induction t with
  | var => rfl
  | mul a b ha hb =>
    change (a.interpret ρ).realize (Sum.elim v xs) *
      (b.interpret ρ).realize (Sum.elim v xs) = _
    rw [ha,hb]
    rfl

omit [Semigroup S] in
theorem shift_value (ρ : Env n) (v : Fin 2 → S) (xs : Fin n → S) (a : S) :
    (Sum.elim v (Fin.snoc xs a) ∘ shiftEnv ρ) = push a (Sum.elim v xs ∘ ρ) := by
  funext i
  cases i with
  | zero =>
    exact Fin.snoc_last (α := fun _ : Fin (n+1) => S) a xs
  | succ i =>
    change Sum.elim v (Fin.snoc xs a) (Sum.map id Fin.castSucc (ρ i)) =
      Sum.elim v xs (ρ i)
    cases ρ i with
    | inl => rfl
    | inr j =>
      exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => S) a xs j

theorem Formula.realization (p : Formula) (ρ : Env n) (v : Fin 2 → S) (xs : Fin n → S) :
    (p.interpret ρ).Realize v xs ↔ p.Holds (Sum.elim v xs ∘ ρ) := by
  induction p generalizing n with
  | atom a b =>
    rw [interpret,FirstOrder.Language.BoundedFormula.realize_bdEqual,
      Term.realization,Term.realization]
    rfl
  | both p q hp hq =>
    rw [interpret,FirstOrder.Language.BoundedFormula.realize_inf]
    exact and_congr (hp ρ xs) (hq ρ xs)
  | either p q hp hq =>
    rw [interpret,FirstOrder.Language.BoundedFormula.realize_sup]
    exact or_congr (hp ρ xs) (hq ρ xs)
  | bind p h =>
    rw [interpret,FirstOrder.Language.BoundedFormula.realize_ex,Holds]
    apply exists_congr
    intro a
    rw [h,shift_value]

def Formula.binary (p : Formula) : signature.Formula (Fin 2) :=
  p.interpret (n := 0) (fun i => .inl (if i = 0 then 0 else 1))

theorem Formula.binary_iff (p : Formula) (x y : S) :
    p.binary.Realize ![x,y] ↔ p.rel x y := by
  let ρ : Env 0 := fun i => .inl (if i = 0 then 0 else 1)
  have h : Sum.elim ![x,y] (default : Fin 0 → S) ∘ ρ =
      fun i => if i = 0 then x else y := by
    funext i
    cases i <;> rfl
  exact (p.realization ρ ![x,y] default).trans (by rw [h]; exact Iff.rfl)

theorem group_iff {G : Type} [Group G] (x y : G) : Conjugate x y ↔ IsConj x y := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g⁻¹,by rw [inv_inv,mul_assoc,h,inv_mul_cancel_left]⟩
  rintro ⟨g,rfl⟩
  exact ⟨g⁻¹,by rw [← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul]⟩

/-- Araújo et al., Problem 7.16, directly in first-order syntax. -/
theorem antichain :
    ∃ F : ℕ → signature.Formula (Fin 2),
      (∀ i (S : Type) [Semigroup S], Equivalence (fun x y : S => (F i).Realize ![x,y])) ∧
      (∀ i (G : Type) [Group G] (x y : G), (F i).Realize ![x,y] ↔ IsConj x y) ∧
      ∀ i j, (∀ (S : Type) [Semigroup S] (x y : S),
        (F i).Realize ![x,y] → (F j).Realize ![x,y]) ↔ i = j := by
  obtain ⟨f,h,_,o⟩ := first_order_antichain
  refine ⟨fun i => (f i).binary,?_,?_,?_⟩
  · intro i S s
    have e : (fun x y : S => (f i).binary.Realize ![x,y]) = (f i).rel :=
      funext fun x => funext fun y => propext ((f i).binary_iff x y)
    rw [e]
    exact (h i).2.1 S
  · intro i G g x y
    exact ((f i).binary_iff x y).trans (((h i).2.2 G x y).trans (group_iff x y))
  intro i j
  rw [← o i j]
  simp only [Formula.binary_iff,Refines]

end PowerRelation
