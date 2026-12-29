import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Tactic.Choose

/-!
# A presented universal cover for Otto conjugacy

The given generators may have their multiplication table specified,
or may be free. Each ordered pair of formal words has countably many
fresh letters. A derivation may use a relation inside a product but
never inside the name of a fresh letter.
-/

namespace OttoCover

def Universal (S : Type) [Semigroup S] : Prop := ∀ x y : S, ∃ t, x*t = t*y

theorem fixed_iff {S : Type} [Semigroup S] {e : S} (ie : e*e = e) :
    Universal S ↔ ∀ x : S, (∃ a, x*a = a) ∧ (∃ b, b*x = b) := by
  constructor
  · intro h x
    obtain ⟨g,a⟩ := h x e
    obtain ⟨k,b⟩ := h e x
    exact ⟨⟨g*e,by rw [← mul_assoc,a,mul_assoc,ie]⟩,
      ⟨e*k,by rw [mul_assoc,← b,← mul_assoc,ie]⟩⟩
  intro h x y
  obtain ⟨p,t⟩ := (h x).1
  obtain ⟨q,u⟩ := (h y).2
  exact ⟨p*q,by rw [← mul_assoc,t,mul_assoc,u]⟩

inductive Word (I : Type)
  | atom (i : I)
  | pair (u v : Word I)
  | door (n : ℕ) (u v : Word I)

abbrev Rule (I : Type) := I → I → I → Prop

variable {I : Type}

open Word

inductive Same (R : Rule I) : Word I → Word I → Prop where
  | refl (u) : Same R u u
  | symm {u v} : Same R u v → Same R v u
  | trans {u v w} : Same R u v → Same R v w → Same R u w
  | prod {u v a b} : Same R u a → Same R v b → Same R (pair u v) (pair a b)
  | assoc (u v w) : Same R (pair (pair u v) w) (pair u (pair v w))
  | table {i j k} : R i j k → Same R (pair (atom i) (atom j)) (atom k)
  | move (n u v) : Same R (pair u (door n u v)) (pair (door n u v) v)

def laws (R : Rule I) : Setoid (Word I) where
  r := Same R
  iseqv := ⟨Same.refl,Same.symm,Same.trans⟩

def Cover (R : Rule I) := Quotient (laws R)

def mk (R : Rule I) (u : Word I) : Cover R := Quotient.mk (laws R) u

variable {R : Rule I} {u v : Word I}

theorem rep (x : Cover R) : ∃ u, mk R u = x := Quotient.exists_rep x

theorem mk_eq : mk R u = mk R v ↔ Same R u v :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

def mult (R : Rule I) (x y : Cover R) : Cover R :=
  Quotient.lift₂ (s₁ := laws R) (s₂ := laws R) (fun a b => mk R (pair a b))
    (fun _ _ _ _ p q => mk_eq.mpr (Same.prod p q)) x y

instance coverSemigroup (R : Rule I) : Semigroup (Cover R) where
  mul := mult R
  mul_assoc x y z := by
    obtain ⟨u,rfl⟩ := rep x
    obtain ⟨v,rfl⟩ := rep y
    obtain ⟨w,rfl⟩ := rep z
    exact (mk_eq (R := R)).mpr (Same.assoc u v w)

theorem mk_pair (R : Rule I) (u v : Word I) :
    mk R (pair u v) = mk R u * mk R v := rfl

theorem universal (R : Rule I) : Universal (Cover R) := by
  intro x y
  obtain ⟨u,rfl⟩ := rep x
  obtain ⟨v,rfl⟩ := rep y
  exact ⟨mk R (door 0 u v),(mk_eq (R := R)).mpr (Same.move 0 u v)⟩

def rank : Word I → ℕ
  | atom _ => 0
  | pair a b => max (rank a) (rank b)
  | door n a b => max (rank a) (rank b) + n + 1

def copies (k : ℕ) : Word I → ℕ
  | atom _ => if k = 0 then 1 else 0
  | pair a b => copies k a + copies k b
  | door n a b => if k = rank (door n a b) then 1 else 0

theorem above {k : ℕ} (h : rank u < k) : copies k u = 0 := by
  induction u with
  | atom => exact ite_eq_right (Nat.ne_of_gt h)
  | door => exact ite_eq_right (Nat.ne_of_gt h)
  | pair a b ha hb =>
    rw [rank] at h
    rw [copies,ha (by omega),hb (by omega),Nat.zero_add]

theorem positive (u : Word I) : 0 < copies (rank u) u := by
  induction u with
  | atom => exact Nat.one_pos
  | door => simp [copies]
  | pair a b ha hb =>
    rw [rank,copies]
    rcases le_total (rank a) (rank b) with h|h
    · rw [max_eq_right h]
      omega
    rw [max_eq_left h]
    omega

theorem same_rank (e : Same R u v) : rank u = rank v := by
  induction e with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | prod _ _ h k => exact congrArg₂ max h k
  | assoc a b c => exact max_assoc _ _ _
  | table => rfl
  | move n a b => simp only [rank]; omega

theorem same_copies {k : ℕ} (ok : 0 < k ∨ ∀ i j l, ¬ R i j l) (e : Same R u v)
    (hi : rank u ≤ k) : copies k u = copies k v := by
  induction e with
  | refl => rfl
  | symm e h => exact (h ((same_rank e).symm ▸ hi)).symm
  | trans e _ h l => exact (h hi).trans (l ((same_rank e) ▸ hi))
  | prod _ _ h l =>
    rw [rank] at hi
    rw [copies,copies,h (by omega),l (by omega)]
  | assoc => exact Nat.add_assoc _ _ _
  | table e =>
    rcases ok with h|h
    · simp [copies,Nat.ne_of_gt h]
    exact (h _ _ _ e).elim
  | move n a b =>
    simp only [rank] at hi
    rw [copies,copies,above (u := a) (by omega),above (u := b) (by omega),
      Nat.zero_add,Nat.add_zero]

theorem no_square (h : mk R u * mk R u = mk R u)
    (ok : 0 < rank u ∨ ∀ i j l, ¬ R i j l) : False := by
  rw [← mk_pair] at h
  have p := same_copies ok (mk_eq.mp h) (by rw [rank,max_self])
  rw [copies] at p
  have : 0 < copies (rank u) u := positive u
  omega

theorem zero_free (R : Rule I) (x : Cover R) : ∃ t, x*t ≠ x := by
  obtain ⟨u,rfl⟩ := rep x
  refine ⟨mk R (door 0 u u),?_⟩
  rw [← mk_pair]
  intro h
  have k := same_rank (mk_eq.mp h)
  simp only [rank] at k
  omega

def blank (I : Type) : Rule I := fun _ _ _ => False

theorem no_idempotent (x : Cover (blank I)) : x*x ≠ x := by
  obtain ⟨u,rfl⟩ := rep x
  intro h
  exact no_square h (Or.inr (fun _ _ _ k => k))

variable {S : Type} [Semigroup S]

def eval (a : I → S) (f : S → S → S) : Word I → S
  | atom i => a i
  | pair u v => eval a f u * eval a f v
  | door _ u v => f (eval a f u) (eval a f v)

theorem evaluate {a : I → S} {f : S → S → S}
    (ta : ∀ i j k, R i j k → a i * a j = a k) (tf : ∀ x y, x*f x y = f x y*y)
    (e : Same R u v) : eval a f u = eval a f v := by
  induction e with
  | refl => rfl
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | prod _ _ h k => exact congrArg₂ (·*·) h k
  | assoc => exact mul_assoc _ _ _
  | table h => exact ta _ _ _ h
  | move => exact tf _ _

theorem extends_assignment (a : I → S) (ha : ∀ i j k, R i j k → a i * a j = a k)
    (h : Universal S) :
    ∃ F : Cover R → S, (∀ x y, F (x*y) = F x * F y) ∧ ∀ i, F (mk R (atom i)) = a i := by
  choose f k using h
  refine ⟨Quotient.lift (s := laws R) (eval a f) (fun _ _ e => evaluate ha k e),?_,
    fun i => rfl⟩
  intro x y
  obtain ⟨u,rfl⟩ := rep x
  obtain ⟨v,rfl⟩ := rep y
  rfl

theorem image_iff {I S : Type} [Semigroup S] (a : I → S) (ha : Function.Surjective a) :
    Universal S ↔ ∃ F : Cover (blank I) → S, Function.Surjective F ∧
      ∀ x y, F (x*y) = F x * F y := by
  constructor
  · intro h
    obtain ⟨F,m,t⟩ := extends_assignment (R := blank I) a (fun _ _ _ e => e.elim) h
    refine ⟨F,?_,m⟩
    intro x
    obtain ⟨i,rfl⟩ := ha x
    exact ⟨mk _ (atom i),t i⟩
  rintro ⟨F,s,m⟩ x y
  obtain ⟨u,rfl⟩ := s x
  obtain ⟨v,rfl⟩ := s y
  obtain ⟨t,k⟩ := universal (blank I) u v
  exact ⟨F t,by rw [← m,← m,k]⟩

def table (S : Type) [Semigroup S] : Rule S := fun x y z => x*y = z

def old (x : S) : Cover (table S) := mk _ (atom x)

theorem old_mul (x y : S) : old (x*y) = old x * old y :=
  ((mk_eq (R := table S)).mpr (Same.table (show table S x y (x*y) from rfl))).symm

theorem old_injective : Function.Injective (old (S := S)) := by
  intro x y h
  let a : S → WithZero S := fun s => s
  have ta : ∀ i j k, table S i j k → a i * a j = a k := by
    rintro i j _ (rfl : i*j = _)
    exact (WithZero.coe_mul _ _).symm
  have k := evaluate (f := fun _ _ => 0) ta (by intros; simp) (mk_eq.mp h)
  exact WithZero.coe_inj.mp k

theorem rank_zero (u : Word S) (h : rank u = 0) :
    ∃ x, mk (table S) u = old x := by
  induction u with
  | atom i => exact ⟨i,rfl⟩
  | pair a b ha hb =>
    rw [rank] at h
    obtain ⟨x,hx⟩ := ha (by omega)
    obtain ⟨y,hy⟩ := hb (by omega)
    exact ⟨x*y,by rw [mk_pair,hx,hy,old_mul]⟩
  | door => simp [rank] at h

theorem factors {p q : Cover (table S)} {x : S} (h : p*q = old x) :
    (∃ a, p = old a) ∧ ∃ b, q = old b := by
  obtain ⟨u,rfl⟩ := rep p
  obtain ⟨v,rfl⟩ := rep q
  have j := same_rank (mk_eq.mp (show mk (table S) (pair u v) = mk _ (atom x) from h))
  rw [rank,rank] at j
  exact ⟨rank_zero u (by omega),rank_zero v (by omega)⟩

theorem idempotents (p : Cover (table S)) :
    p*p = p ↔ ∃ x : S, x*x = x ∧ p = old x := by
  constructor
  · obtain ⟨u,rfl⟩ := rep p
    intro h
    have z : rank u = 0 := by
      by_contra hn
      exact no_square h (Or.inl (Nat.pos_of_ne_zero hn))
    obtain ⟨x,e⟩ := rank_zero u z
    rw [e,← old_mul] at h
    exact ⟨x,old_injective h,e⟩
  rintro ⟨x,h,rfl⟩
  rw [← old_mul,h]

end OttoCover
