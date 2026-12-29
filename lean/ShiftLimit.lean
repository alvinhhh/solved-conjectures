import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Shift equivalence as an isomorphism of labelled graphs

Use the monoid T = S with an identity adjoined if needed. Each vertex can
be reached from the level-zero identity by a label and a delay. There is
no basepoint condition on an isomorphism.
-/

namespace ShiftLimit

variable {T : Type} [Monoid T] {x y g h : T}

def Shift (x y : T) : Prop :=
  ∃ (m : ℕ) (g h : T), 0 < m ∧ x*g = g*y ∧ y*h = h*x ∧
    g*h = x^m ∧ h*g = y^m

def Same (x : T) (a b : T × ℕ) : Prop :=
  ∃ k : ℕ, x^(k+b.2)*a.1 = x^(k+a.2)*b.1

private theorem later {u v : T} {a b c d : ℕ}
    (p : x^(a+b)*u = x^(a+c)*v) (l : a ≤ d) :
    x^(d+b)*u = x^(d+c)*v := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le l
  simpa only [show a+e+b = e+(a+b) by omega, show a+e+c = e+(a+c) by omega,
    pow_add, mul_assoc] using congrArg (x^e * ·) p

theorem trans {a b c : T × ℕ} (p : Same x a b) (q : Same x b c) : Same x a c := by
  obtain ⟨i,hi⟩ := p
  obtain ⟨j,hj⟩ := q
  refine ⟨i+j+b.2, ?_⟩
  rw [show i+j+b.2+c.2 = (j+c.2)+(i+b.2) by omega,
      show i+j+b.2+a.2 = (i+a.2)+(j+b.2) by omega,
      pow_add _ (j+c.2), pow_add _ (i+a.2), mul_assoc, hi,
      mul_assoc, ← hj, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  rw [Nat.add_comm (j+c.2) (i+a.2)]

def relation (x : T) : Setoid (T × ℕ) where
  r := Same x
  iseqv := ⟨fun _ => ⟨0,rfl⟩, fun ⟨i,p⟩ => ⟨i,p.symm⟩, fun p q => trans p q⟩

abbrev Vertex (x : T) := Quotient (relation x)

def node (x t : T) (i : ℕ) : Vertex x := Quotient.mk (relation x) (t,i)

theorem node_eq {u v : T} {i j : ℕ} :
    node x u i = node x v j ↔ ∃ k : ℕ, x^(k+j)*u = x^(k+i)*v :=
  ⟨Quotient.exact, fun p => @Quotient.sound _ (relation x) (u,i) (v,j) p⟩

theorem represents (a : Vertex x) : ∃ u i, a = node x u i := by
  obtain ⟨⟨u,i⟩,rfl⟩ := Quotient.exists_rep a
  exact ⟨u,i,rfl⟩

/-- Follow the right label t and add j delays. -/
def walk (x : T) (t : T) (j : ℕ) (v : Vertex x) : Vertex x :=
  Quotient.lift (fun a : T × ℕ => node x (a.1*t) (a.2+j))
    (by
      intro a b h
      obtain ⟨k,hk⟩ := (show Same x a b from h)
      apply node_eq.mpr
      refine ⟨k,?_⟩
      rw [show k+(b.2+j) = j+(k+b.2) by omega, show k+(a.2+j) = j+(k+a.2) by omega,
        pow_add _ j, pow_add _ j, mul_assoc, mul_assoc, ← mul_assoc _ a.1 t,
        ← mul_assoc _ b.1 t, hk]) v

theorem walk_node (x t : T) (j : ℕ) (u : T) (i : ℕ) :
    walk x t j (node x u i) = node x (u*t) (i+j) := rfl

def Labelled (x y : T) : Prop :=
  ∃ f : Vertex y ≃ Vertex x, ∀ (t : T) (j : ℕ) (v : Vertex y),
    f (walk y t j v) = walk x t j (f v)

private theorem commute_pow (p : x*g = g*y) (j : ℕ) : x^j*g = g*y^j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, p, ← mul_assoc, ih, mul_assoc, ← pow_succ]

def carry (p : x*g = g*y) (d : ℕ) (v : Vertex y) : Vertex x :=
  Quotient.lift (fun a : T × ℕ => node x (g*a.1) (a.2+d))
    (by
      intro a b h
      obtain ⟨k,hk⟩ := (show Same y a b from h)
      apply node_eq.mpr
      refine ⟨k,?_⟩
      rw [show k+(b.2+d) = d+(k+b.2) by omega, show k+(a.2+d) = d+(k+a.2) by omega,
        pow_add _ d, pow_add _ d, mul_assoc, mul_assoc, ← mul_assoc _ g a.1,
        ← mul_assoc _ g b.1, commute_pow p, commute_pow p, mul_assoc g, mul_assoc g, hk]) v

theorem carry_node (p : x*g = g*y) (d : ℕ) (u : T) (i : ℕ) :
    carry p d (node y u i) = node x (g*u) (i+d) := rfl

private theorem back (p : x*g = g*y) (q : y*h = h*x)
    {d e : ℕ} (prod : g*h = x^(d+e)) (v : Vertex x) :
    carry p d (carry q e v) = v := by
  obtain ⟨u,i,rfl⟩ := represents v
  rw [carry_node, carry_node, ← mul_assoc, prod, node_eq]
  exact ⟨0, by rw [← mul_assoc, ← pow_add, show 0+i+(d+e) = 0+(i+e+d) by omega]⟩

theorem labelled_of_shift (s : Shift x y) : Labelled x y := by
  obtain ⟨m,g,h,_,p,q,r,s⟩ := s
  refine ⟨⟨carry p 0, carry q m, back q p (by simpa using s), back p q (by simpa using r)⟩,?_⟩
  intro t j v
  change carry p 0 (walk y t j v) = walk x t j (carry p 0 v)
  obtain ⟨u,i,rfl⟩ := represents v
  rw [walk_node, carry_node, carry_node, walk_node, mul_assoc, Nat.add_zero, Nat.add_zero]

private theorem describes (f : Vertex y ≃ Vertex x)
    (p : ∀ t j v, f (walk y t j v) = walk x t j (f v))
    {i : ℕ} (base : f (node y 1 0) = node x g i) (u : T) (k : ℕ) :
    f (node y u k) = node x (g*u) (i+k) := by
  simpa only [base, walk_node, one_mul, Nat.zero_add] using p u k (node y 1 0)

private theorem eventually_moves {f : Vertex y ≃ Vertex x} {i : ℕ}
    (p : ∀ u k, f (node y u k) = node x (g*u) (i+k)) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d → x*(x^d*g) = (x^d*g)*y := by
  have r : node y 1 0 = node y y 1 := node_eq.mpr ⟨0,by simp⟩
  have t := congrArg f r
  rw [p,p,mul_one,Nat.add_zero,node_eq] at t
  obtain ⟨k,e⟩ := t
  refine ⟨k+i,fun d l => ?_⟩
  have e' : x^((k+i)+1)*g = x^((k+i)+0)*(g*y) := by
    rw [Nat.add_zero, Nat.add_assoc]
    exact e
  have w := later e' l
  rwa [Nat.add_zero, pow_succ', mul_assoc, ← mul_assoc _ g y] at w

private theorem eventually_product {f : Vertex y ≃ Vertex x} {i j : ℕ}
    (p : ∀ u k, f (node y u k) = node x (g*u) (i+k))
    (b : f.symm (node x 1 0) = node y h j) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d → (x^d*g)*h = x^(d+(i+j)) := by
  have t := f.apply_symm_apply (node x 1 0)
  rw [b,p,node_eq] at t
  obtain ⟨n,e⟩ := t
  refine ⟨n,fun d l => ?_⟩
  have w := later e l
  rwa [Nat.add_zero, mul_one, ← mul_assoc] at w

theorem shift_of_labelled (s : Labelled x y) : Shift x y := by
  obtain ⟨f,p⟩ := s
  have q : ∀ t j v, f.symm (walk x t j v) = walk y t j (f.symm v) := by
    intro t j v
    apply f.injective
    rw [f.apply_symm_apply, p, f.apply_symm_apply]
  obtain ⟨g,i,r⟩ := represents (f (node y 1 0))
  obtain ⟨h,j,s⟩ := represents (f.symm (node x 1 0))
  have a := describes f p r
  have b := describes f.symm q s
  obtain ⟨n₁,w⟩ := eventually_moves a
  obtain ⟨n₂,z⟩ := eventually_moves b
  obtain ⟨n₃,u⟩ := eventually_product a s
  obtain ⟨n₄,v⟩ := eventually_product b (h := g) (j := i) r
  let d := n₁+n₂+n₃+n₄+1
  have W := w d (by unfold d; omega)
  have Z := z d (by unfold d; omega)
  have U := u d (by unfold d; omega)
  have V := v d (by unfold d; omega)
  refine ⟨d+(d+(i+j)), x^d*g, y^d*h, by unfold d; omega, W,Z,?_,?_⟩
  · rw [← mul_assoc, ← commute_pow W, mul_assoc, U, ← pow_add]
  · rw [← mul_assoc, ← commute_pow Z, mul_assoc, V, ← pow_add, Nat.add_comm j i]

theorem criterion (x y : T) : Shift x y ↔ Labelled x y :=
  ⟨labelled_of_shift, shift_of_labelled⟩

end ShiftLimit
