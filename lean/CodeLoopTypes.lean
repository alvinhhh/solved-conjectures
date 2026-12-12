import Init

/-! A counterexample to the degree and type conjecture for binary representations
of a code loop (Grichkov–Pires, Conjecture 2 and Pires–Grishkov–Rasskazova,
Conjecture 1). Messages and words are four and twenty-three bits respectively.
Signs are written additively in F₂, with true denoting −1. -/

namespace CodeLoopTypes

abbrev Msg := Fin 16
abbrev Coord := Fin 23
abbrev Word := BitVec 23
abbrev Encoder := Msg → Word
abbrev Factor := Msg → Msg → Bool

def bit (x : Msg) (i : Nat) := x.val.testBit i

def encode (u v w z : Word) (x : Msg) : Word :=
  (if bit x 0 then u else 0) ^^^ (if bit x 1 then v else 0) ^^^
  (if bit x 2 then w else 0) ^^^ (if bit x 3 then z else 0)

def A := encode 1703173 6716934 7897080 8355840
def B := encode 1671933 6716934 7897080 8355840

def f (x y : Msg) : Bool :=
  (bit x 0 && bit y 0) ^^ (bit x 1 && bit y 1) ^^ (bit x 0 && bit y 1) ^^
  (bit x 0 && bit x 1 && bit y 2) ^^ (bit x 1 && bit x 2 && bit y 0) ^^
  (bit x 2 && bit x 0 && bit y 1)

def coord (w : Word) (i : Coord) : Bool := w.getLsbD i.val
def weight (w : Word) : Nat := ((List.finRange 23).map fun i => (coord w i).toNat).sum

def IsLinearCode (C : Encoder) : Prop :=
  C 0 = 0 ∧ (∀ x y, C (x ^^^ y) = C x ^^^ C y) ∧
    (∀ x y, C x = C y → x = y)

def DoublyEven (C : Encoder) : Prop :=
  (∀ x, weight (C x) % 4 = 0) ∧
  (∀ x y, weight (C x &&& C y) % 2 = 0)

def Normalized (g : Factor) : Prop :=
  ∀ x, g 0 x = false ∧ g x 0 = false

def Squares (C : Encoder) (g : Factor) : Prop :=
  ∀ x, g x x = ((weight (C x) / 4) % 2 == 1)

def Commutators (C : Encoder) (g : Factor) : Prop :=
  ∀ x y, (g x y ^^ g y x) = ((weight (C x &&& C y) / 2) % 2 == 1)

def Associators (C : Encoder) (g : Factor) : Prop :=
  ∀ x y z, (g x y ^^ g (x ^^^ y) z ^^ g y z ^^ g x (y ^^^ z)) =
    (weight (C x &&& C y &&& C z) % 2 == 1)

def Represents (C : Encoder) (g : Factor) : Prop :=
  IsLinearCode C ∧ DoublyEven C ∧ Normalized g ∧
    Squares C g ∧ Commutators C g ∧ Associators C g

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096


theorem wt_identity (a b c : Word) :
    weight (a &&& c) + weight (b &&& c) =
      weight ((a ^^^ b) &&& c) + 2 * weight (a &&& b &&& c) := by
  unfold weight
  generalize List.finRange 23 = L
  induction L with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    have e : (coord (a &&& c) i).toNat + (coord (b &&& c) i).toNat =
        (coord ((a ^^^ b) &&& c) i).toNat + 2 * (coord (a &&& b &&& c) i).toNat := by
      simp only [coord, BitVec.getLsbD_and, BitVec.getLsbD_xor]
      cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> cases c.getLsbD i.val <;> rfl
    omega

theorem parity_half (a b c d : Nat) (ha : a % 2 = 0) (hb : b % 2 = 0)
    (hc : c % 2 = 0) (e : a + b = c + 2*d) :
    ((a / 2 % 2 == 1) ^^ (b / 2 % 2 == 1) ^^ (c / 2 % 2 == 1)) = (d % 2 == 1) := by
  have h : ∀ x y z w : Fin 2, (x.val + y.val + z.val) % 2 = w.val →
      ((x.val == 1) ^^ (y.val == 1) ^^ (z.val == 1)) = (w.val == 1) := by decide +kernel
  exact h ⟨a/2%2,by omega⟩ ⟨b/2%2,by omega⟩ ⟨c/2%2,by omega⟩ ⟨d%2,by omega⟩ (by dsimp; omega)

theorem lin2 (x y z : Msg) : f x (y ^^^ z) = (f x y ^^ f x z) := by
  have h : ∀ u v : Msg,
      bit (u ^^^ v) 0 = (bit u 0 ^^ bit v 0) ∧
      bit (u ^^^ v) 1 = (bit u 1 ^^ bit v 1) ∧
      bit (u ^^^ v) 2 = (bit u 2 ^^ bit v 2) := by decide +kernel
  obtain ⟨h0,h1,h2⟩ := h y z
  have combine : ∀ a b c d e : Bool, a = (b ^^ c) →
      (a ^^ (d ^^ e)) = ((b ^^ d) ^^ (c ^^ e)) := by decide +kernel
  simp only [f,h0,h1,h2,Bool.and_xor_distrib_left]
  apply combine
  apply combine
  apply combine
  apply combine
  apply combine
  rfl

theorem cocycle :
    ∀ x y z, (f x y ^^ f (x ^^^ y) z ^^ f y z ^^ f x (y ^^^ z)) =
      ((f x z ^^ f z x) ^^ (f y z ^^ f z y) ^^ (f (x ^^^ y) z ^^ f z (x ^^^ y))) := by
  intro x y z
  rw [lin2 x, lin2 z]
  have e : ∀ a b c d e h : Bool,
      (a ^^ b ^^ c ^^ (a ^^ d)) = ((d ^^ e) ^^ (c ^^ h) ^^ (b ^^ (e ^^ h))) := by decide +kernel
  exact e _ _ _ _ _ _

theorem cocycle_from_pairs (C : Encoder) (lin : IsLinearCode C)
    (de : DoublyEven C) (comm : Commutators C f) : Associators C f := by
  intro x y z
  unfold Commutators at comm
  rw [cocycle, comm, comm, comm]
  apply parity_half _ _ _ _ (de.2 x z) (de.2 y z) (de.2 (x ^^^ y) z)
  rw [lin.2.1]
  exact wt_identity _ _ _

theorem repA : Represents A f := by
  have lin : IsLinearCode A := by unfold IsLinearCode; decide +kernel
  have de : DoublyEven A := by unfold DoublyEven; decide +kernel
  have comm : Commutators A f := by unfold Commutators; decide +kernel
  refine ⟨lin, de, ?_, ?_, comm, cocycle_from_pairs _ lin de comm⟩
  · unfold Normalized
    decide +kernel
  · unfold Squares
    decide +kernel

theorem repB : Represents B f := by
  have lin : IsLinearCode B := by unfold IsLinearCode; decide +kernel
  have de : DoublyEven B := by unfold DoublyEven; decide +kernel
  have comm : Commutators B f := by unfold Commutators; decide +kernel
  refine ⟨lin, de, ?_, ?_, comm, cocycle_from_pairs _ lin de comm⟩
  · unfold Normalized
    decide +kernel
  · unfold Squares
    decide +kernel
/-- Two coordinate positions are in the same class if every word has equal
bits in those positions. -/
def SameColumn (C : Encoder) (i j : Coord) : Prop :=
  ∀ x, coord (C x) i = coord (C x) j

def IsPermutation (e : Coord → Coord) : Prop :=
  ((List.finRange 23).map e).Perm (List.finRange 23)

/-- Matching the partitions by a bijection matches the unordered class sizes
and hence also their sorted lists. -/
def SameType (C D : Encoder) : Prop :=
  ∃ e : Coord → Coord, IsPermutation e ∧ ∀ i j, SameColumn C i j ↔ SameColumn D (e i) (e j)

def Reduced (C : Encoder) : Prop :=
  ∀ i : Coord, ((List.finRange 23).filter fun j =>
    decide (∀ x : Msg, coord (C x) i = coord (C x) j)).length < 8

theorem matching : SameType A B := by
  refine ⟨id, ?_, ?_⟩
  · simp [IsPermutation]
  change ∀ i j, SameColumn A i j ↔ SameColumn B i j
  unfold SameColumn
  decide +kernel

theorem reduced : Reduced A ∧ Reduced B := by
  unfold Reduced
  decide +kernel

/-- A single coordinate permutation carries one set of codewords to the other. -/
def Equivalent (C D : Encoder) : Prop :=
  ∃ e : Coord → Coord, IsPermutation e ∧
    (∀ x, ∃ y, ∀ i, coord (C x) i = coord (D y) (e i)) ∧
    (∀ y, ∃ x, ∀ i, coord (C x) i = coord (D y) (e i))

theorem weight_preserved (e : Coord → Coord) (he : IsPermutation e)
    (u v : Word) (h : ∀ i, coord u i = coord v (e i)) : weight u = weight v := by
  have hp := (List.Perm.map (fun i => (coord v i).toNat) he).sum_nat
  rw [List.map_map] at hp
  unfold weight
  simp only [h]
  exact hp

theorem inequivalent : ¬ Equivalent A B := by
  rintro ⟨e, he, forward, _⟩
  obtain ⟨y, hy⟩ := forward 11
  have h : weight (A 11) = weight (B y) := weight_preserved e he _ _ hy
  have hA : weight (A 11) = 4 := by decide +kernel
  have hB : ∀ x, weight (B x) ≠ 4 := by decide +kernel
  exact hB y (h.symm.trans hA)

abbrev Element := Bool × Msg
def mul (g : Factor) (x y : Element) : Element :=
  (x.1 ^^ y.1 ^^ g x.2 y.2, x.2 ^^^ y.2)

def IsLoop (g : Factor) : Prop :=
  (∀ a, mul g (false, 0) a = a ∧ mul g a (false, 0) = a) ∧
  (∀ a b, ∃ x, mul g a x = b ∧ ∀ y, mul g a y = b → y = x) ∧ (∀ a b, ∃ x, mul g x a = b ∧ ∀ y, mul g y a = b → y = x)

theorem isLoop : IsLoop f := by
  have h₁ : ∀ a b : Msg, a ^^^ (a ^^^ b) = b := by decide +kernel
  have h₂ : ∀ a b : Msg, (b ^^^ a) ^^^ a = b := by decide +kernel
  constructor
  · rintro ⟨s, x⟩
    have hz : ∀ i : Msg, f 0 i = false ∧ f i 0 = false ∧
        0 ^^^ i = i ∧ i ^^^ 0 = i := by decide +kernel
    obtain ⟨hl, hr, xl, xr⟩ := hz x
    simp [mul, hl, hr, xl, xr]
  constructor
  · rintro ⟨s, a⟩ ⟨t, b⟩
    refine ⟨(s ^^ (t ^^ f a (a ^^^ b)), a ^^^ b), ?_, ?_⟩
    · simp only [mul, h₁, Prod.mk.injEq, and_true]
      generalize f a (a ^^^ b) = u
      cases s <;> cases t <;> cases u <;> rfl
    · rintro ⟨u, c⟩ h
      change (s ^^ u ^^ f a c, a ^^^ c) = (t,b) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [h₁]
      generalize f a c = v
      cases s <;> cases u <;> cases v <;> rfl
  · rintro ⟨s, a⟩ ⟨t, b⟩
    refine ⟨((t ^^ f (b ^^^ a) a) ^^ s, b ^^^ a), ?_, ?_⟩
    · simp only [mul, h₂, Prod.mk.injEq, and_true]
      generalize f (b ^^^ a) a = u
      cases s <;> cases t <;> cases u <;> rfl
    · rintro ⟨u, c⟩ h
      change (u ^^ s ^^ f c a, c ^^^ a) = (t,b) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [h₂]
      generalize f c a = v
      cases s <;> cases u <;> cases v <;> rfl

def Moufang (g : Factor) : Prop :=
  ∀ x y z, mul g (mul g x y) (mul g z x) = mul g (mul g x (mul g y z)) x

theorem moufang : Moufang f := by
  have hv : ∀ u v : Msg, (u ^^^ v).val = u.val ^^^ v.val := by decide +kernel
  have hm : ∀ x y z : Msg,
      (f x y ^^ f z x ^^ f (x ^^^ y) (z ^^^ x)) =
      (f y z ^^ f x (y ^^^ z) ^^ f (x ^^^ (y ^^^ z)) x) := by
    intro x y z
    obtain ⟨lin,de,_,_,_,assoc⟩ := repA
    unfold Associators at assoc
    have e : weight (A x &&& A z &&& A x) % 2 = 0 := by
      rw [BitVec.and_comm (A x &&& A z), ← BitVec.and_assoc, BitVec.and_self]
      exact de.2 _ _
    have h := wt_identity (A x) (A y) (A z &&& A x)
    simp only [← BitVec.and_assoc] at h
    rw [BitVec.and_comm (A y &&& A z), ← BitVec.and_assoc] at h
    have h' : weight (A x &&& A y &&& A z) % 2 =
        weight (A (x ^^^ y) &&& A z &&& A x) % 2 := by
      rw [lin.2.1]
      omega
    have r := assoc x y z
    rw [h', ← assoc (x ^^^ y) z x] at r
    have c : ∀ a b c d e h i : Bool, (a ^^ b ^^ c ^^ d) = (b ^^ e ^^ h ^^ i) →
        (a ^^ h ^^ i) = (c ^^ d ^^ e) := by decide +kernel
    have hx : ∀ u v w : Msg, (u ^^^ v) ^^^ w = u ^^^ (v ^^^ w) := by
      intro u v w
      apply Fin.ext
      simp only [hv, Nat.xor_assoc]
    rw [hx x y z] at r
    exact c _ _ _ _ _ _ _ r
  have hx : ∀ x y z : Msg,
      (x ^^^ y) ^^^ (z ^^^ x) = (x ^^^ (y ^^^ z)) ^^^ x := by
    intro x y z
    apply Fin.ext
    simp only [hv, Nat.xor_assoc]
  have combine : ∀ a b c u v w : Bool,
      ((a ^^ b ^^ u) ^^ (c ^^ a ^^ v) ^^ w) =
      (a ^^ b ^^ c ^^ a ^^ (u ^^ v ^^ w)) := by decide +kernel
  have combine' : ∀ a b c u v w : Bool,
      ((a ^^ (b ^^ c ^^ u) ^^ v) ^^ a ^^ w) =
      (a ^^ b ^^ c ^^ a ^^ (u ^^ v ^^ w)) := by decide +kernel
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
  simp only [mul]
  rw [combine a b c, combine' a b c, hm, hx]

def Nonassociative (g : Factor) : Prop :=
  ∃ x y z, mul g (mul g x y) z ≠ mul g x (mul g y z)

theorem nonassoc : Nonassociative f := by
  refine ⟨(false,1), (false,2), (false,4), ?_⟩
  decide +kernel

/-- A common multiplication on signed messages, witnessed by the very same
factor set for both encodings. Both lengths are 23 by definition of Word. -/
theorem counterexample :
    ∃ (g : Factor) (C D : Encoder), IsLoop g ∧ Moufang g ∧ Nonassociative g ∧
      Represents C g ∧ Represents D g ∧ Reduced C ∧ Reduced D ∧
      SameType C D ∧ ¬ Equivalent C D :=
  ⟨f, A, B, isLoop, moufang, nonassoc, repA, repB, reduced.1, reduced.2, matching, inequivalent⟩

#print axioms counterexample

end CodeLoopTypes
