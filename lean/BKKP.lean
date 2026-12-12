import Init

namespace BKKP
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
abbrev P := Bool × Bool
abbrev Q := P × P
instance decPair {A B : Type} (p : A × B → Prop) [d : Decidable (∀ a : A, ∀ b : B, p (a,b))] : Decidable (∀ t, p t) :=
  decidable_of_iff _ ⟨fun h ⟨a, b⟩ => h a b, fun h a b => h (a,b)⟩

def zero : P := (false,false)
def add (a b : P) : P := (a.1 ^^ b.1, a.2 ^^ b.2)
def det (a b : P) : Bool := (a.1 && b.2) ^^ (a.2 && b.1)
def phi (a : P) : Bool := !a.1 && a.2
def k (a b : P) : P := if b = zero then a else zero

-- Base pair operation and its triangular division. cm and cd are the extra bit.
def mul (x y : Q) : Q :=
  (add x.1 y.1, add (add x.2 y.2) (k x.1 (add x.1 y.1)))
def div (x y : Q) : Q :=
  (add x.1 y.1, add (add x.2 y.2) (k x.1 y.1))
def cm (x y : Q) : Bool :=
  let t := k x.1 (add x.1 y.1)
  det t (add x.2 y.2) ^^ phi t
def cd (x y : Q) : Bool :=
  let t := k x.1 y.1
  det t y.2 ^^ phi t

def outer (u v x y : Q) := mul (div u x) (div v (mul (div u y) (div v x)))
def carry (u v x y : Q) :=
  let t := mul (div u y) (div v x)
  cd u x ^^ cd u y ^^ cd v x ^^ cm (div u y) (div v x) ^^ cd v t ^^ cm (div u x) (div v t)

-- The flexibility expression is affine in the four second coordinates.
-- first and second store the output and its second-coordinate offset.
-- both, cx and cy are determinant coefficients for U+V, X and Y.
structure Form where
  first : P
  second : P
  both : P
  cx : P
  cy : P
  ct : Bool
  deriving DecidableEq

def descriptor (u v x y : P) : Form :=
  let t := add (add u y) (add v x)
  let l := add (add u x) (add v t)
  let a := k u x
  let b := k v x
  let c := k u y
  let e := k (add u y) t
  let g := k v t
  let i := k (add u x) l
  let j := add c b
  let n := add j e
  let w := add a (add n g)
  ⟨l, add w i, add e g, add (add a b) (add e g), add (add c i) (add e g),
    phi a ^^ phi c ^^ phi b ^^ (det e j ^^ phi e) ^^ (det g n ^^ phi g) ^^ (det i w ^^ phi i)⟩

def evalForm (s : Form) (u v x y : P) : Q × Bool :=
  ((s.first,add y s.second),det s.both (add u v) ^^ det s.cx x ^^ det s.cy y ^^ s.ct)

-- This is the only four-variable search over P. There are 256 quadruples.
theorem desc_symm : ∀ u v x y : P, descriptor u v x y = descriptor v u x y := by decide +kernel
theorem addcomm : ∀ a b : P, add a b = add b a := by decide +kernel
local instance xorAssoc : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
local instance xorComm : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩
local instance addAssoc : Std.Associative add := ⟨by decide +kernel⟩
local instance addComm : Std.Commutative add := ⟨addcomm⟩

theorem extra : ∀ a b c z : Bool, (a ^^ a ^^ b ^^ b ^^ c ^^ c ^^ z) = z := by decide +kernel
theorem extraP (a b c z : P) : add (add (add (add (add (add a a) b) b) c) c) z = z :=
  Prod.ext (extra a.1 b.1 c.1 z.1) (extra a.2 b.2 c.2 z.2)

theorem detR : ∀ a b c : P, det a (add b c) = (det a b ^^ det a c) := by decide +kernel
theorem detL : ∀ a b c : P, det (add a b) c = (det a c ^^ det b c) := by decide +kernel

-- Bilinearity separates the coefficients. The extra equal pairs cancel.
theorem eval_eq (u v x y : Q) :
  (outer u v x y, carry u v x y) = evalForm (descriptor u.1 v.1 x.1 y.1) u.2 v.2 x.2 y.2 := by
  apply Prod.ext
  · simp only [outer, div, mul, evalForm, descriptor]
    apply Prod.ext
    · rfl
    · dsimp only
      refine Eq.trans ?_ (extraP u.2 v.2 x.2 _)
      ac_rfl
  · let i := k (add u.1 x.1) (add (add u.1 x.1) (add v.1 (add (add u.1 y.1) (add v.1 x.1))))
    simp only [carry,div,mul,cm,cd,evalForm,descriptor,detR,detL]
    refine Eq.trans ?_ (extra (det i u.2) (det i v.2) (det i x.2) _)
    dsimp only [i]
    ac_rfl

theorem uf (u v x y : Q) :
    outer u v x y = outer v u x y ∧ carry u v x y = carry v u x y := by
  have h : (outer u v x y,carry u v x y) = (outer v u x y,carry v u x y) := by
    rw [eval_eq,eval_eq,desc_symm u.1 v.1 x.1 y.1]
    simp only [evalForm, addcomm u.2 v.2]
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
#print axioms uf

def O : Q := (zero, zero)
def inv (x : Q) : Q := (x.1, add x.2 x.1)
def valid (a b c : P) : Prop :=
  a.1 = b.1 ∧ a.1 = c.1 ∧ (a.2 ^^ b.2) = c.2

theorem valid_add {a b c d e f : P} (h : valid a b c) (g : valid d e f) :
    valid (add a d) (add b e) (add c f) := by
  rcases h with ⟨h1,h2,h3⟩
  rcases g with ⟨g1,g2,g3⟩
  exact ⟨(by simp only [add,h1,g1]), (by simp only [add,h2,g2]), by
    change (a.2 ^^ d.2 ^^ (b.2 ^^ e.2)) = (c.2 ^^ f.2)
    rw [← h3, ← g3]
    exact (show ∀ p q r s : Bool, (p ^^ q ^^ (r ^^ s)) = (p ^^ r ^^ (q ^^ s)) from by decide +kernel) _ _ _ _⟩

theorem valid_phi {a b c : P} (h : valid a b c) :
    (phi a ^^ phi b ^^ phi c) = false := by
  rcases h with ⟨h1,h2,h3⟩
  simp only [phi, ← h3, ← h2, ← h1, Bool.and_xor_distrib_left, Bool.xor_self]

theorem c0 : ∀ x : Q, mul O x = x ∧ cm O x = false := by decide +kernel
theorem c1 : ∀ x y : Q, mul x y = mul y x ∧ cm x y = cm y x := by decide +kernel
theorem c2 : ∀ x y : Q, mul x (div x y) = y ∧ cm x (div x y) = cd x y := by decide +kernel
theorem c3 : ∀ x y : Q, div x (mul x y) = y ∧ cd x (mul x y) = cm x y := by decide +kernel
theorem c4 : ∀ x : Q, mul x (inv x) = O ∧ cm x (inv x) = phi x.1 := by decide +kernel
theorem c5 : ∀ x y : Q, inv (mul x y) = mul (inv x) (inv y) ∧ cm (inv x) (inv y) = cm x y := by decide +kernel

-- The three Q coordinates share their first bit. Their second bits sum to zero.
structure L where
  a : Q
  b : Q
  c : Q
  t : Bool
  h : valid a.1 b.1 c.1

theorem ext {x y : L} (a : x.a = y.a) (b : x.b = y.b) (c : x.c = y.c) (t : x.t = y.t) : x = y := by
  cases x; cases y
  dsimp only at a b c t
  cases a; cases b; cases c; cases t; rfl

def E : L := ⟨O,O,O,false,⟨rfl,rfl,rfl⟩⟩

def M (x y : L) : L := ⟨mul x.a y.a, mul x.b y.b, mul x.c y.c,
  x.t ^^ y.t ^^ (cm x.a y.a ^^ cm x.b y.b ^^ cm x.c y.c), valid_add x.h y.h⟩

def D (x y : L) : L := ⟨div x.a y.a, div x.b y.b, div x.c y.c,
  x.t ^^ y.t ^^ (cd x.a y.a ^^ cd x.b y.b ^^ cd x.c y.c), valid_add x.h y.h⟩

def J (x : L) : L := ⟨inv x.a, inv x.b, inv x.c, x.t, x.h⟩

theorem revertBit : ∀ x y z : Bool, (x ^^ (x ^^ y ^^ z) ^^ z) = y := by decide +kernel

def tri (a b c : Bool) := a ^^ b ^^ c
theorem combine : ∀ u v x y p q r s t w : Bool,
    (tri (tri u x p) (tri v (tri (tri u y q) (tri v x r) s) t) w) =
    (y ^^ (p ^^ q ^^ r ^^ s ^^ t ^^ w)) := by decide +kernel
theorem demux : ∀ a b c d e f : Bool,
    (tri a b c ^^ tri d e f) = tri (a ^^ d) (b ^^ e) (c ^^ f) := by decide +kernel

theorem unit (x : L) : M E x = x := by
  refine ext (c0 x.a).1 (c0 x.b).1 (c0 x.c).1 ?_
  simp [M,E,(c0 x.a).2,(c0 x.b).2,(c0 x.c).2]

theorem comm (x y : L) : M x y = M y x := by
  refine ext (c1 x.a y.a).1 (c1 x.b y.b).1 (c1 x.c y.c).1 ?_
  simp only [M, (c1 x.a y.a).2,(c1 x.b y.b).2,(c1 x.c y.c).2]
  rw [Bool.xor_comm x.t y.t]

theorem solve (x y : L) : M x (D x y) = y := by
  refine ext (c2 x.a y.a).1 (c2 x.b y.b).1 (c2 x.c y.c).1 ?_
  simp only [M,D,(c2 x.a y.a).2,(c2 x.b y.b).2,(c2 x.c y.c).2]
  exact revertBit _ _ _

theorem undo (x y : L) : D x (M x y) = y := by
  refine ext (c3 x.a y.a).1 (c3 x.b y.b).1 (c3 x.c y.c).1 ?_
  simp only [M,D,(c3 x.a y.a).2,(c3 x.b y.b).2,(c3 x.c y.c).2]
  exact revertBit _ _ _

theorem inverse (x : L) : M x (J x) = E := by
  refine ext (c4 x.a).1 (c4 x.b).1 (c4 x.c).1 ?_
  simp [M,J,E,(c4 x.a).2,(c4 x.b).2,(c4 x.c).2,valid_phi x.h]

theorem aaip (x y : L) : J (M x y) = M (J y) (J x) := by
  rw [comm (J y)]
  refine ext (c5 x.a y.a).1 (c5 x.b y.b).1 (c5 x.c y.c).1 ?_
  simp only [J,M,(c5 x.a y.a).2,(c5 x.b y.b).2,(c5 x.c y.c).2]

def F (u v x y : L) := M (D u x) (D v (M (D u y) (D v x)))

-- Each coordinate contributes its own carry. Only the input bit of y survives.
theorem topF (u v x y : L) :
    (F u v x y).t = (y.t ^^ carry u.a v.a x.a y.a ^^ carry u.b v.b x.b y.b ^^ carry u.c v.c x.c y.c) := by
  let p := tri (cd u.a x.a) (cd u.b x.b) (cd u.c x.c)
  let q := tri (cd u.a y.a) (cd u.b y.b) (cd u.c y.c)
  let r := tri (cd v.a x.a) (cd v.b x.b) (cd v.c x.c)
  let l := D u y
  let n := D v x
  let s := tri (cm l.a n.a) (cm l.b n.b) (cm l.c n.c)
  let z := M l n
  let t := tri (cd v.a z.a) (cd v.b z.b) (cd v.c z.c)
  let g := D u x
  let h := D v z
  let w := tri (cm g.a h.a) (cm g.b h.b) (cm g.c h.c)
  refine (combine u.t v.t x.t y.t p q r s t w).trans ?_
  dsimp only [p,q,r,s,t,w]
  rw [demux,demux,demux,demux,demux]
  exact (show ∀ a b c d : Bool, (a ^^ tri b c d) = (a ^^ b ^^ c ^^ d) from by decide +kernel) _ _ _ _

theorem flip (u v x y : L) : F u v x y = F v u x y := by
  refine ext (uf u.a v.a x.a y.a).1 (uf u.b v.b x.b y.b).1 (uf u.c v.c x.c y.c).1 ?_
  rw [topF,topF,(uf u.a v.a x.a y.a).2,(uf u.b v.b x.b y.b).2,(uf u.c v.c x.c y.c).2]

-- d x y solves x t = y. Commutativity gives the same formula for t x = y.
def UFlex {α : Type} (m d : α → α → α) : Prop :=
  ∀ u v x y, m (d u x) (d v (m (d u y) (d v x))) =
             m (d u (m (d u x) (d v y))) (d v x)

theorem flexible : UFlex M D := by
  intro u v x y
  rw [comm (D u x) (D v y),comm (D u (M (D v y) (D u x))) (D v x)]
  exact flip u v x y

def seed (a b c : Bool) : L :=
  ⟨((a,b),zero),((a,c),zero),((a,b ^^ c),zero),false,⟨rfl,rfl,rfl⟩⟩

def MiddleBol {α : Type} (m d : α → α → α) : Prop :=
  ∀ x y z, m x (d (m y z) x) = m (d z x) (d y x)

theorem failure : ¬MiddleBol M D := by
  intro h
  have bad := congrArg L.t (h (seed false false true) (seed true false false) (seed false true false))
  exact Bool.noConfusion bad

theorem problem75 : ∃ (α : Type) (e : α) (m d : α → α → α) (j : α → α),
    (∀ x, m e x = x ∧ m x e = x) ∧
    (∀ x y, m x (d x y) = y ∧ d x (m x y) = y ∧
            m (d x y) x = y ∧ d x (m y x) = y) ∧
    (∀ x y, m x y = m y x) ∧ UFlex m d ∧
    (∀ x, m x (j x) = e ∧ m (j x) x = e) ∧
    (∀ x y, j (m x y) = m (j y) (j x)) ∧ ¬MiddleBol m d := by
  refine ⟨L,E,M,D,J,fun x => ⟨unit x, (comm x E).trans (unit x)⟩,?_,comm,flexible,
    fun x => ⟨inverse x, (comm (J x) x).trans (inverse x)⟩, aaip, failure⟩
  intro x y
  exact ⟨solve x y,undo x y,(comm (D x y) x).trans (solve x y),by rw [comm y, undo]⟩

#print axioms problem75
end BKKP
