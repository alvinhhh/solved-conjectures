import Init

namespace BKKP73
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev P := Bool × Bool
abbrev W := BitVec 5
instance decPair {A B : Type} (p : A × B → Prop) [d : Decidable (∀ a : A, ∀ b : B, p (a,b))] : Decidable (∀ t, p t) :=
  decidable_of_iff _ ⟨fun h ⟨a, b⟩ => h a b, fun h a b => h (a,b)⟩
def add (p q : P) : P := (p.1 ^^ q.1, p.2 ^^ q.2)
def o : P := (false,false)

def dot (a b : W) : Bool :=
  (a.getLsbD 0 && b.getLsbD 0) ^^ (a.getLsbD 1 && b.getLsbD 1) ^^
  (a.getLsbD 2 && b.getLsbD 2) ^^ (a.getLsbD 3 && b.getLsbD 3) ^^
  (a.getLsbD 4 && b.getLsbD 4)

structure Rule where
  k : W
  u : W
  v : W
  f : Bool
  deriving DecidableEq

-- The rows and columns are ordered 00,10,01,11 (low bit first).
def law : P → P → Rule
| (false,false), _ => ⟨0,0,0,false⟩
| (true,false), (false,false) => ⟨0,0,11,false⟩
| (true,false), (true,false) => ⟨20,1,10,false⟩
| (true,false), (false,true) => ⟨0,3,8,false⟩
| (true,false), (true,true) => ⟨4,2,9,false⟩
| (false,true), (false,false) => ⟨0,0,20,false⟩
| (false,true), (true,false) => ⟨10,3,23,false⟩
| (false,true), (false,true) => ⟨3,4,16,false⟩
| (false,true), (true,true) => ⟨1,7,19,false⟩
| (true,true), (false,false) => ⟨0,0,31,false⟩
| (true,true), (true,false) => ⟨14,2,29,true⟩
| (true,true), (false,true) => ⟨11,7,24,true⟩
| (true,true), (true,true) => ⟨29,5,26,true⟩

def left (p q : P) : Rule :=
  let r := law p (add p q)
  ⟨r.k,r.u ^^^ r.v,r.v,r.f ^^ dot r.v r.k⟩
def right (p q : P) : Rule :=
  let r := law (add p q) p
  ⟨r.k,r.v ^^^ r.u,r.u,r.f ^^ dot r.u r.k⟩

structure L where
  p : P
  w : W
  t : Bool
  deriving DecidableEq

abbrev Op := P → P → Rule
def act (r : Op) (x y : L) : L :=
  let h := r x.p y.p
  ⟨add x.p y.p,x.w ^^^ y.w ^^^ h.k,x.t ^^ y.t ^^ h.f ^^ dot h.u x.w ^^ dot h.v y.w⟩

def iso {α : Type} (m l r : α → α → α) (u v x y : α) := m (r u x) (l v y)
def mid {α : Type} (m l r : α → α → α) (u v x y : α) :=
  m v (l (r u x) (iso m l r u v y x))
def lhs {α : Type} (m l r : α → α → α) (u v x y z : α) :=
  mid m l r u v x (iso m l r u v y z)
def rhs {α : Type} (m l r : α → α → α) (u v x y z : α) :=
  iso m l r u v (mid m l r u v x y) (mid m l r u v x z)

-- A contribution from one input (w,t) is (b*w, b*t + dot a w).
structure Slope where
  b : Bool
  a : W
  deriving DecidableEq

def pick (b : Bool) (v : W) : W := if b then v else 0
def step (u v : W) (s t : Slope) : Slope :=
  ⟨s.b ^^ t.b, s.a ^^^ t.a ^^^ pick s.b u ^^^ pick t.b v⟩

structure Sym where
  origin : L
  a : Slope
  b : Slope
  c : Slope
  d : Slope
  e : Slope
  deriving DecidableEq

def lift (r : Op) (x y : Sym) : Sym :=
  let g := r x.origin.p y.origin.p
  let f := step g.u g.v
  ⟨act r x.origin y.origin,f x.a y.a,f x.b y.b,f x.c y.c,f x.d y.d,f x.e y.e⟩

def z0 : Slope := ⟨false,0⟩
def z1 : Slope := ⟨true,0⟩
def first  (p : P) : Sym := ⟨⟨p,0,false⟩,z1,z0,z0,z0,z0⟩
def second (p : P) : Sym := ⟨⟨p,0,false⟩,z0,z1,z0,z0,z0⟩
def third  (p : P) : Sym := ⟨⟨p,0,false⟩,z0,z0,z1,z0,z0⟩
def fourth (p : P) : Sym := ⟨⟨p,0,false⟩,z0,z0,z0,z1,z0⟩
def fifth  (p : P) : Sym := ⟨⟨p,0,false⟩,z0,z0,z0,z0,z1⟩
theorem symbolic : ∀ a b c d e : P,
    lhs (lift law) (lift left) (lift right) (first a) (second b) (third c) (fourth d) (fifth e) =
    rhs (lift law) (lift left) (lift right) (first a) (second b) (third c) (fourth d) (fifth e) := by
  decide +kernel
#print axioms symbolic
end BKKP73
