import Sound
namespace BKKP73
local instance xorCommLoop : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def LoopLaws {A : Type} (e : A) (m l r : A → A → A) : Prop :=
  (∀ x, m e x = x ∧ m x e = x) ∧
  (∀ x y, m x (l x y) = y ∧ l x (m x y) = y ∧ m (r x y) x = y ∧ r x (m y x) = y)

theorem addcancel : ∀ x y, add x (add x y) = y := by decide +kernel
theorem addcomm : ∀ x y, add x y = add y x := by decide +kernel

theorem wCancel (x y k : W) : (x ^^^ (x ^^^ y ^^^ k) ^^^ k) = y := by
  rw [BitVec.xor_assoc x y k, ← BitVec.xor_assoc x x (y ^^^ k)]
  simp [BitVec.xor_assoc]

theorem bit1 : ∀ a b f g h i j : Bool,
  (a ^^ (a ^^ b ^^ (f ^^ g) ^^ (h ^^ i) ^^ j) ^^ f ^^ h ^^ (i ^^ j ^^ g)) = b := by decide +kernel
theorem bit2 : ∀ a b f g h i j : Bool,
  (a ^^ (a ^^ b ^^ f ^^ h ^^ j) ^^ (f ^^ g) ^^ (h ^^ i) ^^ (i ^^ j ^^ g)) = b := by decide +kernel

def back (r : Op) (p q : P) : Rule :=
  let h := r p (add p q)
  ⟨h.k,h.u ^^^ h.v,h.v,h.f ^^ dot h.v h.k⟩
def swap (r : Op) (p q : P) : Rule :=
  let h := r q p
  ⟨h.k,h.v,h.u,h.f⟩

theorem reversed (r : Op) (x y : L) : act (swap r) x y = act r y x := by
  simp only [act,swap,addcomm x.p y.p]
  ac_rfl

theorem undo (r : Op) (x y : L) : act (back r) x (act r x y) = y := by
  simp only [act,back,addcancel,wCancel,dotL,dotR,bit2]
theorem solve (r : Op) (x y : L) : act r x (act (back r) x y) = y := by
  simp only [act,back,addcancel,wCancel,dotL,dotR,bit1]

def E : L := ⟨o,0,false⟩
abbrev M := act law
abbrev LD := act left
abbrev RD := act right

theorem units (x : L) : M E x = x ∧ M x E = x := by
  have a : ∀ p, add o p = p ∧ add p o = p ∧ law o p = ⟨0,0,0,false⟩ ∧
    (law p o).k = 0 ∧ (law p o).u = 0 ∧ (law p o).f = false := by decide +kernel
  obtain ⟨p,q,g,h,i,j⟩ := a x.p
  simp [M,act,E,p,q,g,h,i,j]

theorem laws : LoopLaws E M LD RD := by
  refine ⟨units,fun x y => ⟨solve law x y,undo law x y,?_,?_⟩⟩
  · exact (reversed law x (RD x y)).symm.trans (solve (swap law) x y)
  · exact (congrArg (RD x) (reversed law x y).symm).trans (undo (swap law) x y)

def J (x : L) : L := LD x E
theorem inverses (x : L) : M x (J x) = E ∧ M (J x) x = E := by
  have h : ∀ p, (left p o).k = (right p o).k ∧ (left p o).u = (right p o).u ∧
      (left p o).f = (right p o).f := by decide +kernel
  obtain ⟨h1,h2,h3⟩ := h x.p
  have eq : J x = RD x E := by
    simp [J,LD,RD,act,E,h1,h2,h3]
  exact ⟨(laws.2 x E).1, by rw [eq]; exact (laws.2 x E).2.2.1⟩

def one : L := ⟨(true,false),0,false⟩
def two : L := ⟨(false,true),0,false⟩
def code (x : L) : Nat :=
  x.p.1.toNat + 2 * x.p.2.toNat + 4 * x.w.toNat + 128 * x.t.toNat

theorem witness : code (J (M one two)) = 247 ∧ code (M (J two) (J one)) = 119 := by
  decide +kernel
#print axioms witness

theorem failure : ¬∀ x y, J (M x y) = M (J y) (J x) := by
  intro h
  exact Bool.noConfusion (congrArg L.t (h one two))

#print axioms laws
#print axioms failure
end BKKP73
