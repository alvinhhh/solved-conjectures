import InnerDefs

namespace InnerLocal
open InnerMatrix

variable {S : Type} [Semigroup S]

/-- Elements on which a acts as a two-sided identity. -/
def D (a : S) : Set S := {x | a * x = x ∧ x * a = x}

def restrictId (A : Set S) : Graph S := ⟨fun x y => x ∈ A ∧ x = y⟩

/-- None denotes the adjoined identity. Pairs involving it give restrictions
of the identity. The other pairs give the usual two-sided conjugation. -/
def gen : Option S → Option S → Graph S
  | none, none => 1
  | some a, none => restrictId (D a)
  | none, some b => restrictId (D b)
  | some a, some b => ⟨fun x y => x ∈ D (a * b) ∧ b * x * a = y⟩

def inner (S : Type) [Semigroup S] : Submonoid (Graph S) :=
  Submonoid.closure {r | ∃ g h : Option S, r = gen g h}

def natural (x y : S) : Prop := ∃ g h : Option S, (gen g h).rel x y

def left (g : Option S) (x : S) : S := match g with
  | none => x
  | some a => a * x

def right (x : S) (g : Option S) : S := match g with
  | none => x
  | some a => x * a

theorem generator_formula (g h : Option S) (x y : S) :
    (gen g h).rel x y ↔ left g (left h x) = x ∧ right (right x g) h = x ∧
      right (left h x) g = y := by
  cases g <;> cases h
  · exact (show x = y ↔ x = x ∧ x = x ∧ x = y by simp)
  · rename_i b
    change ((b * x = x ∧ x * b = x) ∧ x = y) ↔ b * x = x ∧ x * b = x ∧ b * x = y
    exact ⟨fun ⟨⟨a,c⟩,d⟩ => ⟨a,c,a.trans d⟩, fun ⟨a,c,d⟩ => ⟨⟨a,c⟩,a.symm.trans d⟩⟩
  · rename_i a
    change ((a * x = x ∧ x * a = x) ∧ x = y) ↔ a * x = x ∧ x * a = x ∧ x * a = y
    exact ⟨fun ⟨⟨b,c⟩,d⟩ => ⟨b,c,c.trans d⟩, fun ⟨b,c,d⟩ => ⟨⟨b,c⟩,c.symm.trans d⟩⟩
  · rename_i a b
    change ((a * b * x = x ∧ x * (a * b) = x) ∧ b * x * a = y) ↔
      a * (b * x) = x ∧ x * a * b = x ∧ b * x * a = y
    simp only [mul_assoc, and_assoc]

theorem gen_mem (g h : Option S) : gen g h ∈ inner S :=
  Submonoid.subset_closure ⟨g,h,rfl⟩

theorem reverse (g h : Option S) (x y : S) (p : (gen g h).rel x y) :
    (gen h g).rel y x := by
  cases g <;> cases h
  · exact (show x = y from p).symm
  · exact ⟨p.2 ▸ p.1,p.2.symm⟩
  · exact ⟨p.2 ▸ p.1,p.2.symm⟩
  · rename_i g h
    change (g * h * x = x ∧ x * (g * h) = x) ∧ h * x * g = y at p
    rcases p with ⟨⟨hl,hr⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · calc
        h * g * (h * x * g) = h * (g * h * x) * g := by simp only [mul_assoc]
        _ = h * x * g := by rw [hl]
    · calc
        h * x * g * (h * g) = h * (x * (g * h)) * g := by simp only [mul_assoc]
        _ = h * x * g := by rw [hr]
    · calc
        g * (h * x * g) * h = (g * h * x) * (g * h) := by simp only [mul_assoc]
        _ = x := by rw [hl, hr]

def Partial (r : Graph S) : Prop :=
  (∀ x y z, r.rel x y → r.rel x z → y = z) ∧
  (∀ x y z, r.rel x z → r.rel y z → x = y)

theorem partial_map {r : Graph S} (hr : r ∈ inner S) : Partial r := by
  induction hr using Submonoid.closure_induction with
  | mem r e =>
    obtain ⟨g,h,rfl⟩ := e
    have f (u v : Option S) (x y z : S) (a : (gen u v).rel x y) (b : (gen u v).rel x z) :
        y = z := ((generator_formula u v x y).mp a).2.2.symm.trans
          ((generator_formula u v x z).mp b).2.2
    exact ⟨f g h,fun x y z a b => f h g z x y (reverse _ _ _ _ a) (reverse _ _ _ _ b)⟩
  | one => exact ⟨fun _ _ _ a b => Eq.trans (Eq.symm a) b,fun _ _ _ a b => Eq.trans a (Eq.symm b)⟩
  | mul a b _ _ ha hb =>
    constructor
    · rintro x y z ⟨u,hxu,huy⟩ ⟨v,hxv,hvz⟩
      obtain rfl := ha.1 _ _ _ hxu hxv
      exact hb.1 _ _ _ huy hvz
    · rintro x y z ⟨u,hxu,huz⟩ ⟨v,hyv,hvz⟩
      obtain rfl := hb.2 _ _ _ huz hvz
      exact ha.2 _ _ _ hxu hyv

def diagonal (r : Graph S) : Prop := ∀ x y, r.rel x y → x = y

theorem idem_iff {r : Graph S} (hr : r ∈ inner S) :
    r * r = r ↔ diagonal r := by
  constructor
  · intro he x y hxy
    obtain ⟨t,hxt,hty⟩ : (r * r).rel x y := he.symm ▸ hxy
    have ht := (partial_map hr).1 _ _ _ hxt hxy
    subst t
    exact (partial_map hr).2 _ _ _ hxy hty
  · intro h
    apply Graph.ext
    funext x y
    apply propext
    constructor
    · rintro ⟨z,hxz,hzy⟩
      obtain rfl := h _ _ hxz
      exact hzy
    · intro hxy
      obtain rfl := h _ _ hxy
      exact ⟨x,hxy,hxy⟩

omit [Semigroup S] in
theorem restrict_mul (A B : Set S) :
    restrictId A * restrictId B = restrictId (A ∩ B) := by
  apply Graph.ext
  funext x y
  apply propext
  change (∃ z, (x ∈ A ∧ x = z) ∧ z ∈ B ∧ z = y) ↔ (x ∈ A ∧ x ∈ B) ∧ x = y
  simp [and_assoc]

def flip (r : Graph S) : Graph S := ⟨fun x y => r.rel y x⟩

theorem flip_mem {r : Graph S} (hr : r ∈ inner S) : flip r ∈ inner S := by
  induction hr using Submonoid.closure_induction with
  | mem r e =>
    obtain ⟨g,h,rfl⟩ := e
    have eq : flip (gen g h) = gen h g := by
      apply Graph.ext
      funext x y
      exact propext ⟨reverse g h y x,reverse h g x y⟩
    rw [eq]
    exact gen_mem h g
  | one =>
    have eq : flip (1 : Graph S) = 1 := by
      apply Graph.ext
      funext x y
      exact propext eq_comm
    rw [eq]
    exact (inner S).one_mem
  | mul a b _ _ ha hb =>
    have eq : flip (a * b) = flip b * flip a := by
      apply Graph.ext
      funext x y
      exact propext (exists_congr fun _ => and_comm)
    rw [eq]
    exact (inner S).mul_mem hb ha

end InnerLocal

#print axioms InnerLocal.generator_formula
#print axioms InnerLocal.gen_mem
#print axioms InnerLocal.reverse
#print axioms InnerLocal.partial_map
#print axioms InnerLocal.idem_iff
#print axioms InnerLocal.restrict_mul
#print axioms InnerLocal.flip_mem
