import DiagramModel
import DiagramForms

/-!
# Parameters, multiplication and equality without a closure test

Every finite list of triples is allowed. The quotient compares the two
induced frame actions at one chosen source for each component.
-/

namespace DiagramInner

open InnerMatrix DiagramTest

variable {M S : Type} [Monoid M] [Monoid S] [Reflect S]

/-- The sources in E allow every shape to be factored as a pair of frames. -/
def Sources (E : S → Prop) : Prop :=
  ∀ x : S, ∃ e a b, E e ∧ rev a * a = e ∧ rev b * b = e ∧ a * rev b = x

theorem sources_of_connectors (E : S → Prop)
    (h : ∀ x, ∃ t, E (rev t * t) ∧ t * rev t = rev x * x) :
    Sources E := by
  intro x
  obtain ⟨t,he,ht⟩ := h x
  refine ⟨_,x*t,t,he,?_,rfl,?_⟩
  · rw [turn, mul_assoc, ← mul_assoc (rev x), ← ht, regular]
  · rw [mul_assoc,ht,← mul_assoc,regular]

def Panel.sameOn (E : S → Prop) (A B : Panel S) : Prop :=
  (∀ e, E e → ∀ a b, A.rect e a b ↔ B.rect e a b) ∧
  ∀ e, E e → A.live e → ∃ z, Central e z ∧ A.top.agrees B.top e z ∧ A.bot.agrees B.bot e z

theorem Panel.kernel_on {E : S → Prop} (hE : Sources E) (A B : Panel S) :
    A.graph = B.graph ↔ A.sameOn E B := by
  constructor
  · intro he
    have ht := Panel.same_of_eq he
    exact ⟨fun e _ => ht.1 e,fun e _ => ht.2 e⟩
  · intro h
    apply Graph.ext
    funext x y
    apply propext
    obtain ⟨e,a,b,he,ha,hb,rfl⟩ := hE x
    change (A.allowed (a * rev b) ∧ A.value (a * rev b) = y) ↔
      (B.allowed (a * rev b) ∧ B.value (a * rev b) = y)
    rw [A.allowed_pair ha hb,B.allowed_pair ha hb,← h.1 e he a b]
    refine and_congr_right fun hr => ?_
    obtain ⟨z,hz,hu,hv⟩ := h.2 e he ⟨a,b,hr⟩
    rw [A.value_pair,B.value_pair,hu a hr.1,hv b hr.2,turn (A.bot.go * b) z,
      ← mul_assoc,mul_assoc (A.top.go * a), hz.1.2,right_support hr.1.image]

namespace Cover

variable (C : Cover M S)

def test (c : Guard M) : Panel S :=
  ((C.atom c.v c.u).next (C.atom c.t 1)).next (C.atom c.u c.v)

def tests : List (Guard M) → Panel S
  | [] => .full
  | c::L => (C.test c).next (tests L)

def form (A : Form M) : Panel S := (C.tests A.guards).next (C.atom A.v A.u)

theorem built_test (c : Guard M) : C.Built (C.test c) :=
  .mul (.mul (.gen _ _) (.gen _ _)) (.gen _ _)

theorem built_tests (L : List (Guard M)) : C.Built (C.tests L) := by
  induction L with
  | nil => exact .unit
  | cons c L ih => exact .mul (C.built_test c) ih

theorem built_form (A : Form M) : C.Built (C.form A) :=
  .mul (C.built_tests A.guards) (.gen _ _)

theorem decode_atom (g h : M) : C.decode (C.atom g h) = phi g h := C.lift_atom g h

theorem decode_test (c : Guard M) : C.decode (C.test c) = cut c.holds := by
  rw [test,decode_next,decode_next,decode_atom,decode_atom,decode_atom,guard_cut]

theorem decode_tests (L : List (Guard M)) : C.decode (C.tests L) = cut (meets L) := by
  induction L with
  | nil =>
    rw [tests,decode_full]
    apply Graph.ext
    funext x y
    change (x = y) = (meets [] x ∧ x = y)
    simp [meets]
  | cons c L ih =>
    rw [tests,decode_next,decode_test,ih]
    apply Graph.ext
    funext x y
    apply propext
    change (∃ z, (c.holds x ∧ x = z) ∧ meets L z ∧ z = y) ↔ (meets (c::L) x ∧ x = y)
    simp only [meets_cons]
    constructor
    · rintro ⟨_,⟨hx,rfl⟩,hl,he⟩
      exact ⟨⟨hx,hl⟩,he⟩
    · rintro ⟨⟨hx,hl⟩,he⟩
      exact ⟨x,⟨hx,rfl⟩,hl,he⟩

theorem decode_form (A : Form M) : C.decode (C.form A) = A.graph := by
  rw [form,decode_next,decode_tests,decode_atom]
  apply Graph.ext
  funext x y
  apply propext
  constructor
  · rintro ⟨_,⟨hl,rfl⟩,ht,hb,he⟩
    exact ⟨⟨⟨ht,hb⟩,hl⟩,he⟩
  · rintro ⟨⟨⟨ht,hb⟩,hl⟩,he⟩
    exact ⟨x,⟨hl,rfl⟩,ht,hb,he⟩

def name (A : Form M) : C.Model := C.tag ⟨C.form A,C.built_form A⟩

theorem read_name (A : Form M) : C.read (C.name A) = A.graph := C.decode_form A

theorem all_names : Function.Surjective C.name := by
  intro X
  obtain ⟨A,ha⟩ := (normal _).mp (C.read_mem X)
  exact ⟨A,C.read_injective ((C.read_name A).trans ha.symm)⟩

theorem name_eq {E : S → Prop} (hE : Sources E) (A B : Form M) :
    C.name A = C.name B ↔ (C.form A).sameOn E (C.form B) := by
  rw [← Panel.kernel_on hE,← C.read_injective.eq_iff,← C.lift_injective.eq_iff]
  exact Iff.rfl

theorem name_mul (A B : Form M) : C.name (A.next B) = C.name A * C.name B := by
  apply C.read_injective
  change C.read (C.name (A.next B)) = C.read (C.times (C.name A) (C.name B))
  rw [C.read_times,C.read_name,C.read_name,C.read_name,A.graph_next]

end Cover

/-- A nonnegative component count, normalized on the identity. -/
structure Count (S : Type) [Monoid S] where
  cost : S → S → ℕ
  left : ∀ x, cost 1 x = 0
  right : ∀ x, cost x 1 = 0
  cocycle : ∀ x y z, cost x y + cost (x*y) z = cost y z + cost x (y*z)

namespace Count

variable {T : Type} [Monoid T] (K : Count T)

structure Twist (_cost : Count T) where
  shape : T
  count : ℕ

private theorem ext {a b : K.Twist} (e : a.shape = b.shape) (f : a.count = b.count) :
    a = b := by
  cases a
  cases b
  cases e
  cases f
  rfl

instance twistMonoid : Monoid K.Twist where
  one := ⟨1,0⟩
  mul a b := ⟨a.shape*b.shape,a.count+b.count+K.cost a.shape b.shape⟩
  one_mul x := by
    apply K.ext
    · exact one_mul _
    · change 0+x.count+K.cost 1 x.shape = _
      simp [K.left]
  mul_one x := by
    apply K.ext
    · exact mul_one _
    · change x.count+0+K.cost x.shape 1 = _
      simp [K.right]
  mul_assoc x y z := by
    apply K.ext
    · exact mul_assoc _ _ _
    · change x.count+y.count+K.cost x.shape y.shape+z.count+K.cost (x.shape*y.shape) z.shape =
        x.count+(y.count+z.count+K.cost y.shape z.shape)+K.cost x.shape (y.shape*z.shape)
      have := K.cocycle x.shape y.shape z.shape
      omega

def cover : Cover K.Twist T where
  shape := {
    toFun := Twist.shape
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  depth := Twist.count
  cost := K.cost
  depth_mul _ _ := rfl
  separates := fun h k => K.ext h k
  change x s := ⟨⟨s,x.count⟩,rfl,rfl⟩

noncomputable def twist_model [Reflect T] : K.cover.Model ≃* ↥(Inn K.Twist) :=
  K.cover.classify

theorem finite_twist_inner [Reflect T] [Finite T] : Finite ↥(Inn K.Twist) :=
  K.cover.finite_inner

end Count

end DiagramInner


/-!
A seven-element band in which a two-step domain cannot be obtained
as an intersection of domains of single generators.
-/

namespace DiagramTest.Example

open InnerMatrix

inductive Seven where
  | one | v | u | t | a | b | c
  deriving DecidableEq

open Seven

def prod : Seven → Seven → Seven
  | one, y => y
  | a, _ => a
  | b, _ => b
  | c, _ => c
  | _, a => a
  | v, b | v, c => b
  | _, b | _, c => c
  | x, _ => x

instance band : Monoid Seven where
  one := one
  mul := prod
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

theorem idempotent (x : Seven) : x*x = x := by cases x <;> rfl

def gate : Guard Seven := ⟨u,v,t⟩

theorem gate_domain (x : Seven) : gate.holds x ↔ x = a ∨ x = b := by
  unfold Guard.holds fixes
  cases x <;> decide

theorem sharp :
    cut gate.holds ∈ Inn Seven ∧
      ¬ ∃ L : Set Seven, ∀ x, gate.holds x ↔ ∀ s ∈ L, fixes s x := by
  have hgen (g h : Seven) : phi g h ∈ Inn Seven :=
    Submonoid.subset_closure ⟨g,h,rfl⟩
  constructor
  · rw [guard_cut]
    exact (Inn Seven).mul_mem ((Inn Seven).mul_mem (hgen _ _) (hgen _ _)) (hgen _ _)
  · rintro ⟨L,hL⟩
    have ha := (hL a).mp ((gate_domain a).mpr (.inl rfl))
    have hb := (hL b).mp ((gate_domain b).mpr (.inr rfl))
    have h : ∀ s : Seven, fixes s a → fixes s b → fixes s v := by
      unfold fixes
      intro s
      cases s <;> decide
    have hv := (hL v).mpr (fun s hs => h s (ha s hs) (hb s hs))
    have bad := (gate_domain v).mp hv
    cases bad <;> contradiction

end DiagramTest.Example
