import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Neither converse in the stability criterion holds

Problem 7.18 of Araújo, Bentz, Kinyon, Konieczny, Malheiro and Mercier.
Both examples have no idempotents. Equality cases account for the use
of an external identity in the principal ideals, the Mitsch order and
the natural conjugacy equations. In the last two relations using the
external identity as either witness forces equality of the endpoints.
-/

namespace StabilityGaps

variable {S : Type} [Semigroup S]

def LeftIdeal (x y : S) := x = y ∨ ∃ a, x = a*y
def RightIdeal (x y : S) := x = y ∨ ∃ a, x = y*a

def Stable (S : Type) [Semigroup S] :=
  (∀ x y : S, LeftIdeal x (x*y) → LeftIdeal (x*y) x) ∧
  (∀ x y : S, RightIdeal x (y*x) → RightIdeal (y*x) x)

def Below (x y : S) :=
  x = y ∨ ∃ s t : S, s*x = x ∧ s*y = x ∧ x*t = x ∧ y*t = x

def Natural (x y : S) :=
  x = y ∨ ∃ g h : S, x*g = g*y ∧ y*h = h*x ∧ h*x*g = y ∧ g*y*h = x

def Separated (S : Type) [Semigroup S] :=
  ∀ x y : S, Natural x y → Below x y → x = y

def NoIdem (S : Type) [Semigroup S] := ∀ a : S, a*a ≠ a

/-- This excludes in particular every embedding of the bicyclic monoid,
even without requiring the map to preserve an ambient identity. -/
theorem no_monoid_map (k : NoIdem S) {A : Type} [Monoid A] (f : A → S)
    (h : ∀ a b, f (a*b) = f a * f b) : False :=
  k (f 1) ((h 1 1).symm.trans (congrArg f (one_mul _)))

inductive Generated (a b : S) : S → Prop where
  | first : Generated a b a
  | second : Generated a b b
  | prod {x y : S} : Generated a b x → Generated a b y → Generated a b (x*y)

structure Glide where
  n : ℕ
  z : ℤ
  pos : n = 0 → 0 < z

theorem glide_ext {a b : Glide} (h : a.n = b.n) (k : a.z = b.z) : a = b := by
  cases a
  cases b
  congr

def compose (x y : Glide) : Glide :=
  ⟨x.n+y.n, x.z + (-1 : ℤ)^x.n * y.z, by
    intro h
    have a : x.n = 0 := by omega
    have b : y.n = 0 := by omega
    rw [a,pow_zero,one_mul]
    exact add_pos (x.pos a) (y.pos b)⟩

instance glideSemi : Semigroup Glide where
  mul := compose
  mul_assoc a b c := by
    apply glide_ext
    · exact Nat.add_assoc _ _ _
    change (compose (compose a b) c).z = (compose a (compose b c)).z
    simp only [compose,pow_add,mul_add,mul_assoc,add_assoc]

theorem n_mul (x y : Glide) : (x*y).n = x.n + y.n := rfl
theorem z_mul (x y : Glide) : (x*y).z = x.z + (-1 : ℤ)^x.n * y.z := rfl

theorem cancel_left (x y z : Glide) (h : x*y = x*z) : y = z := by
  have a := congrArg Glide.n h
  have b := congrArg Glide.z h
  rw [n_mul,n_mul] at a
  rw [z_mul,z_mul] at b
  exact glide_ext (Nat.add_left_cancel a)
    (mul_left_cancel₀ (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) (add_left_cancel b))

theorem cancel_right (x y z : Glide) (h : y*x = z*x) : y = z := by
  have a := congrArg Glide.n h
  have b := congrArg Glide.z h
  rw [n_mul,n_mul] at a
  have c := Nat.add_right_cancel a
  rw [z_mul,z_mul,c] at b
  exact glide_ext c (add_right_cancel b)

theorem no_left_fix (s x : Glide) (h : s*x = x) : False := by
  have a := congrArg Glide.n h
  rw [n_mul] at a
  have k : s.n = 0 := by omega
  have b := congrArg Glide.z h
  rw [z_mul,k,pow_zero,one_mul] at b
  have f := s.pos k
  omega

theorem glide_no_idem : NoIdem Glide := fun x h => no_left_fix x x h

theorem glide_order (x y : Glide) (h : Below x y) : x = y := by
  rcases h with e|⟨s,_,k,_⟩
  · exact e
  exact (no_left_fix s x k).elim

theorem glide_natural (x y : Glide) (h : Natural x y) : x = y := by
  rcases h with e|⟨g,k,_,u,_,w⟩
  · exact e
  exfalso
  apply no_left_fix (g*k) x
  rw [mul_assoc,← u,← mul_assoc,w]

def step : Glide := ⟨0,1,by decide⟩
def turn : Glide := ⟨1,0,by decide⟩

theorem step_then_turn : step*(turn*step) = turn := by
  apply glide_ext <;> rfl

theorem glide_unstable : ¬ Stable Glide := by
  intro h
  rcases h.1 turn step (Or.inr ⟨step,step_then_turn.symm⟩) with e|⟨a,e⟩
  · exact (by decide : (-1 : ℤ) ≠ 0) (congrArg Glide.z e)
  have n := congrArg Glide.n e
  change 1 = a.n + 1 at n
  have u : a.n = 0 := by omega
  have k := congrArg Glide.z e
  rw [z_mul a turn,u,pow_zero,one_mul] at k
  change (-1 : ℤ) = a.z + 0 at k
  have p := a.pos u
  omega

theorem step_line (i : ℕ) :
    ∃ a, Generated step turn a ∧ a.n = 0 ∧ a.z = (i : ℤ)+1 := by
  induction i with
  | zero => exact ⟨step,.first,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨a,h,u,v⟩ := ih
    refine ⟨a*step,h.prod .first,by rw [n_mul,u]; rfl,?_⟩
    rw [z_mul,u,pow_zero,one_mul,v]
    change (i : ℤ)+1+1 = _
    omega

theorem row_one (z : ℤ) : ∃ a, Generated step turn a ∧ a.n = 1 ∧ a.z = z := by
  rcases lt_trichotomy z 0 with k|rfl|k
  · obtain ⟨a,h,u,v⟩ := step_line ((-z).toNat - 1)
    refine ⟨turn*a,Generated.prod .second h,by rw [n_mul,u]; rfl,?_⟩
    rw [z_mul,v]
    change 0 + (-1 : ℤ)^1 * _ = z
    rw [pow_one,neg_one_mul]
    omega
  · exact ⟨turn,.second,rfl,rfl⟩
  obtain ⟨a,h,u,v⟩ := step_line (z.toNat - 1)
  refine ⟨a*turn,h.prod .second,by rw [n_mul,u]; rfl,?_⟩
  rw [z_mul,v]
  change _ + _ * (0 : ℤ) = z
  rw [mul_zero,add_zero]
  omega

theorem all_rows (i : ℕ) (z : ℤ) : ∃ a, Generated step turn a ∧ a.n = i+1 ∧ a.z = z := by
  induction i with
  | zero => exact row_one z
  | succ i ih =>
    obtain ⟨a,h,u,v⟩ := ih
    refine ⟨a*turn,h.prod .second,by rw [n_mul,u]; rfl,?_⟩
    rw [z_mul,v]
    change z + _ * (0 : ℤ) = z
    rw [mul_zero,add_zero]

theorem two_generators (x : Glide) : Generated step turn x := by
  cases e : x.n with
  | zero =>
    have h := x.pos e
    obtain ⟨a,k,u,v⟩ := step_line (x.z.toNat - 1)
    exact (glide_ext (u.trans e.symm) (v.trans (by omega)) : a = x) ▸ k
  | succ i =>
    obtain ⟨a,k,u,v⟩ := all_rows i x.z
    exact (glide_ext (u.trans e.symm) v : a = x) ▸ k

/-- Multipliers have positive length in the lower layer. Acting on
the upper layer discards this length but retains the action. -/
inductive Layer where
  | low (n : ℕ)
  | high (n : ℕ)

def combine : Layer → Layer → Layer
  | .low i, .low j => .low (i+j+1)
  | .high i, .high j => .high (i+j+1)
  | .low _, .high j => .high j
  | .high i, .low _ => .high i

theorem combine_assoc (x y z : Layer) :
    combine (combine x y) z = combine x (combine y z) := by
  cases x <;> cases y <;> cases z <;> simp only [combine] <;> congr 1 <;> omega

theorem layer_ne (a : Layer) : combine a a ≠ a := by
  cases a <;> simp [combine] <;> omega

/-- A Rees matrix whose sandwich entry records an adjacent pair of
letters. A high entry occurs exactly at two consecutive As. -/
def weight : Bool → Bool → Layer
  | true, true => .high 0
  | _, _ => .low 0

structure Record where
  head : Bool
  tag : Layer
  last : Bool
  act : ℕ → ℕ

def joint (x y : Record) : Record :=
  ⟨x.head, combine (combine x.tag (weight x.last y.head)) y.tag,
    y.last, x.act ∘ y.act⟩

instance recordSemi : Semigroup Record where
  mul := joint
  mul_assoc x y z := by
    change joint (joint x y) z = joint x (joint y z)
    simp only [joint,combine_assoc,Function.comp_assoc]

theorem double_ne (x t : Layer) : combine (combine x t) x ≠ x := by
  cases x <;> cases t <;> simp [combine] <;> omega

def a : Record := ⟨true,.low 0,true,Nat.succ ∘ Nat.succ⟩
def b : Record := ⟨false,.low 0,false,Nat.pred⟩

def Lift := {x : Record // Generated a b x}

instance liftSemi : Semigroup Lift where
  mul x y := ⟨x.val*y.val,x.property.prod y.property⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)

def A : Lift := ⟨a,.first⟩
def B : Lift := ⟨b,.second⟩

theorem lift_two_generators (x : Lift) : Generated A B x := by
  rcases x with ⟨x,h⟩
  induction h with
  | first => exact .first
  | second => exact .second
  | prod _ _ u v => exact u.prod v

def up : Lift := B*A
def down : Lift := B*(B*(B*A))
def top : Lift := B*(B*(B*(B*(A*A))))
def cut : Lift := up*down
def lower : Lift := up*top*down

theorem lift_no_idem : NoIdem Lift := by
  intro x h
  apply double_ne x.val.tag (weight x.val.last x.val.head)
  exact congrArg (fun z : Lift => z.val.tag) h

theorem distinct : lower ≠ top := by
  intro e
  exact Nat.succ_ne_zero 0 (congrArg (fun x : Lift => x.val.act 0) e)

theorem three_relations (p q y : S) (hp : p*y = y*p) (hq : q*y = y*q)
    (he : p*q*y = y) :
    Below (q*y*p) y ∧ Natural (q*y*p) y := by
  have hr : y*(p*q) = y := by rw [← mul_assoc,← hp,mul_assoc,← hq,← mul_assoc,he]
  have l : q*p*y = q*y*p := by rw [mul_assoc,hp,mul_assoc]
  have r : y*(q*p) = q*y*p := by rw [← mul_assoc,← hq]
  have u : p*(q*y*p) = y*p := by rw [← mul_assoc,← mul_assoc,he]
  have v : q*y*p*q = q*y := by rw [mul_assoc,mul_assoc,hr]
  exact ⟨Or.inr ⟨q*p,q*p,by rw [mul_assoc,u,← mul_assoc],l,
    by rw [← mul_assoc,v],r⟩,
    Or.inr ⟨q,p,v,u.symm,by rw [u,mul_assoc,hr],rfl⟩⟩

theorem lifted_order : Below lower top :=
  (three_relations down up top rfl rfl rfl).1

theorem lifted_natural : Natural lower top :=
  (three_relations down up top rfl rfl rfl).2

theorem commute_generator (s x : S) (h : Generated s s x) : s*x = x*s := by
  induction h with
  | first | second => rfl
  | prod _ _ u v => rw [← mul_assoc,u,mul_assoc,v,mul_assoc]

theorem one_stable (s : S) (h : ∀ x : S, Generated s s x) : Stable S := by
  have comm (x y : S) : y*x = x*y := by
    induction h y with
    | first | second => exact commute_generator s x (h x)
    | prod _ _ u v => rw [mul_assoc,v,← mul_assoc,u,mul_assoc]
  constructor
  · exact fun x y _ => Or.inr ⟨y,comm y x⟩
  · exact fun x y _ => Or.inr ⟨y,comm x y⟩

theorem first_failure : Separated Glide ∧ ¬ Stable Glide :=
  ⟨fun x y _ h => glide_order x y h,glide_unstable⟩

theorem second_failure : NoIdem Lift ∧ ¬ Separated Lift :=
  ⟨lift_no_idem,fun s => distinct (s _ _ lifted_natural lifted_order)⟩

end StabilityGaps
