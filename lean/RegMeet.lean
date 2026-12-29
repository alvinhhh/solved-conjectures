import InnerDefs
import RegJ
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Monotone.Defs
import RegChain

section

/-!
# The semilattice quotient in a J-trivial monoid

The graphs of the generators are already partial identities, and
multiplying their parameters corresponds to intersecting domains.
-/

open InnerMatrix

namespace RegInner

variable {S : Type} [Monoid S]

def delta (s : S) : Graph S := ⟨fun a b => Fixes s a ∧ a = b⟩

theorem delta_phi (s : S) : delta s = phi s 1 := by
  apply Graph.ext
  funext a b
  apply propext
  change ((s * a = a ∧ a * s = a) ∧ a = b) ↔
    (s * 1 * a = a ∧ a * (s * 1) = a ∧ 1 * a * s = b)
  rw [mul_one, one_mul]
  exact ⟨fun ⟨⟨hl,hr⟩,h⟩ => ⟨hl,hr,hr.trans h⟩,
    fun ⟨hl,hr,h⟩ => ⟨⟨hl,hr⟩,hr.symm.trans h⟩⟩

theorem delta_one : delta (1 : S) = 1 := by
  apply Graph.ext
  funext a b
  apply propext
  exact ⟨fun h => h.2, fun h => ⟨⟨one_mul _,mul_one _⟩,h⟩⟩

theorem delta_mul_rel (s t a b : S) :
    (delta s * delta t).rel a b ↔ (Fixes s a ∧ Fixes t a) ∧ a = b := by
  constructor
  · rintro ⟨u, ⟨hs, rfl⟩, ht, h⟩
    exact ⟨⟨hs,ht⟩,h⟩
  · rintro ⟨⟨hs,ht⟩,h⟩
    exact ⟨a, ⟨hs,rfl⟩,ht,h⟩

theorem delta_mul_iff : (∀ s t : S, delta (s * t) = delta s * delta t) ↔
    Multiplicative S := by
  constructor
  · intro h s t a
    have hh := delta_mul_rel s t a a
    rw [← h] at hh
    exact ⟨fun h => (hh.mp ⟨h,rfl⟩).1,fun h => (hh.mpr ⟨h,rfl⟩).1⟩
  · intro hm s t
    apply Graph.ext
    funext a b
    apply propext
    rw [delta_mul_rel, ← hm]
    rfl

theorem delta_mul_iff_jTrivial [Finite S] :
    (∀ s t : S, delta (s * t) = delta s * delta t) ↔ JTrivial S :=
  delta_mul_iff.trans multiplicative_iff_jTrivial_of_finite

theorem delta_eq_iff (s t : S) :
    delta s = delta t ↔ ∀ a, Fixes s a ↔ Fixes t a := by
  constructor
  · intro h a
    have h' : (delta s).rel a a ↔ (delta t).rel a a := by rw [h]
    exact ⟨fun hs => (h'.mp ⟨hs,rfl⟩).1,fun ht => (h'.mpr ⟨ht,rfl⟩).1⟩
  · intro h
    apply Graph.ext
    funext a b
    exact propext (and_congr (h a) Iff.rfl)

namespace JTrivial

theorem generator (h : JTrivial S) (g k : S) : phi g k = delta (g * k) := by
  apply Graph.ext
  funext a b
  apply propext
  constructor
  · rintro ⟨hl,hr,ho⟩
    exact ⟨⟨hl,hr⟩,(h.inner_eq g k a ⟨hl,hr⟩).symm.trans ho⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨ha.1, ha.2, h.inner_eq g k a ha⟩

def quotient (h : JTrivial S) : S →* ↥(Inn S) where
  toFun s := ⟨delta s, Submonoid.subset_closure ⟨s,1,delta_phi s⟩⟩
  map_one' := Subtype.ext delta_one
  map_mul' s t := Subtype.ext (delta_mul_iff.mpr h.multiplicative s t)

theorem onto (h : JTrivial S) : Function.Surjective h.quotient := by
  rintro ⟨r,hr⟩
  suffices ∃ s : S, delta s = r by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, Subtype.ext hs⟩
  induction hr using Submonoid.closure_induction with
  | mem r e =>
    obtain ⟨g,k,rfl⟩ := e
    exact ⟨g*k,(h.generator g k).symm⟩
  | one => exact ⟨1,delta_one⟩
  | mul _ _ _ _ a b =>
    obtain ⟨s, rfl⟩ := a
    obtain ⟨t, rfl⟩ := b
    exact ⟨s*t,delta_mul_iff.mpr h.multiplicative s t⟩

theorem semilattice (h : JTrivial S) (x y : ↥(Inn S)) :
    x * y = y * x ∧ x * x = x := by
  obtain ⟨s, rfl⟩ := h.onto x
  obtain ⟨t, rfl⟩ := h.onto y
  constructor
  · rw [← map_mul, ← map_mul]
    apply Subtype.ext
    apply (delta_eq_iff _ _).mpr
    intro a
    rw [h.multiplicative, h.multiplicative, and_comm]
  · rw [← map_mul]
    apply Subtype.ext
    apply (delta_eq_iff _ _).mpr
    intro a
    rw [h.multiplicative, and_self]

theorem fiber (h : JTrivial S) {s t : S} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : IsIdempotentElem (s ^ m)) (hf : IsIdempotentElem (t ^ n)) :
    h.quotient s = h.quotient t ↔ s ^ m = t ^ n := by
  rw [← h.multiplicative.domains_eq_iff hm hn he hf, ← delta_eq_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

noncomputable def idempotents (h : JTrivial S) (hp : HasIdempotentPowers S) :
    {e : S // IsIdempotentElem e} ≃ ↥(Inn S) :=
  Equiv.ofBijective (fun e => h.quotient e.1) (by
    constructor
    · intro e f he
      have h₁ := (h.fiber (s := e.1) (t := f.1) (m := 1) (n := 1)
        (by decide) (by decide) (by rw [pow_one]; exact e.2)
        (by rw [pow_one]; exact f.2)).mp he
      exact Subtype.ext (by simpa only [pow_one] using h₁)
    · intro r
      obtain ⟨s,rfl⟩ := h.onto r
      obtain ⟨m,hm,he⟩ := hp s
      refine ⟨⟨s ^ m,he⟩,?_⟩
      change h.quotient (s ^ m) = h.quotient s
      rw [map_pow]
      exact IsIdempotentElem.pow_eq (h.semilattice (h.quotient s) 1).2 hm.ne')

/-- The largest semilattice quotient, expressed by its universal property. -/
theorem universal (h : JTrivial S) (hp : HasIdempotentPowers S)
    {T : Type*} [Monoid T] (f : S →* T) (hi : ∀ a : T, IsIdempotentElem a) :
    ∃! g : ↥(Inn S) →* T, ∀ a : S, g (h.quotient a) = f a := by
  have hf {s t : S} (e : h.quotient s = h.quotient t) : f s = f t := by
    obtain ⟨m,hm,he⟩ := hp s
    obtain ⟨n,hn,he'⟩ := hp t
    have hst := congrArg f ((h.fiber hm hn he he').mp e)
    rwa [map_pow,map_pow,(hi _).pow_eq hm.ne',(hi _).pow_eq hn.ne'] at hst
  choose u hu using h.onto
  let v := fun r => f (u r)
  have hv (a : S) : v (h.quotient a) = f a := hf (hu _)
  let g : ↥(Inn S) →* T := {
    toFun := v
    map_one' := by rw [← map_one h.quotient, hv, map_one]
    map_mul' := by
      intro r s
      obtain ⟨a,rfl⟩ := h.onto r
      obtain ⟨b,rfl⟩ := h.onto s
      rw [← map_mul,hv,hv,hv,map_mul] }
  refine ⟨g,hv,?_⟩
  intro k hk
  apply MonoidHom.ext
  intro r
  obtain ⟨a, rfl⟩ := h.onto r
  exact (hk a).trans (hv a).symm

end JTrivial

end RegInner

end

section

namespace RegInterior

section Poset

variable (X : Type*) [PartialOrder X]

/-- Regressive monotone maps with multiplication given by composition. -/
def maps : Submonoid (Function.End X) where
  carrier := {f | Monotone (fun x : X => f x) ∧ ∀ x, f x ≤ x}
  one_mem' := ⟨fun _ _ h => h, fun _ => le_rfl⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨fun _ _ h => hf.1 (hg.1 h), fun x => (hf.2 (g x)).trans (hg.2 x)⟩

abbrev Map := ↥(maps X)

instance [Finite X] : Finite (Map X) := by
  classical
  let _ := Fintype.ofFinite X
  exact Finite.of_injective (fun f : Map X => fun x : X => f.1 x)
    (fun _ _ h => Subtype.ext h)

variable {X}

theorem map_ext {f g : Map X} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)

private theorem sandwich_le (f g h : Map X) (x : X) :
    (f * g * h).1 x ≤ g.1 x :=
  (f.2.2 (g.1 (h.1 x))).trans (g.2.1 (h.2.2 x))

theorem jTrivial (X : Type*) [PartialOrder X] : RegInner.JTrivial (Map X) := by
  rintro a b ⟨f, g, ha⟩ ⟨h, k, hb⟩
  apply map_ext
  intro x
  apply le_antisymm
  · rw [ha]
    exact sandwich_le f b g x
  · rw [hb]
    exact sandwich_le h a k x

def fixed (f : Map X) : Set X := {x | f.1 x = x}

theorem fixed_mul (f g : Map X) : fixed (f * g) = fixed f ∩ fixed g := by
  apply Set.ext
  intro x
  change f.1 (g.1 x) = x ↔ f.1 x = x ∧ g.1 x = x
  constructor
  · intro h
    have hg := le_antisymm (g.2.2 x) (h.ge.trans (f.2.2 (g.1 x)))
    rw [hg] at h
    exact ⟨h, hg⟩
  · rintro ⟨hf, hg⟩
    rw [hg, hf]

theorem fixed_pow (f : Map X) {n : ℕ} (hn : 0 < n) : fixed (f ^ n) = fixed f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  clear hn
  induction k with
  | zero => rw [pow_one]
  | succ k ih => rw [pow_succ f (k + 1), fixed_mul, ih, Set.inter_self]

/-- A subset admitting a greatest member below each point. -/
def IsSystem (U : Set X) : Prop :=
  ∀ x : X, ∃ y, IsGreatest {z : X | z ∈ U ∧ z ≤ x} y

theorem greatest_fixed {f : Map X} (hf : IsIdempotentElem f) (x : X) :
    IsGreatest {z : X | z ∈ fixed f ∧ z ≤ x} (f.1 x) := by
  refine ⟨⟨congrArg (fun g : Map X => g.1 x) hf.eq, f.2.2 x⟩, ?_⟩
  intro z hz
  have he : f.1 z = z := hz.1
  exact he.ge.trans (f.2.1 hz.2)

theorem fixed_injective {f g : Map X} (hf : IsIdempotentElem f)
    (hg : IsIdempotentElem g) (h : fixed f = fixed g) : f = g := by
  apply map_ext
  intro x
  have hfx := greatest_fixed hf x
  rw [h] at hfx
  exact hfx.unique (greatest_fixed hg x)

theorem IsSystem.exists_idempotent {U : Set X} (hU : IsSystem U) :
    ∃ f : Map X, IsIdempotentElem f ∧ fixed f = U := by
  let p (x : X) := Classical.choose (hU x)
  have hp (x : X) : IsGreatest {z : X | z ∈ U ∧ z ≤ x} (p x) :=
    Classical.choose_spec (hU x)
  have hm : Monotone p := by
    intro x y h
    exact (hp y).2 ⟨(hp x).1.1, (hp x).1.2.trans h⟩
  have hfix (x : X) : p x = x ↔ x ∈ U := by
    constructor
    · intro he
      rw [← he]
      exact (hp x).1.1
    · intro hx
      exact le_antisymm (hp x).1.2 ((hp x).2 ⟨hx, le_rfl⟩)
  refine ⟨⟨p, hm, fun x => (hp x).1.2⟩, ?_, Set.ext hfix⟩
  apply map_ext
  intro x
  exact (hfix (p x)).mpr (hp x).1.1

noncomputable def idempotentEquiv (X : Type*) [PartialOrder X] :
    {f : Map X // IsIdempotentElem f} ≃ {U : Set X // IsSystem U} :=
  Equiv.ofBijective
    (fun f => ⟨fixed f.1, fun x => ⟨_, greatest_fixed f.2 x⟩⟩) (by
      constructor
      · intro f g h
        exact Subtype.ext (fixed_injective f.2 g.2 (congrArg Subtype.val h))
      · intro U
        obtain ⟨f, hf, he⟩ := U.2.exists_idempotent
        exact ⟨⟨f, hf⟩, Subtype.ext he⟩)

end Poset

section Chain

variable {X : Type*} [LinearOrder X] [OrderBot X] [Finite X]

theorem isSystem_iff_bot_mem (U : Set X) : IsSystem U ↔ ⊥ ∈ U := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := h ⊥
    have he : y = ⊥ := le_antisymm hy.1.2 bot_le
    rw [← he]
    exact hy.1.1
  · intro h x
    let s := {z : X | z ∈ U ∧ z ≤ x}
    have hs := Set.toFinite s
    have hn := hs.toFinset_nonempty.mpr ⟨⊥, h, bot_le⟩
    have hm := hs.toFinset.isGreatest_max' hn
    rw [hs.coe_toFinset] at hm
    exact ⟨_, hm⟩

/-- Dropping the compulsory bottom point identifies the systems with a power set. -/
def chainEquiv (X : Type*) [LinearOrder X] [OrderBot X] [Finite X] :
    {U : Set X // IsSystem U} ≃ Set {x : X // x ≠ ⊥} where
  toFun U := {x | x.1 ∈ U.1}
  invFun V := ⟨{x | ∀ h : x ≠ ⊥, ⟨x, h⟩ ∈ V},
    (isSystem_iff_bot_mem _).mpr (fun h => (h rfl).elim)⟩
  left_inv U := by
    apply Subtype.ext
    apply Set.ext
    intro x
    change (∀ _ : x ≠ ⊥, x ∈ U.1) ↔ x ∈ U.1
    constructor
    · intro h
      by_cases hx : x = ⊥
      · rw [hx]
        exact (isSystem_iff_bot_mem _).mp U.2
      · exact h hx
    · exact fun h _ => h
  right_inv V := by
    apply Set.ext
    intro x
    exact ⟨fun h => h x.2, fun h _ => h⟩

end Chain

end RegInterior

end

section

/-!
# Partial inner maps of a finite poset's regressive monotone maps
-/

namespace RegInterior

open InnerMatrix RegInner

section Poset

variable {X : Type} [PartialOrder X] [Finite X]

/-- The observable fixed-point system of a partial inner map. -/
noncomputable def classify (X : Type) [PartialOrder X] [Finite X] :
    ↥(Inn (Map X)) ≃ {U : Set X // IsSystem U} :=
  ((jTrivial X).idempotents (hasIdempotentPowers_of_finite (Map X))).symm.trans
    (idempotentEquiv X)

theorem classify_quotient (f : Map X) :
    (classify X ((jTrivial X).quotient f)).1 = fixed f := by
  let e := (jTrivial X).idempotents (hasIdempotentPowers_of_finite (Map X))
  obtain ⟨n, hn, hfn⟩ := hasIdempotentPowers_of_finite (Map X) f
  let a : {g : Map X // IsIdempotentElem g} := ⟨f^n, hfn⟩
  have he : (jTrivial X).quotient f = e a := by
    apply Subtype.ext
    apply (delta_eq_iff f (f^n)).mpr
    intro x
    exact ((jTrivial X).multiplicative.fixes_pow_iff f x hn).symm
  rw [he]
  change (idempotentEquiv X (e.symm (e a))).1 = fixed f
  rw [Equiv.symm_apply_apply]
  exact fixed_pow f hn

theorem classify_mul (a b : ↥(Inn (Map X))) :
    (classify X (a * b)).1 = (classify X a).1 ∩ (classify X b).1 := by
  obtain ⟨f, rfl⟩ := (jTrivial X).onto a
  obtain ⟨g, rfl⟩ := (jTrivial X).onto b
  rw [← map_mul, classify_quotient, classify_quotient, classify_quotient, fixed_mul]

theorem classify_one :
    (classify X 1).1 = Set.univ := by
  rw [← map_one (jTrivial X).quotient, classify_quotient]
  exact Set.eq_univ_of_forall (fun _ => rfl)

end Poset

section Chain

variable {X : Type} [LinearOrder X] [OrderBot X] [Finite X]

/-- On a chain, only the bottom fixed point is compulsory. -/
noncomputable def boolean (X : Type) [LinearOrder X] [OrderBot X] [Finite X] :
    ↥(Inn (Map X)) ≃ Set {x : X // x ≠ ⊥} :=
  (classify X).trans (chainEquiv X)

theorem boolean_mul (a b : ↥(Inn (Map X))) :
    boolean X (a*b) = boolean X a ∩ boolean X b := by
  apply Set.ext
  intro x
  change x.1 ∈ (classify X (a*b)).1 ↔ x.1 ∈ (classify X a).1 ∩ (classify X b).1
  rw [classify_mul]

theorem boolean_one :
    boolean X 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  change x.1 ∈ (classify X 1).1
  rw [classify_one]
  exact Set.mem_univ _

end Chain

end RegInterior

end

section

/-! The common case of IF and IC. Undefined is represented by bottom.
No finiteness, linearity, or monotonicity assumption is needed. -/

namespace RegInject

open InnerMatrix

structure Action (S : Type) (Y : Type*) [Monoid S] [PartialOrder Y] [OrderBot Y] where
  f : S → Y → Y
  faithful : Function.Injective f
  comp : ∀ s t x, f (s * t) x = f s (f t x)
  down : ∀ s x, f s x ≤ x
  inj : ∀ s x y, f s x = f s y → f s y ≠ ⊥ → x = y
  realize : ∀ U : Set Y, ⊥ ∈ U → ∃ e : S,
    (∀ x ∈ U, f e x = x) ∧ (∀ x ∉ U, f e x = ⊥)

namespace Action

variable {S : Type} {Y : Type*} [Monoid S] [PartialOrder Y] [OrderBot Y]
variable (A : Action S Y)

def fixed (s : S) : Set Y := {x | A.f s x = x}

/-- Both endpoints of every defined arrow of a lie in U. -/
def supported (U : Set Y) (a : S) : Prop :=
  ∀ x, A.f a x ≠ ⊥ → x ∈ U ∧ A.f a x ∈ U

def diag (U : Set Y) : Graph S := ⟨fun a b => A.supported U a ∧ a = b⟩

theorem map_bot (s : S) : A.f s ⊥ = ⊥ := le_antisymm (A.down s ⊥) bot_le

theorem fixed_mul (g h : S) : A.fixed (g * h) = A.fixed g ∩ A.fixed h := by
  ext x
  change A.f (g * h) x = x ↔ A.f g x = x ∧ A.f h x = x
  rw [A.comp]
  constructor
  · intro he
    have hh := le_antisymm (A.down h x) (he.ge.trans (A.down g (A.f h x)))
    rw [hh] at he
    exact ⟨he, hh⟩
  · rintro ⟨hg, hh⟩
    rw [hh, hg]

theorem domain_iff (s a : S) :
    (s * a = a ∧ a * s = a) ↔ A.supported (A.fixed s) a := by
  constructor
  · rintro ⟨hl, hr⟩ x hx
    change A.f s x = x ∧ A.f s (A.f a x) = A.f a x
    exact ⟨A.inj a (A.f s x) x (by rw [← A.comp, hr]) hx, by rw [← A.comp, hl]⟩
  · intro h
    constructor
    · apply A.faithful
      funext x
      rw [A.comp]
      by_cases hx : A.f a x = ⊥
      · rw [hx, A.map_bot]
      exact (h x hx).2
    · apply A.faithful
      funext x
      rw [A.comp]
      by_cases hs : A.f s x = x
      · rw [hs]
      have hz : A.f a x = ⊥ := by
        by_contra hx
        exact hs (h x hx).1
      rw [hz]
      by_contra hy
      have hn : A.f s x ≠ ⊥ := by
        intro he
        exact hy (by rw [he, A.map_bot])
      exact hs (A.inj s (A.f s x) x (h (A.f s x) hy).1 hn)

theorem supported_inter (U V : Set Y) (a : S) :
    A.supported (U ∩ V) a ↔ A.supported U a ∧ A.supported V a := by
  constructor
  · intro h
    exact ⟨fun x hx => ⟨(h x hx).1.1, (h x hx).2.1⟩,
      fun x hx => ⟨(h x hx).1.2, (h x hx).2.2⟩⟩
  · rintro ⟨hu, hv⟩ x hx
    exact ⟨⟨(hu x hx).1, (hv x hx).1⟩, ⟨(hu x hx).2, (hv x hx).2⟩⟩

theorem phi_eq (g h : S) : phi g h = A.diag (A.fixed g ∩ A.fixed h) := by
  apply Graph.ext
  funext a b
  apply propext
  change (g * h * a = a ∧ a * (g * h) = a ∧ h * a * g = b) ↔
    A.supported (A.fixed g ∩ A.fixed h) a ∧ a = b
  rw [← and_assoc, A.domain_iff, A.fixed_mul, A.supported_inter]
  have he : A.supported (A.fixed g) a ∧ A.supported (A.fixed h) a → h * a * g = a := by
    rintro ⟨hg, hh⟩
    rw [((A.domain_iff h a).mpr hh).1, ((A.domain_iff g a).mpr hg).2]
  exact ⟨fun ⟨ha, hab⟩ => ⟨ha, (he ha).symm.trans hab⟩,
    fun ⟨ha, hab⟩ => ⟨ha, (he ha).trans hab⟩⟩

theorem diag_mul (U V : Set Y) : A.diag U * A.diag V = A.diag (U ∩ V) := by
  apply Graph.ext
  funext a b
  apply propext
  change (∃ c, (A.supported U a ∧ a = c) ∧ (A.supported V c ∧ c = b)) ↔
    A.supported (U ∩ V) a ∧ a = b
  rw [A.supported_inter]
  constructor
  · rintro ⟨c, ⟨hu, rfl⟩, hv, rfl⟩
    exact ⟨⟨hu, hv⟩, rfl⟩
  · rintro ⟨⟨hu, hv⟩, rfl⟩
    exact ⟨a, ⟨hu, rfl⟩, hv, rfl⟩

theorem diag_univ : A.diag Set.univ = 1 := by
  apply Graph.ext
  funext a b
  apply propext
  change (A.supported Set.univ a ∧ a = b) ↔ a = b
  exact ⟨And.right, fun h => ⟨fun _ _ => ⟨trivial, trivial⟩, h⟩⟩

theorem diag_generator (U : Set Y) (hu : ⊥ ∈ U) : ∃ e : S, A.diag U = phi e e := by
  obtain ⟨e, keep, drop⟩ := A.realize U hu
  have he : A.fixed e = U := by
    ext x
    change A.f e x = x ↔ x ∈ U
    refine ⟨fun hx => ?_, keep x⟩
    by_contra hn
    exact hn (((drop x hn).symm.trans hx) ▸ hu)
  exact ⟨e, by rw [A.phi_eq, he, Set.inter_self]⟩

private theorem subset_of_diag_eq {U V : Set Y} (hu : ⊥ ∈ U) (hv : ⊥ ∈ V)
    (he : A.diag U = A.diag V) : U ⊆ V := by
  obtain ⟨e, keep, drop⟩ := A.realize U hu
  have h : (A.diag U).rel e e := by
    refine ⟨fun x hx => ?_, rfl⟩
    have hxu : x ∈ U := by
      by_contra hn
      exact hx (drop x hn)
    exact ⟨hxu, by rw [keep x hxu]; exact hxu⟩
  rw [he] at h
  intro x hx
  by_cases hz : x = ⊥
  · exact hz.symm ▸ hv
  exact (h.1 x (by rw [keep x hx]; exact hz)).1

theorem diag_injective {U V : Set Y} (hu : ⊥ ∈ U) (hv : ⊥ ∈ V)
    (he : A.diag U = A.diag V) : U = V :=
  Set.Subset.antisymm (A.subset_of_diag_eq hu hv he) (A.subset_of_diag_eq hv hu he.symm)

theorem mem_iff (r : Graph S) : r ∈ Inn S ↔ ∃ U : Set Y, ⊥ ∈ U ∧ r = A.diag U := by
  constructor
  · intro hr
    unfold Inn at hr
    induction hr using Submonoid.closure_induction with
    | mem r hr =>
      obtain ⟨g, h, rfl⟩ := hr
      exact ⟨A.fixed g ∩ A.fixed h, ⟨A.map_bot g, A.map_bot h⟩, A.phi_eq g h⟩
    | one => exact ⟨Set.univ, trivial, A.diag_univ.symm⟩
    | mul r t _ _ hr ht =>
      obtain ⟨U, hu, rfl⟩ := hr
      obtain ⟨V, hv, rfl⟩ := ht
      exact ⟨U ∩ V, ⟨hu, hv⟩, A.diag_mul U V⟩
  · rintro ⟨U, hu, rfl⟩
    obtain ⟨e, he⟩ := A.diag_generator U hu
    exact Submonoid.subset_closure (show A.diag U ∈ {r | ∃ g h : S, r = phi g h} from
      ⟨e, e, he⟩)

/-- Adjoin the undefined point to a subset of the ordinary points. -/
def extendSet (U : Set {x : Y // x ≠ ⊥}) : Set Y :=
  {x | ∀ h : x ≠ ⊥, (⟨x, h⟩ : {x : Y // x ≠ ⊥}) ∈ U}

private theorem bot_mem (U : Set {x : Y // x ≠ ⊥}) : ⊥ ∈ extendSet U :=
  fun h => (h rfl).elim

/-- The Boolean classification, indexed by all subsets of the ordinary points. -/
noncomputable def classify : Set {x : Y // x ≠ ⊥} ≃ ↥(Inn S) :=
  Equiv.ofBijective (fun U => ⟨A.diag (extendSet U),
    (A.mem_iff _).mpr ⟨_, bot_mem U, rfl⟩⟩) <| by
    constructor
    · intro U V h
      have he := A.diag_injective (bot_mem U) (bot_mem V) (congrArg Subtype.val h)
      apply Set.ext
      intro x
      constructor
      · intro hx
        have ht : x.val ∈ extendSet V := he ▸ (show x.val ∈ extendSet U from fun _ => hx)
        exact ht x.property
      · intro hx
        have ht : x.val ∈ extendSet U := he.symm ▸ (show x.val ∈ extendSet V from fun _ => hx)
        exact ht x.property
    · intro r
      obtain ⟨U, hu, hr⟩ := (A.mem_iff r.val).mp r.property
      let V : Set {x : Y // x ≠ ⊥} := {x | x.val ∈ U}
      have he : extendSet V = U := by
        apply Set.ext
        intro x
        refine ⟨fun hx => ?_, fun hx _ => hx⟩
        by_cases hz : x = ⊥
        · exact hz.symm ▸ hu
        exact hx hz
      exact ⟨V, Subtype.ext ((congrArg A.diag he).trans hr.symm)⟩

theorem classify_apply (U : Set {x : Y // x ≠ ⊥}) :
    (A.classify U).val = A.diag (extendSet U) := rfl

theorem classify_inter (U V : Set {x : Y // x ≠ ⊥}) :
    A.classify (U ∩ V) = A.classify U * A.classify V := by
  apply Subtype.ext
  change A.diag (extendSet (U ∩ V)) = A.diag (extendSet U) * A.diag (extendSet V)
  rw [A.diag_mul]
  apply congrArg A.diag
  apply Set.ext
  intro x
  exact ⟨fun h => ⟨fun hx => (h hx).1, fun hx => (h hx).2⟩,
    fun h hx => ⟨h.1 hx, h.2 hx⟩⟩

theorem classify_univ : A.classify Set.univ = 1 := by
  apply Subtype.ext
  change A.diag (extendSet Set.univ) = 1
  have he : extendSet (Set.univ : Set {x : Y // x ≠ ⊥}) = Set.univ := by
    apply Set.ext
    intro x
    exact ⟨fun _ => trivial, fun _ _ => trivial⟩
  rw [he, A.diag_univ]

end Action

end RegInject

end

section

/-! Partial regressive injections, with and without order preservation. -/

namespace RegChain

open InnerMatrix

def injections (b : Prop) (X : Type) [LinearOrder X] [OrderBot X] :
    Submonoid (Function.End X) where
  carrier := {f | Legal b f ∧ ∀ i j, f i = f j → f j ≠ ⊥ → i = j}
  one_mem' := ⟨(1 : M b X).property,fun _ _ h _ => h⟩
  mul_mem' := by
    intro f g hf hg
    refine ⟨(maps b X).mul_mem hf.1 hg.1, ?_⟩
    intro i j hij hpos
    have hne : g j ≠ ⊥ := fun he => hpos (le_bot_iff.mp ((hf.1.1 (g j)).trans he.le))
    exact hg.2 i j (hf.2 _ _ hij hpos) hne

abbrev Inj (b : Prop) (X : Type) [LinearOrder X] [OrderBot X] := ↥(injections b X)

def injAction (b : Prop) (X : Type) [LinearOrder X] [OrderBot X] :
    RegInject.Action (Inj b X) X where
  f a := a.1
  faithful := fun _ _ h => Subtype.ext h
  comp := fun _ _ _ => rfl
  down a := a.2.1.1
  inj a := a.2.2
  realize := by
    classical
    intro U _
    let f (i : X) := if i ∈ U then i else ⊥
    have hl (i : X) : f i ≤ i := by
      unfold f
      split
      · exact le_rfl
      · exact bot_le
    have hn (i : X) (hi : f i ≠ ⊥) : f i = i := by
      by_cases hm : i ∈ U
      · exact ite_eq_left hm
      · exact (hi (ite_eq_right hm)).elim
    have he : Legal b f := by
      refine ⟨hl,?_⟩
      intro _ i j hij hj
      exact ((hl i).trans hij).trans (hn j hj).ge
    have hi (i j : X) (h : f i = f j) (hj : f j ≠ ⊥) : i = j :=
      (hn i (fun he => hj (h.symm.trans he))).symm.trans (h.trans (hn j hj))
    exact ⟨⟨f,he,hi⟩,fun _ h => ite_eq_left h,fun _ h => ite_eq_right h⟩

/-- The same formula for IF and IC, with a pointed chain for partial maps. -/
noncomputable def injBoolean (b : Prop) (X : Type) [LinearOrder X] [OrderBot X] :
    Set {x : X // x ≠ ⊥} ≃ ↥(Inn (Inj b X)) :=
  (injAction b X).classify

theorem injBoolean_inter (b : Prop) {X : Type} [LinearOrder X] [OrderBot X]
    (U V : Set {x : X // x ≠ ⊥}) :
    injBoolean b X (U ∩ V) = injBoolean b X U * injBoolean b X V :=
  (injAction b X).classify_inter U V

theorem injBoolean_univ (b : Prop) (X : Type) [LinearOrder X] [OrderBot X] :
    injBoolean b X Set.univ = 1 :=
  (injAction b X).classify_univ

end RegChain

end
