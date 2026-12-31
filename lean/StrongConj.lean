import Init

set_option autoImplicit false

namespace StrongConj

/-! Problem 6.15. The three points and the identity extension are separate
types. In particular the quantifiers over possible factors and conjugators
below include the adjoined identity. -/

inductive Three where
  | z
  | e
  | x

open Three

def mul : Three → Three → Three
  | z, _ => z
  | _, z => z
  | _, _ => e

theorem mul_assoc (a b c : Three) :
    mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem absorbing (a : Three) : mul z a = z ∧ mul a z = z := by
  cases a <;> exact ⟨rfl, rfl⟩

theorem no_identity : ¬ ∃ u : Three, ∀ a, mul u a = a := by
  rintro ⟨u, hu⟩
  have hx := hu x
  cases u <;> simp [mul] at hx

def InSquare (a : Three) : Prop := ∃ u v, mul u v = a

theorem square_iff (a : Three) : InSquare a ↔ a = z ∨ a = e := by
  constructor
  · rintro ⟨u, v, rfl⟩
    cases u <;> cases v <;> simp [mul]
  · rintro (rfl | rfl)
    · exact ⟨z, z, rfl⟩
    · exact ⟨e, e, rfl⟩

theorem idempotent_iff (a : Three) : mul a a = a ↔ a = z ∨ a = e := by
  cases a <;> simp [mul]

-- The identity and inverse equations for membership in a local group.
def GroupElement (a : Three) : Prop :=
  ∃ p y, mul p p = p ∧ mul p a = a ∧ mul a p = a ∧
    mul p y = y ∧ mul y p = y ∧ mul a y = p ∧ mul y a = p

theorem in_W (u v : Three) : GroupElement (mul u v) := by
  have h := (idempotent_iff (mul u v)).mpr
    ((square_iff (mul u v)).mp ⟨u, v, rfl⟩)
  exact ⟨mul u v, mul u v, h, h, h, h, h, h, h⟩

theorem x_not_regular : ¬ ∃ t, mul (mul x t) x = x := by
  rintro ⟨t, ht⟩
  cases t <;> simp [mul] at ht

def omegaPart (a : Three) : Three := mul a a

theorem omega_certificate (a : Three) :
    mul (omegaPart a) (omegaPart a) = omegaPart a ∧
    mul (omegaPart a) a = omegaPart a ∧ mul a (omegaPart a) = omegaPart a := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

def StrictBelow (d f : Three) : Prop :=
  mul d d = d ∧ mul f f = f ∧ mul d f = d ∧ mul f d = d ∧ d ≠ f

theorem strict_iff (d f : Three) : StrictBelow d f ↔ d = z ∧ f = e := by
  cases d <;> cases f <;> simp [StrictBelow, mul]

def ConditionA : Prop :=
  ∀ d f, StrictBelow d f → ∃ t, mul t f = t ∧ t ≠ z ∧ mul t d = z

def ConditionB : Prop := ∀ a, ¬ InSquare a → mul a a = z

theorem separation : ConditionA := by
  intro d f h
  obtain ⟨rfl, rfl⟩ := (strict_iff d f).mp h
  refine ⟨e, rfl, ?_, rfl⟩
  intro he
  cases he

theorem outside_square : ¬ InSquare x ∧ mul x x = e ∧ mul x x ≠ z := by
  simp [square_iff, mul]

theorem fails_B : ¬ ConditionB := by
  intro h
  exact outside_square.2.2 (h x outside_square.1)

inductive Ext where
  | one
  | ofS (a : Three)

open Ext

def prod : Ext → Ext → Ext
  | one, v => v
  | u, one => u
  | ofS a, ofS b => ofS (mul a b)

local infixl:70 " ⋆ " => prod

theorem prod_one (u : Ext) : one ⋆ u = u ∧ u ⋆ one = u := by
  cases u <;> exact ⟨rfl, rfl⟩

theorem prod_comm (u v : Ext) : u ⋆ v = v ⋆ u := by
  cases u with
  | one => exact (prod_one v).2.symm
  | ofS a =>
    cases v with
    | one => rfl
    | ofS b => cases a <;> cases b <;> rfl

theorem prod_assoc (u v w : Ext) : (u ⋆ v) ⋆ w = u ⋆ (v ⋆ w) := by
  cases u <;> cases v <;> cases w <;> first | rfl | exact congrArg ofS (mul_assoc _ _ _)

def Admissible (a : Three) (g : Ext) : Prop :=
  (a = z → g = ofS z ∨ g = one) ∧
  ∀ t : Ext, t ⋆ ofS a ≠ ofS z → (t ⋆ ofS a) ⋆ g ≠ ofS z

def Intertwines (a b : Three) (g : Ext) : Prop :=
  ofS a ⋆ g = g ⋆ ofS b

def Arrow (a b : Three) (g : Ext) : Prop :=
  Admissible a g ∧ Intertwines a b g

def CRel (a b : Three) : Prop := ∃ g h, Arrow a b g ∧ Arrow b a h

def StrongC (a b : Three) : Prop :=
  ∃ g h, Arrow a b g ∧ Arrow b a h ∧ (g ⋆ h) ⋆ g = g ∧ (h ⋆ g) ⋆ h = h

def Trace (a b : Three) : Prop :=
  ∃ g h, Intertwines a b g ∧ Intertwines b a h ∧
    g ⋆ h = ofS (omegaPart a) ∧ h ⋆ g = ofS (omegaPart b)

def NaturalRel (a b : Three) : Prop :=
  ∃ g h, Intertwines a b g ∧ Intertwines b a h ∧
    (ofS a ⋆ g) ⋆ h = ofS a ∧ (ofS b ⋆ h) ⋆ g = ofS b

def Primary (a b : Three) : Prop :=
  ∃ g h : Ext, g ⋆ h = ofS a ∧ h ⋆ g = ofS b

inductive PrimaryStar : Three → Three → Prop where
  | refl (a : Three) : PrimaryStar a a
  | step {a b c : Three} (ab : PrimaryStar a b) (bc : Primary b c) : PrimaryStar a c

theorem no_arrow_to_zero {a : Three} (ha : a ≠ z) (g : Ext) : ¬ Arrow a z g := by
  rintro ⟨had, heq⟩
  have hn : ofS a ⋆ g ≠ ofS z := had.2 one (fun h => ha (Ext.ofS.inj h))
  apply hn
  exact Eq.trans heq (by cases g with
    | one => rfl
    | ofS b => exact congrArg ofS (absorbing b).2)

theorem c_support {a b : Three} (h : CRel a b) : omegaPart a = omegaPart b := by
  obtain ⟨g, k, hg, hk⟩ := h
  cases a <;> cases b
  · rfl
  · exact False.elim (no_arrow_to_zero (a := e) (by intro h; cases h) k hk)
  · exact False.elim (no_arrow_to_zero (a := x) (by intro h; cases h) k hk)
  · exact False.elim (no_arrow_to_zero (a := e) (by intro h; cases h) g hg)
  · rfl
  · rfl
  · exact False.elim (no_arrow_to_zero (a := x) (by intro h; cases h) g hg)
  · rfl
  · rfl

theorem support_admissible (a : Three) : Admissible a (ofS (omegaPart a)) := by
  constructor
  · intro h
    subst a
    exact Or.inl rfl
  · intro t
    cases t with
    | one => cases a <;> simp [prod, omegaPart, mul]
    | ofS b => cases a <;> cases b <;> simp [prod, omegaPart, mul]

private theorem support_arrow {a b : Three} (h : omegaPart a = omegaPart b) :
    Arrow a b (ofS (omegaPart a)) := by
  refine ⟨support_admissible a, ?_⟩
  change ofS (mul a (omegaPart a)) = ofS (mul (omegaPart a) b)
  rw [(omega_certificate a).2.2, h, (omega_certificate b).2.1]

theorem strong_iff (a b : Three) : StrongC a b ↔ omegaPart a = omegaPart b := by
  constructor
  · rintro ⟨g, k, hg, hk, _, _⟩
    exact c_support ⟨g, k, hg, hk⟩
  · intro h
    refine ⟨ofS (omegaPart a), ofS (omegaPart b), support_arrow h,
      support_arrow h.symm, ?_, ?_⟩
    all_goals
      rw [h]
      cases b <;> rfl

theorem c_iff (a b : Three) : CRel a b ↔ omegaPart a = omegaPart b := by
  constructor
  · exact c_support
  · intro h
    exact ⟨_, _, support_arrow h, support_arrow h.symm⟩

theorem trace_iff (a b : Three) : Trace a b ↔ omegaPart a = omegaPart b := by
  constructor
  · rintro ⟨g, k, _, _, ha, hb⟩
    exact Ext.ofS.inj (ha.symm.trans ((prod_comm g k).trans hb))
  · intro h
    refine ⟨ofS (omegaPart a), ofS (omegaPart b), (support_arrow h).2,
      (support_arrow h.symm).2, ?_, ?_⟩
    all_goals
      rw [h]
      exact congrArg ofS (omega_certificate b).1

theorem primary_iff (a b : Three) : Primary a b ↔ a = b := by
  constructor
  · rintro ⟨g, k, ha, hb⟩
    exact Ext.ofS.inj (ha.symm.trans ((prod_comm g k).trans hb))
  · rintro rfl
    exact ⟨one, ofS a, rfl, rfl⟩

theorem primaryStar_iff (a b : Three) : PrimaryStar a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | step _ bc ih => exact ih.trans ((primary_iff _ _).mp bc)
  · rintro rfl
    exact .refl a

theorem natural_iff (a b : Three) : NaturalRel a b ↔ a = b := by
  constructor
  · rintro ⟨g, k, hg, _, ha, hb⟩
    apply Ext.ofS.inj
    calc
      ofS a = (ofS a ⋆ g) ⋆ k := ha.symm
      _ = (g ⋆ ofS b) ⋆ k := congrArg (fun u => u ⋆ k) hg
      _ = g ⋆ (ofS b ⋆ k) := prod_assoc _ _ _
      _ = (ofS b ⋆ k) ⋆ g := prod_comm _ _
      _ = ofS b := hb
  · rintro rfl
    exact ⟨one, one, rfl, rfl, rfl, rfl⟩

theorem c_in_trace (a b : Three) (h : CRel a b) : Trace a b :=
  (trace_iff a b).mpr (c_support h)

theorem separation_example :
    ConditionA ∧ ¬ ConditionB ∧ CRel x e ∧ StrongC x e ∧ Trace x e ∧
    ¬ Primary x e ∧ ¬ PrimaryStar x e ∧ ¬ NaturalRel x e := by
  have h : x ≠ e := by intro he; cases he
  exact ⟨separation, fails_B, (c_iff x e).mpr rfl, (strong_iff x e).mpr rfl,
    (trace_iff x e).mpr rfl, fun p => h ((primary_iff x e).mp p),
    fun p => h ((primaryStar_iff x e).mp p), fun p => h ((natural_iff x e).mp p)⟩

theorem distinct_containments :
    (∀ a b, CRel a b → Trace a b) ∧
    ¬ (∀ a b, CRel a b → Primary a b) ∧
    ¬ (∀ a b, CRel a b → PrimaryStar a b) := by
  have h := (c_iff x e).mpr rfl
  exact ⟨c_in_trace, fun hp => separation_example.2.2.2.2.2.1 (hp x e h),
    fun hp => separation_example.2.2.2.2.2.2.1 (hp x e h)⟩


end StrongConj


namespace StrongConj

/-! Problem 6.13. All transformations have the same domain. The unused
positions beyond each prescribed arm are extra one-edge arms at the root.
Thus no identifications between different carriers need to be assumed. -/

def comp {X : Type} (a b : X → X) : X → X := fun v => b (a v)

theorem comp_assoc {X : Type} (a b c : X → X) :
    comp (comp a b) c = comp a (comp b c) := rfl

theorem comp_identity {X : Type} (a : X → X) :
    comp id a = a ∧ comp a id = a := ⟨rfl, rfl⟩

theorem full_regular {X : Type} (a : X → X) :
    ∃ u : X → X, comp (comp a u) a = a := by
  classical
  let u : X → X := fun y =>
    if h : ∃ x, a x = y then Classical.choose h else y
  refine ⟨u, funext ?_⟩
  intro x
  change a (u (a x)) = a x
  have h : ∃ w, a w = a x := ⟨x, rfl⟩
  unfold u
  split
  · rename_i hx
    exact Classical.choose_spec hx
  · contradiction

def Carries {X : Type} (a b g : X → X) : Prop :=
  ∀ v, g (a v) = b (g v)

def StrongO {X : Type} (a b : X → X) : Prop :=
  ∃ g h : X → X, Carries a b g ∧ Carries b a h ∧
    (∀ v, g (h (g v)) = g v) ∧ (∀ v, h (g (h v)) = h v)

theorem strongO_equations {X : Type} (a b : X → X) :
    StrongO a b ↔ ∃ g h : X → X, comp a g = comp g b ∧ comp b h = comp h a ∧
      comp (comp g h) g = g ∧ comp (comp h g) h = h := by
  constructor
  · rintro ⟨g, h, ag, bh, ghg, hgh⟩
    exact ⟨g, h, funext ag, funext bh, funext ghg, funext hgh⟩
  · rintro ⟨g, h, ag, bh, ghg, hgh⟩
    exact ⟨g, h, congrFun ag, congrFun bh, congrFun ghg, congrFun hgh⟩

inductive Vertex where
  | ray (i : Nat)
  | arm (label depth : Nat)

open Vertex

def nextVertex (s : Nat → Nat) : Vertex → Vertex
  | ray i => ray (i + 1)
  | arm _ 0 => ray 0
  | arm n (d+1) => if d + 1 < s n then arm n d else ray 0

def evenLen (n : Nat) : Nat := 2 * n + 2
def allLen (n : Nat) : Nat := n + 2
def oddLen (n : Nat) : Nat := 2 * n + 3

-- On an extra one-edge arm the image is the first vertex of the target arm.
def transfer (s u : Nat → Nat) : Vertex → Vertex
  | ray i => ray i
  | arm n d => arm (u n) (if d < s n then d else 0)

private theorem transfer_carries {s t u : Nat → Nat}
    (bound : ∀ n, s n ≤ t (u n)) :
    Carries (nextVertex s) (nextVertex t) (transfer s u) := by
  intro p
  cases p with
  | ray i => rfl
  | arm n d =>
    cases d with
    | zero => simp [nextVertex, transfer]
    | succ d =>
      by_cases hd : d + 1 < s n
      · have hl : d < s n := by omega
        have hr : d + 1 < t (u n) := Nat.lt_of_lt_of_le hd (bound n)
        simp [nextVertex, transfer, hd, hl, hr]
      · simp [nextVertex, transfer, hd]

private theorem transfer_round {s t u v : Nat → Nat}
    (bound : ∀ n, s n ≤ t (u n)) (back : ∀ n, t n ≤ s (v n))
    (labels : ∀ n, u (v (u n)) = u n) (p : Vertex) :
    transfer s u (transfer t v (transfer s u p)) = transfer s u p := by
  cases p with
  | ray i => rfl
  | arm n d =>
    by_cases hd : d < s n
    · have h1 : d < t (u n) := Nat.lt_of_lt_of_le hd (bound n)
      have h2 : d < s (v (u n)) := Nat.lt_of_lt_of_le h1 (back (u n))
      simp [transfer, hd, h1, h2, labels]
    · simp [transfer, hd, labels]

theorem transfer_pair {s t : Nat → Nat} (u v : Nat → Nat)
    (bound : ∀ n, s n ≤ t (u n)) (back : ∀ n, t n ≤ s (v n))
    (uvu : ∀ n, u (v (u n)) = u n) (vuv : ∀ n, v (u (v n)) = v n) :
    StrongO (nextVertex s) (nextVertex t) :=
  ⟨transfer s u, transfer t v, transfer_carries bound, transfer_carries back,
    transfer_round bound back uvu, transfer_round back bound vuv⟩

theorem even_all : StrongO (nextVertex evenLen) (nextVertex allLen) := by
  apply transfer_pair (fun n => 2 * n) (fun n => (n + 1) / 2)
  all_goals
    intro n
    first | omega | (simp only [evenLen, allLen] <;> omega)

theorem all_odd : StrongO (nextVertex allLen) (nextVertex oddLen) := by
  apply transfer_pair (fun n => n / 2) (fun n => 2 * n + 1)
  all_goals
    intro n
    first | omega | (simp only [allLen, oddLen] <;> omega)

-- Every predecessor of an arm vertex has forced label and depth.
private theorem predecessor {t : Nat → Nat} {p : Vertex} {m j : Nat}
    (h : nextVertex t p = arm m j) :
    p = arm m (j + 1) ∧ j + 1 < t m := by
  cases p with
  | ray i => cases h
  | arm n d =>
    cases d with
    | zero => cases h
    | succ d =>
      change (if d + 1 < t n then arm n d else ray 0) = arm m j at h
      split at h
      · cases h
        exact ⟨rfl, by assumption⟩
      · cases h

private theorem climb {s t : Nat → Nat} {g : Vertex → Vertex} {n m k : Nat}
    (hg : Carries (nextVertex s) (nextVertex t) g)
    (start : g (arm n 0) = arm m k) (d : Nat) (hd : d < s n) :
    g (arm n d) = arm m (k + d) ∧ (0 < d → k + d < t m) := by
  induction d with
  | zero => exact ⟨start, by omega⟩
  | succ d ih =>
    have prev := (ih (by omega)).1
    have eqn : nextVertex t (g (arm n (d + 1))) = arm m (k + d) := by
      rw [← hg (arm n (d + 1))]
      simp [nextVertex, hd, prev]
    have h := predecessor eqn
    exact ⟨h.1, fun _ => h.2⟩

private theorem length_bound {s t : Nat → Nat} {g : Vertex → Vertex} {n m k : Nat}
    (hg : Carries (nextVertex s) (nextVertex t) g)
    (start : g (arm n 0) = arm m k) (long : 2 ≤ s n) : s n ≤ t m := by
  have h := (climb hg start (s n - 1) (by omega)).2 (by omega)
  omega

private theorem root_on_ray {s t : Nat → Nat} {g : Vertex → Vertex}
    (hg : Carries (nextVertex s) (nextVertex t) g)
    (large : ∀ n, n + 2 ≤ s n) : ∃ p, g (ray 0) = ray p := by
  cases he : g (ray 0) with
  | ray p => exact ⟨p, rfl⟩
  | arm m k =>
    have eqn : nextVertex t (g (arm (t m) 0)) = arm m k :=
      (hg (arm (t m) 0)).symm.trans he
    have h := large (t m)
    have bad := length_bound hg (predecessor eqn).1 (by omega)
    omega

private theorem ray_shift {s t : Nat → Nat} {g : Vertex → Vertex} {p : Nat}
    (hg : Carries (nextVertex s) (nextVertex t) g) (root : g (ray 0) = ray p)
    (n : Nat) : g (ray n) = ray (p + n) := by
  induction n with
  | zero => exact root
  | succ n ih =>
    exact (hg (ray n)).trans (congrArg (nextVertex t) ih)

private theorem first_image {s t : Nat → Nat} {g : Vertex → Vertex}
    (hg : Carries (nextVertex s) (nextVertex t) g) (root : g (ray 0) = ray 0)
    (n : Nat) (long : 2 ≤ s n) :
    ∃ m, g (arm n 0) = arm m 0 ∧ s n ≤ t m := by
  have atRoot : nextVertex t (g (arm n 0)) = ray 0 := (hg (arm n 0)).symm.trans root
  cases he : g (arm n 0) with
  | ray i =>
    rw [he] at atRoot
    cases atRoot
  | arm m k =>
    have inside := (climb hg he 1 long).2 (by omega)
    cases k with
    | zero => exact ⟨m, rfl, length_bound hg he long⟩
    | succ k =>
      rw [he] at atRoot
      have valid : k + 1 < t m := by omega
      simp [nextVertex, valid] at atRoot

-- The round trip on the root eliminates both shifts. Its value at the
-- first vertex of one long arm then forces a common length.
theorem common_length {s t : Nat → Nat} (hs : ∀ n, n + 2 ≤ s n)
    (ht : ∀ n, n + 2 ≤ t n) (rel : StrongO (nextVertex s) (nextVertex t))
    (n : Nat) : ∃ m j, s n ≤ t m ∧ t m = s j := by
  obtain ⟨g, h, hg, hh, ghg, _⟩ := rel
  obtain ⟨p, hp⟩ := root_on_ray hg hs
  obtain ⟨q, hq⟩ := root_on_ray hh ht
  have hr := ghg (ray 0)
  rw [hp, ray_shift hh hq p, ray_shift hg hp (q + p)] at hr
  have eqn := Vertex.ray.inj hr
  have p0 : p = 0 := by omega
  have q0 : q = 0 := by omega
  subst p
  subst q
  have sn := hs n
  obtain ⟨m, hm, hnm⟩ := first_image hg hp n (by omega)
  obtain ⟨j, hj, hmj⟩ := first_image hh hq m (by omega)
  have back := ghg (arm n 0)
  rw [hm, hj] at back
  have hjm := length_bound hg back (by omega)
  exact ⟨m, j, hnm, Nat.le_antisymm hmj hjm⟩

theorem not_even_odd : ¬ StrongO (nextVertex evenLen) (nextVertex oddLen) := by
  intro h
  have he : ∀ n, n + 2 ≤ evenLen n := by intro n; unfold evenLen; omega
  have ho : ∀ n, n + 2 ≤ oddLen n := by intro n; unfold oddLen; omega
  obtain ⟨m, j, _, bad⟩ := common_length he ho h 0
  unfold oddLen evenLen at bad
  omega

theorem strongO_not_transitive :
    ¬ (∀ a b c : Vertex → Vertex, StrongO a b → StrongO b c → StrongO a c) := by
  intro trans
  exact not_even_odd (trans _ _ _ even_all all_odd)

end StrongConj



namespace StrongConj

open Vertex

/-! General criterion for the common-carrier family, plus explicit
countability and connectedness checks for the underlying unary systems. -/

def CommonAt (s t : Nat → Nat) (k : Nat) : Prop :=
  (∃ i, s i = k) ∧ (∃ j, t j = k)

def CommonUnbounded (s t : Nat → Nat) : Prop :=
  ∀ n, ∃ k, n ≤ k ∧ CommonAt s t k

private theorem select_common {s t : Nat → Nat} (h : CommonUnbounded s t) :
    ∃ r : Nat → Nat, (∀ n, n ≤ r n) ∧ (∀ n, CommonAt s t (r n)) ∧
      (∀ n, r (r n) = r n) := by
  classical
  let r : Nat → Nat := fun n =>
    if CommonAt s t n then n else Classical.choose (h n)
  have good : ∀ n, n ≤ r n ∧ CommonAt s t (r n) := by
    intro n
    unfold r
    split
    · exact ⟨Nat.le_refl n, by assumption⟩
    · exact Classical.choose_spec (h n)
  refine ⟨r, fun n => (good n).1, fun n => (good n).2, ?_⟩
  intro n
  have hn := (good n).2
  change (if CommonAt s t (r n) then r n else Classical.choose (h (r n))) = r n
  simp [hn]

theorem common_criterion {s t : Nat → Nat} (hs : ∀ n, n + 2 ≤ s n)
    (ht : ∀ n, n + 2 ≤ t n) :
    StrongO (nextVertex s) (nextVertex t) ↔ CommonUnbounded s t := by
  constructor
  · intro rel n
    obtain ⟨m, j, hnm, he⟩ := common_length hs ht rel n
    have hl := hs n
    exact ⟨t m, by omega, ⟨j, he.symm⟩, ⟨m, rfl⟩⟩
  · intro h
    obtain ⟨r, larger, both, idem⟩ := select_common h
    let l := fun n => Classical.choose (both n).1
    let k := fun n => Classical.choose (both n).2
    have hl : ∀ n, s (l n) = r n := fun n => Classical.choose_spec (both n).1
    have hk : ∀ n, t (k n) = r n := fun n => Classical.choose_spec (both n).2
    apply transfer_pair (fun i => k (r (s i))) (fun j => l (r (t j)))
    · intro i
      rw [hk, idem]
      exact larger (s i)
    · intro j
      rw [hl, idem]
      exact larger (t j)
    · intro i
      simp only [hl, hk, idem]
    · intro j
      simp only [hl, hk, idem]

def encode : Vertex → Nat
  | ray n => 2 * n
  | arm n d => 2 * ((n + d) * (n + d) + n) + 1

private theorem square_gap {m n : Nat} (h : m < n) : m * m + m < n * n := by
  have hle : m + 1 ≤ n := h
  have hsq := Nat.mul_le_mul hle hle
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hsq
  omega

theorem encode_injective (p q : Vertex) (h : encode p = encode q) : p = q := by
  cases p with
  | ray n =>
    cases q with
    | ray m =>
      simp only [encode] at h
      exact congrArg ray (by omega)
    | arm m k => simp only [encode] at h; omega
  | arm n d =>
    cases q with
    | ray m => simp only [encode] at h; omega
    | arm m k =>
      simp only [encode] at h
      have he : n + d = m + k := by
        by_cases ha : n + d < m + k
        · have gap := square_gap ha
          omega
        by_cases hb : m + k < n + d
        · have gap := square_gap hb
          omega
        omega
      rw [he] at h
      have nm : n = m := by omega
      have dk : d = k := by omega
      rw [nm, dk]

theorem countably_infinite :
    (∃ f : Vertex → Nat, ∀ p q, f p = f q → p = q) ∧
    (∃ g : Nat → Vertex, ∀ i j, g i = g j → i = j) :=
  ⟨⟨encode, encode_injective⟩, ⟨ray, fun _ _ h => Vertex.ray.inj h⟩⟩

def walk (a : Vertex → Vertex) : Nat → Vertex → Vertex
  | 0, p => p
  | n+1, p => walk a n (a p)

private theorem walk_add (a : Vertex → Vertex) (m n : Nat) (v : Vertex) :
    walk a (m + n) v = walk a m (walk a n v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => exact ih (a v)

private theorem walk_ray (s : Nat → Nat) (n i : Nat) :
    walk (nextVertex s) n (ray i) = ray (i + n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change walk (nextVertex s) n (ray (i + 1)) = ray (i + (n + 1))
    rw [ih]
    exact congrArg ray (by omega)

private theorem reach_ray (s : Nat → Nat) (p : Vertex) :
    ∃ n i, walk (nextVertex s) n p = ray i := by
  cases p with
  | ray i => exact ⟨0, i, rfl⟩
  | arm m d =>
    induction d with
    | zero => exact ⟨1, 0, rfl⟩
    | succ d ih =>
      by_cases hd : d + 1 < s m
      · obtain ⟨n, i, h⟩ := ih
        exact ⟨n + 1, i, by simp [walk, nextVertex, hd, h]⟩
      · exact ⟨1, 0, by simp [walk, nextVertex, hd]⟩

theorem connected (s : Nat → Nat) (p q : Vertex) :
    ∃ m n, walk (nextVertex s) m p = walk (nextVertex s) n q := by
  obtain ⟨a, i, hp⟩ := reach_ray s p
  obtain ⟨b, j, hq⟩ := reach_ray s q
  refine ⟨j + a, i + b, ?_⟩
  rw [walk_add, walk_add (nextVertex s) i b, hp, hq, walk_ray, walk_ray, Nat.add_comm i j]

end StrongConj
