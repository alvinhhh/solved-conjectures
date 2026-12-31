import Init

set_option autoImplicit false

namespace PrimaryInverse

universe u

/-- The ambient monoid is S¹ in the application. Only the inverse identities
used below are required, including the standard product reversal law. -/
class InverseMonoid (M : Type u) [Mul M] where
  unit : M
  inv : M → M
  assoc : ∀ a b c : M, a * b * c = a * (b * c)
  unit_mul : ∀ a : M, unit * a = a
  mul_unit : ∀ a : M, a * unit = a
  regular : ∀ a : M, a * inv a * a = a
  inverse_regular : ∀ a : M, inv a * a * inv a = inv a
  reverse_mul : ∀ a b : M, inv (a * b) = inv b * inv a
  commute : ∀ e f : M, e * e = e → f * f = f → e * f = f * e

/-- Vertices belong to S. The factors of a swap may lie anywhere in M. -/
structure Ideal (M : Type u) [Mul M] where
  mem : M → Prop
  left : ∀ (x : M) {y : M}, mem y → mem (x * y)
  right : ∀ {x : M} (y : M), mem x → mem (x * y)

section Ambient

variable {M : Type u} [Mul M]

inductive Step (S : Ideal M) : M → M → Prop where
  | swap (x y : M) : S.mem (x * y) → S.mem (y * x) → Step S (x * y) (y * x)

/-- Exact lengths, with concatenation as a constructor. -/
inductive Walk (S : Ideal M) : Nat → M → M → Prop where
  | stay {a : M} : S.mem a → Walk S 0 a a
  | single {a b : M} : Step S a b → Walk S 1 a b
  | join {m n : Nat} {a b c : M} :
      Walk S m a b → Walk S n b c → Walk S (m + n) a c

def Closure (S : Ideal M) (a b : M) : Prop := ∃ n : Nat, Walk S (n + 1) a b

variable {S : Ideal M} {a b c e x : M} {m n : Nat}

private theorem step_rev (h : Step S a b) : Step S b a := by
  cases h with
  | swap u v huv hvu => exact .swap v u hvu huv

private theorem walk_rev (h : Walk S n a b) : Walk S n b a := by
  induction h with
  | stay ha => exact .stay ha
  | single hs => exact .single (step_rev hs)
  | @join i j _ _ _ _ _ ih₁ ih₂ =>
    rw [Nat.add_comm i j]
    exact .join ih₂ ih₁

private theorem endpoints (h : Walk S n a b) : S.mem a ∧ S.mem b := by
  induction h with
  | stay ha => exact ⟨ha, ha⟩
  | single hs =>
    cases hs with
    | swap _ _ ha hb => exact ⟨ha, hb⟩
  | join _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2⟩

private theorem swap_right (ha : S.mem a) (z : M) : Walk S 1 (a * z) (z * a) :=
  .single (.swap a z (S.right z ha) (S.left z ha))

variable [I : InverseMonoid M]

def power (a : M) : Nat → M
  | 0 => I.unit
  | k + 1 => power a k * a

def ran (x : M) := x * I.inv x
def dom (x : M) := I.inv x * x

/-- Order on idempotents, used only for support projections. -/
def Below (p q : M) : Prop := p * q = p

def Lag (a b : M) (m : Nat) : Prop :=
  ∃ x y : M, a * x = x * b ∧ b * y = y * a ∧
    x * y = power a m ∧ y * x = power b m

def Shift (a b : M) : Prop := ∃ n : Nat, Lag a b (n + 1)

def H (a b : M) (m : Nat) (x : M) : Prop :=
  a * x = x * b ∧ Below (ran (power a m)) (ran x) ∧
    Below (dom (power b m)) (dom x)

def Certificate (a b : M) : Prop := ∃ (n : Nat) (x : M), H a b (n + 1) x

private theorem power_one (a : M) : power a 1 = a := I.unit_mul a

private theorem power_front (a : M) (k : Nat) :
    power a (k + 1) = a * power a k := by
  induction k with
  | zero => exact (power_one a).trans (I.mul_unit a).symm
  | succ k ih =>
    change power a (k + 1) * a = a * (power a k * a)
    rw [ih, I.assoc]

private theorem power_add (a : M) (i j : Nat) :
    power a (i + j) = power a i * power a j := by
  induction j with
  | zero => exact (I.mul_unit _).symm
  | succ j ih =>
    change power a (i + j) * a = power a i * (power a j * a)
    rw [ih, I.assoc]

private theorem slide (h : a * x = x * b) (k : Nat) :
    power a k * x = x * power b k := by
  induction k with
  | zero =>
    change I.unit * x = x * I.unit
    rw [I.unit_mul, I.mul_unit]
  | succ k ih =>
    change power a k * a * x = x * (power b k * b)
    rw [I.assoc, h, ← I.assoc, ih, I.assoc]

private theorem pair_product {y u v : M} (h : a * x = x * b)
    (hxy : x * y = power a m) (huv : u * v = power b n) :
    (x * u) * (v * y) = power a (n + m) := by
  rw [I.assoc, ← I.assoc u, huv, ← I.assoc, ← slide h n,
    I.assoc, hxy, power_add]

private theorem chain {y : M} (h : a * x = x * b) (k : b * y = y * c) :
    a * (x * y) = (x * y) * c := by
  rw [← I.assoc, h, I.assoc, k, I.assoc]

theorem lag_compose (h : Lag a b m) (k : Lag b c n) : Lag a c (m + n) := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  obtain ⟨s, t, hs, ht, hst, hts⟩ := k
  refine ⟨u * s, t * v, chain hu hs, chain ht hv, ?_, pair_product ht hts hvu⟩
  rw [Nat.add_comm]
  exact pair_product hu huv hst

private theorem step_lag (h : Step S a b) : Lag a b 1 := by
  cases h with
  | swap u v _ _ =>
    exact ⟨u, v, I.assoc u v u, I.assoc v u v, (power_one _).symm, (power_one _).symm⟩

theorem walk_lag (h : Walk S n a b) : Lag a b n := by
  induction h with
  | @stay z _ =>
    have hz : z * I.unit = I.unit * z := (I.mul_unit z).trans (I.unit_mul z).symm
    exact ⟨I.unit, I.unit, hz, hz, I.unit_mul _, I.unit_mul _⟩
  | single hs => exact step_lag hs
  | join _ _ ih₁ ih₂ => exact lag_compose ih₁ ih₂

private theorem ran_idem (z : M) : ran z * ran z = ran z := by
  unfold ran
  rw [← I.assoc, I.regular]

private theorem dom_idem (z : M) : dom z * dom z = dom z := by
  unfold dom
  rw [← I.assoc, I.inverse_regular]

private theorem ran_fixes (z : M) : ran z * z = z := I.regular z

private theorem dom_fixes (z : M) : z * dom z = z := by
  unfold dom
  rw [← I.assoc, I.regular]

private theorem ran_below {p q : M} (h : ran q * p = p) : Below (ran p) (ran q) := by
  unfold Below
  rw [I.commute _ _ (ran_idem p) (ran_idem q)]
  exact (I.assoc (ran q) p (I.inv p)).symm.trans (congrArg (· * I.inv p) h)

private theorem dom_below {p q : M} (h : p * dom q = p) : Below (dom p) (dom q) := by
  exact (I.assoc (I.inv p) p (dom q)).trans (congrArg (I.inv p * ·) h)

private theorem ran_le_mul (u v : M) : Below (ran (u * v)) (ran u) := by
  apply ran_below
  rw [← I.assoc, ran_fixes]

private theorem dom_le_mul (u v : M) : Below (dom (u * v)) (dom v) := by
  apply dom_below
  rw [I.assoc, dom_fixes]

theorem lag_support (h : Lag a b m) : ∃ x : M, H a b m x := by
  obtain ⟨u, v, hu, _, huv, hvu⟩ := h
  refine ⟨u, hu, ?_, ?_⟩
  · rw [← huv]
    exact ran_le_mul u v
  · rw [← hvu]
    exact dom_le_mul v u

private theorem cover_ran {p : M} (he : e * e = e) (h : Below (ran p) e) :
    e * p = p := by
  have hh : e * ran p = ran p := (I.commute _ _ he (ran_idem p)).trans h
  calc
    e * p = e * (ran p * p) := congrArg (e * ·) (ran_fixes p).symm
    _ = p := by rw [← I.assoc, hh, ran_fixes]

private theorem cover_dom {p : M} (h : Below (dom p) e) : p * e = p := by
  calc
    p * e = p * dom p * e := congrArg (· * e) (dom_fixes p).symm
    _ = p := by rw [I.assoc, show dom p * e = dom p from h, dom_fixes]

private def pull (a e : M) := I.inv a * e * a
private def push (a e : M) := a * e * I.inv a

private theorem move_left (a : M) (he : e * e = e) : e * a = a * pull a e := by
  calc
    e * a = e * (ran a * a) := congrArg (e * ·) (ran_fixes a).symm
    _ = ran a * e * a := by rw [← I.assoc, I.commute _ _ he (ran_idem a)]
    _ = a * pull a e := by unfold ran pull; simp only [I.assoc]

private theorem move_right (a : M) (he : e * e = e) : a * e = push a e * a := by
  calc
    a * e = a * dom a * e := congrArg (· * e) (dom_fixes a).symm
    _ = a * (e * dom a) := by rw [I.assoc, I.commute _ _ (dom_idem a) he]
    _ = push a e * a := by unfold dom push; simp only [I.assoc]

private theorem pull_idem (a : M) (he : e * e = e) :
    pull a e * pull a e = pull a e := by
  change (I.inv a * e * a) * pull a e = I.inv a * e * a
  rw [I.assoc, ← move_left a he, ← I.assoc, I.assoc (I.inv a) e e, he]

private theorem push_idem (a : M) (he : e * e = e) :
    push a e * push a e = push a e := by
  change push a e * (a * e * I.inv a) = a * e * I.inv a
  rw [← I.assoc, ← I.assoc, ← move_right a he, I.assoc a e e, he]

private theorem pull_next (a e : M) (k : Nat) :
    pull a (pull (power a k) e) = pull (power a (k + 1)) e := by
  change pull a (pull (power a k) e) = pull (power a k * a) e
  unfold pull
  rw [I.reverse_mul]
  simp only [I.assoc]

private theorem push_next (a e : M) (k : Nat) :
    push a (push (power a k) e) = push (power a (k + 1)) e := by
  rw [power_front]
  unfold push
  rw [I.reverse_mul]
  simp only [I.assoc]

private theorem pull_walk (ha : S.mem a) (he : e * e = e) (k : Nat) :
    Walk S k (e * a) (a * pull (power a (k + 1)) e) := by
  induction k with
  | zero =>
    rw [power_one, ← move_left a he]
    exact .stay (S.left e ha)
  | succ k ih =>
    have t := Walk.join ih (swap_right ha (pull (power a (k + 1)) e))
    rw [move_left a (pull_idem (power a (k + 1)) he), pull_next] at t
    exact t

private theorem push_walk (ha : S.mem a) (he : e * e = e) (k : Nat) :
    Walk S k (a * e) (push (power a (k + 1)) e * a) := by
  induction k with
  | zero =>
    rw [power_one, ← move_right a he]
    exact .stay (S.right e ha)
  | succ k ih =>
    have t := Walk.join ih (walk_rev (swap_right ha (push (power a (k + 1)) e)))
    rw [move_right a (push_idem (power a (k + 1)) he), push_next] at t
    exact t

theorem trim_range (ha : S.mem a) (he : e * e = e)
    (h : Below (ran (power a (n + 1))) e) : Walk S (n + n) a (e * a) := by
  have t := pull_walk ha he n
  have u := pull_walk ha (I.unit_mul I.unit) n
  unfold pull at t u
  rw [I.assoc (I.inv _) e, cover_ran he h] at t
  rw [I.unit_mul, I.mul_unit] at u
  exact .join u (walk_rev t)

theorem trim_domain (ha : S.mem a) (he : e * e = e)
    (h : Below (dom (power a (n + 1))) e) : Walk S (n + n) a (a * e) := by
  have t := push_walk ha he n
  have u := push_walk ha (I.unit_mul I.unit) n
  unfold push at t u
  rw [cover_dom h] at t
  rw [I.mul_unit a, I.mul_unit (power a (n + 1))] at u
  exact .join u (walk_rev t)

/-- The central swap works before imposing any support bounds. -/
theorem bridge_step (ha : S.mem a) (hb : S.mem b) (hx : a * x = x * b) :
    Step S (ran x * a) (dom x * b) := by
  have l : x * (I.inv x * a) = ran x * a := (I.assoc _ _ _).symm
  have r : I.inv x * a * x = dom x * b := by
    unfold dom
    rw [I.assoc, hx, I.assoc]
  rw [← l, ← r]
  exact .swap x (I.inv x * a) (S.left x (S.left (I.inv x) ha))
    (by rw [r]; exact S.left (dom x) hb)

/-- With stationary swaps retained, the construction uses exactly 4m−2 swaps. -/
theorem certificate_walk (ha : S.mem a) (hb : S.mem b) (h : H a b (n + 1) x) :
    Walk S (4 * (n + 1) - 2) a b := by
  have l := trim_range ha (ran_idem x) h.2.1
  have r := trim_domain hb (dom_idem x) h.2.2
  have t := Walk.join l (.single (bridge_step ha hb h.1))
  have u := Walk.join r (swap_right hb (dom x))
  rw [show 4 * (n + 1) - 2 = (n + n + 1) + (n + n + 1) by omega]
  exact .join t (walk_rev u)

private theorem close_support (ha : S.mem a) (hb : S.mem b) (h : H a b (n + 1) x) :
    Closure S a b := by
  have w := certificate_walk ha hb h
  rw [show 4 * (n + 1) - 2 = (4 * n + 1) + 1 by omega] at w
  exact ⟨4 * n + 1, w⟩

theorem closure_iff_shift (ha : S.mem a) (hb : S.mem b) :
    Closure S a b ↔ Shift a b := by
  constructor
  · rintro ⟨k, w⟩
    exact ⟨k, walk_lag w⟩
  · rintro ⟨_, lag⟩
    obtain ⟨_, h⟩ := lag_support lag
    exact close_support ha hb h

theorem closure_iff_certificate (ha : S.mem a) (hb : S.mem b) :
    Closure S a b ↔ Certificate a b := by
  constructor
  · rintro ⟨k, w⟩
    exact ⟨k, lag_support (walk_lag w)⟩
  · rintro ⟨_, _, h⟩
    exact close_support ha hb h

/-- Removing a possible adjoined identity from both witnesses costs two
units of lag, even if the original lag is zero. -/
theorem lag_inside (ha : S.mem a) (hb : S.mem b) (h : Lag a b m) :
    ∃ u v : M, S.mem u ∧ S.mem v ∧ a * u = u * b ∧ b * v = v * a ∧
      u * v = power a (m + 2) ∧ v * u = power b (m + 2) := by
  obtain ⟨u, v, hu, hv, huv, hvu⟩ := h
  refine ⟨a * u, b * v, S.right u ha, S.right v hb, ?_, ?_, ?_, ?_⟩
  · exact chain (show a * a = a * a from rfl) hu
  · exact chain (show b * b = b * b from rfl) hv
  · rw [I.assoc, ← I.assoc u, ← hu, I.assoc a u v, huv,
      ← power_front, ← power_front]
  · rw [I.assoc, ← I.assoc v, ← hv, I.assoc b v u, hvu,
      ← power_front, ← power_front]

theorem support_succ (h : H a b m x) : H a b (m + 1) x := by
  refine ⟨h.1, ran_below ?_, dom_below ?_⟩
  · change ran x * (power a m * a) = power a m * a
    rw [← I.assoc, cover_ran (ran_idem x) h.2.1]
  · rw [power_front, I.assoc, cover_dom h.2.2]

/-- Membership of (u,v) in the joint restriction image K_(f,e). -/
def Joint (f e u v : M) : Prop := ∃ z : M, f * z = u ∧ z * e = v

def Completable (a b x : M) : Prop :=
  Joint (dom x) (ran x) (I.inv x * a) (b * I.inv x)

theorem step_iff_completion (ha : S.mem a) (hb : S.mem b) :
    Step S a b ↔ ∃ x : M, H a b 1 x ∧ Completable a b x := by
  constructor
  · intro hs
    cases hs with
    | swap u v _ _ =>
      refine ⟨u, ⟨I.assoc u v u, ?_, ?_⟩, v, I.assoc (I.inv u) u v,
        (I.assoc v u (I.inv u)).symm⟩
      · rw [power_one]
        exact ran_le_mul u v
      · rw [power_one]
        exact dom_le_mul v u
  · rintro ⟨u, hu, z, hz, zh⟩
    have ra := cover_ran (ran_idem u) hu.2.1
    have db := cover_dom hu.2.2
    rw [power_one] at ra db
    have l : u * z = a := by
      calc
        u * z = u * dom u * z := congrArg (· * z) (dom_fixes u).symm
        _ = u * (I.inv u * a) := by rw [I.assoc, hz]
        _ = a := (I.assoc _ _ _).symm.trans ra
    have r : z * u = b := by
      calc
        z * u = z * (ran u * u) := congrArg (z * ·) (ran_fixes u).symm
        _ = (b * I.inv u) * u := by rw [← I.assoc, zh]
        _ = b := (I.assoc _ _ _).trans db
    rw [← l, ← r]
    exact .swap u z (by rw [l]; exact ha) (by rw [r]; exact hb)

def PowerTest (S : Ideal M) : Prop :=
  ∀ a b : M, S.mem a → S.mem b → Certificate a b → ∃ x : M, H a b 1 x

def RestrictionTest (S : Ideal M) : Prop :=
  ∀ a b : M, S.mem a → S.mem b → (∃ x : M, H a b 1 x) →
    ∃ x : M, H a b 1 x ∧ Completable a b x

def Transitive (S : Ideal M) : Prop :=
  ∀ a b c : M, Step S a b → Step S b c → Step S a c

include I in
private theorem collapse (ht : Transitive S) (h : Walk S n a b) : Step S a b := by
  induction h with
  | @stay z hz =>
    have t := Step.swap (S := S) z I.unit
      (by rw [I.mul_unit]; exact hz) (by rw [I.unit_mul]; exact hz)
    rw [I.mul_unit, I.unit_mul] at t
    exact t
  | single hs => exact hs
  | join _ _ ih₁ ih₂ => exact ht _ _ _ ih₁ ih₂

theorem transitive_iff_tests :
    Transitive S ↔ PowerTest S ∧ RestrictionTest S := by
  constructor
  · intro ht
    have complete : ∀ p q : M, S.mem p → S.mem q → Certificate p q →
        ∃ u : M, H p q 1 u ∧ Completable p q u := by
      intro p q hp hq cert
      obtain ⟨_, w⟩ := (closure_iff_certificate hp hq).mpr cert
      exact (step_iff_completion hp hq).mp (collapse ht w)
    constructor
    · intro p q hp hq cert
      obtain ⟨u, hu, _⟩ := complete p q hp hq cert
      exact ⟨u, hu⟩
    · intro p q hp hq h
      exact complete p q hp hq ⟨0, h⟩
  · rintro ⟨powTest, resTest⟩ p q r hpq hqr
    have w := Walk.join (Walk.single hpq) (Walk.single hqr)
    obtain ⟨hp, hr⟩ := endpoints w
    have cert := (closure_iff_certificate hp hr).mp ⟨1, w⟩
    exact (step_iff_completion hp hr).mpr (resTest p r hp hr (powTest p r hp hr cert))

/-- Natural order on arbitrary elements, in right restriction form. -/
def Restricts (p q : M) : Prop := ∃ e : M, e * e = e ∧ p = q * e

def IsJoin (u v z : M) : Prop :=
  Restricts u z ∧ Restricts v z ∧
    ∀ w : M, Restricts u w → Restricts v w → Restricts z w

def Compatible (u v : M) : Prop :=
  (I.inv u * v) * (I.inv u * v) = I.inv u * v ∧
    (u * I.inv v) * (u * I.inv v) = u * I.inv v

/-- Both left and right multiplication preserve the specified join. -/
def DistributiveJoins (M : Type u) [Mul M] [InverseMonoid M] : Prop :=
  ∀ u v : M, Compatible u v → ∃ z : M, IsJoin u v z ∧
    ∀ t : M, IsJoin (t * u) (t * v) (t * z) ∧ IsJoin (u * t) (v * t) (z * t)

private theorem restrict_refl (p : M) : Restricts p p :=
  ⟨I.unit, I.unit_mul _, (I.mul_unit p).symm⟩

private theorem restrict_antisymm {p q : M} (h : Restricts p q) (k : Restricts q p) :
    p = q := by
  obtain ⟨e, he, hp⟩ := h
  obtain ⟨f, hf, hq⟩ := k
  have t : p = p * (f * e) := by
    calc
      p = q * e := hp
      _ = p * (f * e) := by rw [hq, I.assoc]
  calc
    p = p * (f * e) := t
    _ = p * (f * (e * f)) := by rw [I.commute e f he hf, ← I.assoc f f e, hf]
    _ = p * f := by rw [← I.assoc f e f, ← I.assoc p, ← t]
    _ = q := hq.symm

private theorem idem_mul {p q : M} (hp : p * p = p) (hq : q * q = q) :
    p * q * (p * q) = p * q := by
  rw [← I.assoc, I.assoc p q p, I.commute q p hq hp, ← I.assoc p p q, hp, I.assoc, hq]

private theorem inv_fixes_right {p f : M} (hf : f * f = f) (h : f * p = p) :
    I.inv p * f = I.inv p := by
  have t : ran p * f = ran p := by
    rw [I.commute _ _ (ran_idem p) hf]
    unfold ran
    rw [← I.assoc, h]
  have k : I.inv p * ran p = I.inv p := by
    unfold ran
    rw [← I.assoc, I.inverse_regular]
  calc
    I.inv p * f = I.inv p * ran p * f := congrArg (· * f) k.symm
    _ = I.inv p := by rw [I.assoc, t, k]

private theorem inv_fixes_left {p : M} (he : e * e = e) (h : p * e = p) :
    e * I.inv p = I.inv p := by
  have t : e * dom p = dom p := by
    rw [I.commute _ _ he (dom_idem p)]
    unfold dom
    rw [I.assoc, h]
  have k : dom p * I.inv p = I.inv p := I.inverse_regular p
  calc
    e * I.inv p = e * (dom p * I.inv p) := congrArg (e * ·) k.symm
    _ = I.inv p := by rw [← I.assoc, t, k]

private theorem compatible_restrictions {f u v : M} (hf : f * f = f) (he : e * e = e)
    (hu : f * u = u) (hv : v * e = v) (h : u * e = f * v) : Compatible u v := by
  have l : I.inv u * v = dom u * e := by
    unfold dom
    rw [I.assoc, h, ← I.assoc, inv_fixes_right hf hu]
  have r : u * I.inv v = f * ran v := by
    unfold ran
    rw [← I.assoc, ← h, I.assoc, inv_fixes_left he hv]
  unfold Compatible
  rw [l, r]
  exact ⟨idem_mul (dom_idem u) he, idem_mul hf (ran_idem v)⟩

private theorem joint_of_joins (joins : DistributiveJoins M) {f u v : M}
    (hf : f * f = f) (he : e * e = e)
    (hu : f * u = u) (hv : v * e = v) (h : u * e = f * v) : Joint f e u v := by
  obtain ⟨z, _, dist⟩ := joins u v (compatible_restrictions hf he hu hv h)
  have l := (dist f).1
  have r := (dist e).2
  rw [hu, ← h] at l
  rw [hv, h] at r
  refine ⟨z, ?_, ?_⟩
  · exact restrict_antisymm (l.2.2 u (restrict_refl u) ⟨e, he, rfl⟩) l.1
  · have t : Restricts (f * v) v := ⟨pull v f, pull_idem v hf, move_left v hf⟩
    exact restrict_antisymm (r.2.2 v t (restrict_refl v)) r.2.1

/-- For the join argument the intertwining equation alone suffices. -/
theorem completable_of_joins (joins : DistributiveJoins M) (h : a * x = x * b) :
    Completable a b x := by
  unfold Completable
  apply joint_of_joins joins (dom_idem x) (ran_idem x)
  · unfold dom
    rw [← I.assoc, I.inverse_regular]
  · unfold ran
    rw [I.assoc, ← I.assoc (I.inv x), I.inverse_regular]
  · unfold ran dom
    rw [← I.assoc, I.assoc (I.inv x) a x, h]
    simp only [I.assoc]

theorem restriction_test_of_joins (joins : DistributiveJoins M) : RestrictionTest S := by
  rintro _ _ _ _ ⟨u, hu⟩
  exact ⟨u, hu, completable_of_joins joins hu.1⟩

end Ambient

/-- Equational presentation without assuming an identity. -/
class InverseSemigroup (T : Type u) [Mul T] where
  inv : T → T
  assoc : ∀ a b c : T, a * b * c = a * (b * c)
  regular : ∀ a : T, a * inv a * a = a
  inverse_regular : ∀ a : T, inv a * a * inv a = inv a
  reverse_mul : ∀ a b : T, inv (a * b) = inv b * inv a
  commute : ∀ e f : T, e * e = e → f * f = f → e * f = f * e

inductive Adjoin (T : Type u) where
  | one
  | elt (x : T)

namespace Adjoin

variable {T : Type u} [Mul T]

instance mulAdjoin : Mul (Adjoin T) where
  mul
    | .one, y => y
    | .elt x, .one => .elt x
    | .elt x, .elt y => .elt (x * y)

def original (T : Type u) [Mul T] : Ideal (Adjoin T) where
  mem x := ∃ t : T, x = elt t
  left := by
    rintro x _ ⟨y, rfl⟩
    cases x with
    | one => exact ⟨y, rfl⟩
    | elt z => exact ⟨z * y, rfl⟩
  right := by
    rintro _ y ⟨x, rfl⟩
    cases y with
    | one => exact ⟨x, rfl⟩
    | elt z => exact ⟨x * z, rfl⟩

variable [J : InverseSemigroup T]

instance inverseAdjoin : InverseMonoid (Adjoin T) where
  unit := one
  inv
    | .one => .one
    | .elt x => .elt (J.inv x)
  assoc := by
    intro x y z
    cases x with
    | one => rfl
    | elt a =>
      cases y with
      | one => rfl
      | elt b =>
        cases z with
        | one => rfl
        | elt c => exact congrArg elt (J.assoc a b c)
  unit_mul := by intro x; rfl
  mul_unit := by intro x; cases x <;> rfl
  regular := by
    intro x
    cases x with
    | one => rfl
    | elt a => exact congrArg elt (J.regular a)
  inverse_regular := by
    intro x
    cases x with
    | one => rfl
    | elt a => exact congrArg elt (J.inverse_regular a)
  reverse_mul := by
    intro x y
    cases x with
    | one => cases y <;> rfl
    | elt a =>
      cases y with
      | one => rfl
      | elt b => exact congrArg elt (J.reverse_mul a b)
  commute := by
    intro x y
    cases x with
    | one => intro _ _; cases y <;> rfl
    | elt a =>
      cases y with
      | one => intro _ _; rfl
      | elt b =>
        intro hx hy
        have ha : a * a = a := Adjoin.elt.inj hx
        have hb : b * b = b := Adjoin.elt.inj hy
        exact congrArg elt (J.commute a b ha hb)

/-- Specialization to the original vertices after adjoining a fresh unit. -/
theorem primary_closure (a b : T) :
    (Closure (original T) (elt a) (elt b) ↔ Shift (elt a) (elt b)) ∧
    (Closure (original T) (elt a) (elt b) ↔ Certificate (elt a) (elt b)) := by
  have ha : (original T).mem (elt a) := ⟨a, rfl⟩
  have hb : (original T).mem (elt b) := ⟨b, rfl⟩
  exact ⟨closure_iff_shift ha hb, closure_iff_certificate ha hb⟩

end Adjoin

end PrimaryInverse

namespace PrimaryInverse

universe u

variable {M : Type u} [Mul M] [I : InverseMonoid M]
variable {S : Ideal M} {a b c x y : M} {m n : Nat}

private theorem range_idempotent (p : M) : ran p * ran p = ran p := by
  unfold ran
  rw [← I.assoc, I.regular]

private theorem range_factor (p x : M) :
    Below (ran p) (ran x) ↔ ∃ v : M, p = x * v := by
  unfold Below
  rw [I.commute _ _ (range_idempotent p) (range_idempotent x)]
  constructor
  · intro h
    refine ⟨I.inv x * p, ?_⟩
    calc
      p = ran p * p := (I.regular p).symm
      _ = ran x * ran p * p := congrArg (· * p) h.symm
      _ = ran x * p := by rw [I.assoc, show ran p * p = p from I.regular p]
      _ = x * (I.inv x * p) := I.assoc x (I.inv x) p
  · rintro ⟨v, rfl⟩
    have h : ran x * (x * v) = x * v := by
      rw [← I.assoc, show ran x * x = x from I.regular x]
    exact (I.assoc (ran x) (x * v) (I.inv (x * v))).symm.trans
      (congrArg (· * I.inv (x * v)) h)

private theorem domain_factor (p x : M) :
    Below (dom p) (dom x) ↔ ∃ w : M, p = w * x := by
  have fixDom (q : M) : q * dom q = q :=
    (I.assoc q (I.inv q) q).symm.trans (I.regular q)
  unfold Below
  constructor
  · intro h
    refine ⟨p * I.inv x, ?_⟩
    calc
      p = p * dom p := (fixDom p).symm
      _ = p * (dom p * dom x) := congrArg (p * ·) h.symm
      _ = p * dom x := by rw [← I.assoc, fixDom p]
      _ = p * I.inv x * x := (I.assoc p (I.inv x) x).symm
  · rintro ⟨w, rfl⟩
    have h : w * x * dom x = w * x := by rw [I.assoc, fixDom x]
    exact (I.assoc (I.inv (w * x)) (w * x) (dom x)).trans
      (congrArg (I.inv (w * x) * ·) h)

private theorem split_power (p : M) (i j : Nat) :
    power p (i + j) = power p i * power p j := by
  induction j with
  | zero => exact (I.mul_unit _).symm
  | succ j ih =>
    change power p (i + j) * p = power p i * (power p j * p)
    rw [ih, I.assoc]

private theorem intertwine_power (h : a * x = x * b) (i : Nat) :
    power a i * x = x * power b i := by
  induction i with
  | zero =>
    change I.unit * x = x * I.unit
    rw [I.unit_mul, I.mul_unit]
  | succ i ih =>
    change power a i * a * x = x * (power b i * b)
    rw [I.assoc, h, ← I.assoc, ih, I.assoc]

/-- In path order the product of two intertwiners adds their support indices. -/
theorem h_compose (h : H a b m x) (k : H b c n y) : H a c (m + n) (x * y) := by
  obtain ⟨v, hv⟩ := (range_factor _ _).mp h.2.1
  obtain ⟨w, hw⟩ := (domain_factor _ _).mp h.2.2
  obtain ⟨t, ht⟩ := (range_factor _ _).mp k.2.1
  obtain ⟨z, hz⟩ := (domain_factor _ _).mp k.2.2
  refine ⟨?_, (range_factor _ _).mpr ⟨t * v, ?_⟩, (domain_factor _ _).mpr ⟨z * w, ?_⟩⟩
  · rw [← I.assoc, h.1, I.assoc, k.1, I.assoc]
  · calc
      power a (m + n) = power a n * power a m := by rw [Nat.add_comm m n, split_power]
      _ = power a n * (x * v) := congrArg (power a n * ·) hv
      _ = x * power b n * v := by rw [← I.assoc, intertwine_power h.1 n]
      _ = (x * y) * (t * v) := by rw [ht, ← I.assoc x y t, I.assoc (x * y) t v]
  · calc
      power c (m + n) = power c n * power c m := by rw [Nat.add_comm m n, split_power]
      _ = (z * y) * power c m := congrArg (· * power c m) hz
      _ = z * (power b m * y) := by rw [I.assoc z y, intertwine_power k.1 m]
      _ = (z * w) * (x * y) := by rw [hw, I.assoc w x y, I.assoc z w]

/-- The witness at index one may differ from the witness at index two. -/
def SquareTest (S : Ideal M) : Prop :=
  ∀ a b : M, S.mem a → S.mem b → (∃ x : M, H a b 2 x) → ∃ x : M, H a b 1 x

private theorem walk_first (sq : SquareTest S) (w : Walk S n a b) :
    S.mem a ∧ S.mem b ∧ ∃ x : M, H a b 1 x := by
  induction w with
  | stay ha =>
    obtain ⟨u, hu⟩ := lag_support (walk_lag (Walk.stay (S := S) ha))
    exact ⟨ha, ha, u, support_succ hu⟩
  | single hs =>
    have hfirst := lag_support (walk_lag (Walk.single hs))
    cases hs with
    | swap _ _ ha hb => exact ⟨ha, hb, hfirst⟩
  | join _ _ ihLeft ihRight =>
    obtain ⟨ha, _, u, hu⟩ := ihLeft
    obtain ⟨_, hc, v, hv⟩ := ihRight
    exact ⟨ha, hc, sq _ _ ha hc ⟨u * v, h_compose hu hv⟩⟩

/-- Reducing every positive index to one requires only the square test. -/
theorem power_test_iff_square_test : PowerTest S ↔ SquareTest S := by
  constructor
  · intro test p q hp hq h
    exact test p q hp hq ⟨1, h⟩
  · intro sq p q hp hq cert
    obtain ⟨_, w⟩ := (closure_iff_certificate hp hq).mpr cert
    exact (walk_first sq w).2.2

/-- The restriction condition is still imposed at index one. -/
theorem transitive_iff_square_tests :
    Transitive S ↔ SquareTest S ∧ RestrictionTest S := by
  constructor
  · intro ht
    obtain ⟨powerTest, resTest⟩ := transitive_iff_tests.mp ht
    exact ⟨power_test_iff_square_test.mp powerTest, resTest⟩
  · rintro ⟨sq, resTest⟩
    exact transitive_iff_tests.mpr ⟨power_test_iff_square_test.mpr sq, resTest⟩

end PrimaryInverse
