import Init

/-! Natural conjugacy for rectangular diagrams, conditional on the diagram laws below.
Composition is in stacking order. Take the scalar identically zero when loops are erased. -/

namespace PlanarCore

universe u

structure Calculus where
  Hom : Nat → Nat → Type u
  unit : (n : Nat) → Hom n n
  mul : {i j k : Nat} → Hom i j → Hom j k → Hom i k
  assoc : ∀ {i j k l} (a : Hom i j) (b : Hom j k) (c : Hom k l),
    mul (mul a b) c = mul a (mul b c)
  unit_mul : ∀ {i j} (a : Hom i j), mul (unit i) a = a
  mul_unit : ∀ {i j} (a : Hom i j), mul a (unit j) = a
  rank : {i j : Nat} → Hom i j → Nat
  top : ∀ {i j} (a : Hom i j), rank a ≤ i
  bot : ∀ {i j} (a : Hom i j), rank a ≤ j
  rank_left : ∀ {i j k} (a : Hom i j) (b : Hom j k), rank (mul a b) ≤ rank a
  rank_right : ∀ {i j k} (a : Hom i j) (b : Hom j k), rank (mul a b) ≤ rank b
  scalar : {i j : Nat} → Hom i j → Nat
  accumulate : ∀ {i j k} (a : Hom i j) (b : Hom j k),
    scalar a + scalar b ≤ scalar (mul a b)
  rigid : ∀ {i} (a : Hom i i), rank a = i → scalar a = 0 → a = unit i
  /-- Cutting through strings in order, including the case of no through strings. -/
  cut : ∀ {i} (a : Hom i i), scalar a = 0 →
    ∃ (b : Hom i (rank a)) (c : Hom (rank a) i), mul b c = a
  /-- Finiteness of the diagrams with zero stored scalar in each degree. -/
  repeat_zero : ∀ {i} (s : Nat → Hom i i), (∀ k, scalar (s k) = 0) →
    ∃ k l : Nat, k < l ∧ s k = s l

namespace Calculus

variable (C : Calculus.{u})
local infixr:70 " ⋆ₚ " => C.mul
variable {n p q : Nat}

structure Link (x : C.Hom q q) (y : C.Hom p p) (g : C.Hom q p) (h : C.Hom p q) : Prop where
  forward : x ⋆ₚ g = g ⋆ₚ y
  reverse : y ⋆ₚ h = h ⋆ₚ x
  to_y : h ⋆ₚ x ⋆ₚ g = y
  to_x : g ⋆ₚ y ⋆ₚ h = x

def Natural (x y : C.Hom n n) : Prop := ∃ g h, C.Link x y g h

def Reduces (x : C.Hom n n) (z : C.Hom q q) : Prop :=
  ∃ (a : C.Hom n q) (b : C.Hom q n), b ⋆ₚ a = C.unit q ∧ x = a ⋆ₚ z ⋆ₚ b

def Terminal (z : C.Hom q q) : Prop :=
  ∀ {r : Nat} (w : C.Hom r r), C.Reduces z w → q ≤ r

theorem cancel_return {a : C.Hom n q} {b : C.Hom q n} (ba : b ⋆ₚ a = C.unit q)
    (c : C.Hom q p) : b ⋆ₚ a ⋆ₚ c = c := by
  rw [← C.assoc, ba, C.unit_mul]

theorem reduce_twice {x : C.Hom n n} {z : C.Hom q q} {w : C.Hom p p}
    (hx : C.Reduces x z) (hz : C.Reduces z w) : C.Reduces x w := by
  obtain ⟨a, b, ba, xa⟩ := hx
  obtain ⟨d, e, ed, zd⟩ := hz
  refine ⟨a ⋆ₚ d, e ⋆ₚ b, ?_, ?_⟩
  · simp only [C.assoc, C.cancel_return ba, ed]
  · simp only [xa, zd, C.assoc]

theorem terminal_of_minimal {x : C.Hom n n} {z : C.Hom q q} (hx : C.Reduces x z)
    (hmin : ∀ {r : Nat} (w : C.Hom r r), C.Reduces x w → q ≤ r) : C.Terminal z :=
  fun {_} w hw => hmin w (C.reduce_twice hx hw)

theorem scalar_fix {f z : C.Hom q q} (h : f ⋆ₚ z = z) : C.scalar f = 0 := by
  have hle := C.accumulate f z
  rw [h] at hle
  have hzero : C.scalar f + C.scalar z ≤ 0 + C.scalar z := by
    simpa only [Nat.zero_add] using hle
  exact Nat.le_antisymm (Nat.le_of_add_le_add_right hzero) (Nat.zero_le _)

theorem scalar_pair {g : C.Hom q p} {h : C.Hom p n}
    (hz : C.scalar (g ⋆ₚ h) = 0) : C.scalar g = 0 ∧ C.scalar h = 0 := by
  have hle := C.accumulate g h
  rw [hz] at hle
  exact ⟨Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) hle) (Nat.zero_le _),
         Nat.le_antisymm (Nat.le_trans (Nat.le_add_left _ _) hle) (Nat.zero_le _)⟩

def power (f : C.Hom q q) : Nat → C.Hom q q
  | 0 => C.unit q
  | k + 1 => f ⋆ₚ power f k

theorem power_add (f : C.Hom q q) (i j : Nat) :
    C.power f (i + j) = C.power f i ⋆ₚ C.power f j := by
  induction i with
  | zero => rw [Nat.zero_add, power, C.unit_mul]
  | succ i ih => rw [Nat.succ_add, power, power, ih, C.assoc]

theorem power_fixes {f z : C.Hom q q} (hz : f ⋆ₚ z = z) (zh : z ⋆ₚ f = z) (i : Nat) :
    C.power f i ⋆ₚ z = z ∧ z ⋆ₚ C.power f i = z := by
  induction i with
  | zero => exact ⟨C.unit_mul z, C.mul_unit z⟩
  | succ i ih =>
    constructor
    · rw [power, C.assoc, ih.1, hz]
    · rw [power, ← C.assoc, zh, ih.2]

/-- A repeated power gives arbitrarily large powers fixing the earlier one.
Choose one beyond the repetition index so that it also fixes itself. -/
theorem idempotent_power {f z : C.Hom q q} (hz : f ⋆ₚ z = z) (zh : z ⋆ₚ f = z) :
    ∃ m : Nat, 0 < m ∧ C.power f m ⋆ₚ C.power f m = C.power f m := by
  obtain ⟨i, j, hij, hrep⟩ := C.repeat_zero (C.power f)
    (fun k => C.scalar_fix (C.power_fixes hz zh k).1)
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have step : C.power f d ⋆ₚ C.power f i = C.power f i := by
    rw [← C.power_add, show d + i = j from Nat.sub_add_cancel (Nat.le_of_lt hij), hrep]
  have grow : ∀ k : Nat, ∃ m : Nat, k ≤ m ∧ C.power f m ⋆ₚ C.power f i = C.power f i := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.le_refl _, C.unit_mul _⟩
    | succ k ih =>
      obtain ⟨m, hm, hmi⟩ := ih
      refine ⟨m + d, Nat.add_le_add hm hd, ?_⟩
      rw [C.power_add, C.assoc, step, hmi]
  obtain ⟨m, hm, hmi⟩ := grow (i + 1)
  have him : i ≤ m := Nat.le_trans (Nat.le_succ i) hm
  have decomp : C.power f m = C.power f i ⋆ₚ C.power f (m - i) := by
    rw [← C.power_add, Nat.add_sub_of_le him]
  refine ⟨m, Nat.lt_of_le_of_lt (Nat.zero_le i) (show i < m from hm), ?_⟩
  calc
    C.power f m ⋆ₚ C.power f m = C.power f m ⋆ₚ C.power f i ⋆ₚ C.power f (m - i) :=
      congrArg (fun t => C.power f m ⋆ₚ t) decomp
    _ = C.power f i ⋆ₚ C.power f (m - i) := by rw [← C.assoc, hmi]
    _ = C.power f m := decomp.symm

theorem split_idempotent {e : C.Hom q q} (hee : e ⋆ₚ e = e) :
    ∃ (a : C.Hom q (C.rank e)) (b : C.Hom (C.rank e) q),
      a ⋆ₚ b = e ∧ b ⋆ₚ a = C.unit (C.rank e) := by
  have zero := C.scalar_fix hee
  obtain ⟨a, b, hab⟩ := C.cut e zero
  have sandwich : a ⋆ₚ (b ⋆ₚ a) ⋆ₚ b = e := by
    calc
      a ⋆ₚ (b ⋆ₚ a) ⋆ₚ b = (a ⋆ₚ b) ⋆ₚ (a ⋆ₚ b) := by simp only [C.assoc]
      _ = e := by rw [hab, hee]
  have full : C.rank e ≤ C.rank (b ⋆ₚ a) := by
    calc
      C.rank e = C.rank (a ⋆ₚ (b ⋆ₚ a) ⋆ₚ b) := congrArg C.rank sandwich.symm
      _ ≤ C.rank ((b ⋆ₚ a) ⋆ₚ b) := C.rank_right _ _
      _ ≤ C.rank (b ⋆ₚ a) := C.rank_left _ _
  have hs : C.scalar (a ⋆ₚ (b ⋆ₚ a) ⋆ₚ b) = 0 := (congrArg C.scalar sandwich).trans zero
  have clean := (C.scalar_pair (C.scalar_pair hs).2).1
  exact ⟨a, b, hab, C.rigid _ (Nat.le_antisymm (C.top _) full) clean⟩

theorem support_rank {f z : C.Hom q q} (ht : C.Terminal z)
    (hz : f ⋆ₚ z = z) (zh : z ⋆ₚ f = z) : q ≤ C.rank f := by
  obtain ⟨m, hm, he⟩ := C.idempotent_power hz zh
  obtain ⟨a, b, hab, hba⟩ := C.split_idempotent he
  have fixed := C.power_fixes hz zh m
  have red : C.Reduces z (b ⋆ₚ z ⋆ₚ a) := by
    refine ⟨a, b, hba, ?_⟩
    calc
      z = C.power f m ⋆ₚ z ⋆ₚ C.power f m := by rw [fixed.2, fixed.1]
      _ = (a ⋆ₚ b) ⋆ₚ z ⋆ₚ (a ⋆ₚ b) :=
        congrArg (fun t : C.Hom q q => t ⋆ₚ z ⋆ₚ t) hab.symm
      _ = a ⋆ₚ (b ⋆ₚ z ⋆ₚ a) ⋆ₚ b := by simp only [C.assoc]
  refine Nat.le_trans (ht _ red) ?_
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl _ hm)
  | succ k => exact C.rank_left f (C.power f k)

theorem restrict_link {x y : C.Hom n n} {z : C.Hom q q} {w : C.Hom p p}
    {a : C.Hom n q} {b : C.Hom q n} {d : C.Hom n p} {e : C.Hom p n}
    {g h : C.Hom n n} (ba : b ⋆ₚ a = C.unit q) (ed : e ⋆ₚ d = C.unit p)
    (xa : x = a ⋆ₚ z ⋆ₚ b) (yd : y = d ⋆ₚ w ⋆ₚ e) (L : C.Link x y g h) :
    C.Link z w (b ⋆ₚ g ⋆ₚ d) (e ⋆ₚ h ⋆ₚ a) := by
  constructor
  · calc
      z ⋆ₚ b ⋆ₚ g ⋆ₚ d = b ⋆ₚ (x ⋆ₚ g) ⋆ₚ d := by
        simp only [xa, C.assoc, C.cancel_return ba]
      _ = b ⋆ₚ (g ⋆ₚ y) ⋆ₚ d := by rw [L.forward]
      _ = (b ⋆ₚ g ⋆ₚ d) ⋆ₚ w := by simp only [yd, C.assoc, ed, C.mul_unit]
  · calc
      w ⋆ₚ e ⋆ₚ h ⋆ₚ a = e ⋆ₚ (y ⋆ₚ h) ⋆ₚ a := by
        simp only [yd, C.assoc, C.cancel_return ed]
      _ = e ⋆ₚ (h ⋆ₚ x) ⋆ₚ a := by rw [L.reverse]
      _ = (e ⋆ₚ h ⋆ₚ a) ⋆ₚ z := by simp only [xa, C.assoc, ba, C.mul_unit]
  · calc
      (e ⋆ₚ h ⋆ₚ a) ⋆ₚ z ⋆ₚ b ⋆ₚ g ⋆ₚ d = e ⋆ₚ (h ⋆ₚ x ⋆ₚ g) ⋆ₚ d := by
        simp only [xa, C.assoc]
      _ = e ⋆ₚ y ⋆ₚ d := by rw [L.to_y]
      _ = w := by simp only [yd, C.assoc, C.cancel_return ed, ed, C.mul_unit]
  · calc
      (b ⋆ₚ g ⋆ₚ d) ⋆ₚ w ⋆ₚ e ⋆ₚ h ⋆ₚ a = b ⋆ₚ (g ⋆ₚ y ⋆ₚ h) ⋆ₚ a := by
        simp only [yd, C.assoc]
      _ = b ⋆ₚ x ⋆ₚ a := by rw [L.to_x]
      _ = z := by simp only [xa, C.assoc, C.cancel_return ba, ba, C.mul_unit]

theorem common_reduction {x y : C.Hom n n} {z : C.Hom q q}
    (hx : C.Reduces x z) (hy : C.Reduces y z) : C.Natural x y := by
  obtain ⟨a, b, ba, rfl⟩ := hx
  obtain ⟨d, e, ed, rfl⟩ := hy
  refine ⟨a ⋆ₚ e, d ⋆ₚ b, ?_⟩
  constructor <;> simp only [C.assoc, C.cancel_return ba, C.cancel_return ed]

theorem link_bounds {z : C.Hom q q} {w : C.Hom p p} {g : C.Hom q p} {h : C.Hom p q}
    (ht : C.Terminal z) (L : C.Link z w g h) :
    q ≤ C.rank g ∧ q ≤ C.rank h ∧ C.scalar g = 0 ∧ C.scalar h = 0 := by
  have left : (g ⋆ₚ h) ⋆ₚ z = z := by rw [C.assoc, ← L.reverse, L.to_x]
  have right : z ⋆ₚ g ⋆ₚ h = z := by rw [← C.assoc, L.forward, C.assoc, L.to_x]
  have full := C.support_rank ht left right
  exact ⟨Nat.le_trans full (C.rank_left _ _), Nat.le_trans full (C.rank_right _ _),
    C.scalar_pair (C.scalar_fix left)⟩

theorem square_rigidity {z w g h : C.Hom q q} (ht : C.Terminal z) (L : C.Link z w g h) :
    g = C.unit q ∧ h = C.unit q ∧ z = w := by
  obtain ⟨rg, rh, sg, sh⟩ := C.link_bounds ht L
  have eg := C.rigid g (Nat.le_antisymm (C.top g) rg) sg
  have eh := C.rigid h (Nat.le_antisymm (C.top h) rh) sh
  exact ⟨eg, eh, by simpa only [eg, C.mul_unit, C.unit_mul] using L.forward⟩

theorem terminal_link {z : C.Hom q q} {w : C.Hom p p} {g : C.Hom q p} {h : C.Hom p q}
    (tz : C.Terminal z) (tw : C.Terminal w) (L : C.Link z w g h) : q = p ∧ HEq z w := by
  have rev : C.Link w z h g := ⟨L.reverse, L.forward, L.to_x, L.to_y⟩
  have qp := Nat.le_trans (C.link_bounds tz L).1 (C.bot g)
  have pq := Nat.le_trans (C.link_bounds tw rev).1 (C.bot h)
  have eq := Nat.le_antisymm qp pq
  subst p
  exact ⟨rfl, heq_of_eq (C.square_rigidity tz L).2.2⟩

/-- Equal degrees and equal diagrams after identifying their degrees. -/
theorem natural_iff {x y : C.Hom n n} {z : C.Hom q q} {w : C.Hom p p}
    (hx : C.Reduces x z) (hy : C.Reduces y w) (tz : C.Terminal z) (tw : C.Terminal w) :
    C.Natural x y ↔ q = p ∧ HEq z w := by
  constructor
  · rintro ⟨g, h, L⟩
    obtain ⟨a, b, ba, xa⟩ := hx
    obtain ⟨d, e, ed, yd⟩ := hy
    exact C.terminal_link tz tw (C.restrict_link ba ed xa yd L)
  · rintro ⟨rfl, eq⟩
    have same : z = w := eq_of_heq eq
    subst w
    exact C.common_reduction hx hy

theorem terminal_unique {x : C.Hom n n} {z : C.Hom q q} {w : C.Hom p p}
    (hx : C.Reduces x z) (hy : C.Reduces x w) (tz : C.Terminal z) (tw : C.Terminal w) :
    q = p ∧ HEq z w :=
  (C.natural_iff hx hy tz tw).mp (C.common_reduction hx hx)

end Calculus

end PlanarCore
