import Init

set_option autoImplicit false
set_option warningAsError true

namespace IdempotentCentralizers

universe u v
variable {X : Type u} {R : Type v} {m : Nat}

def power (a : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => a (power a n x)

private theorem power_move (a : X → X) (n : Nat) (x : X) :
    power a n (a x) = a (power a n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg a ih

/-- Edge i goes from stage i to stage i+1. L and P arrive from the ends,
    H and J depart for the ends. All four are specified by recurrences. -/
structure Route (R : Type v) (m : Nat) where
  d : Nat → R → R
  f : Nat → R → R
  b : Nat → R → R
  L : Nat → R → R
  P : Nat → R → R
  H : Nat → R → R
  J : Nat → R → R
  bf : ∀ i, i < m → ∀ r, b i (f i r) = d i r
  fb : ∀ i, i < m → ∀ r, f i (b i r) = d (i+1) r
  L0 : ∀ r, L 0 r = r
  Pm : ∀ r, P m r = r
  H0 : ∀ r, H 0 r = r
  Jm : ∀ r, J m r = r
  Lstep : ∀ i, i < m → ∀ r, L (i+1) r = f i (L i r)
  Pstep : ∀ i, i < m → ∀ r, P i r = b i (P (i+1) r)
  Hstep : ∀ i, i < m → ∀ r, H (i+1) r = H i (b i r)
  Jstep : ∀ i, i < m → ∀ r, J i r = J (i+1) (f i r)

private theorem left_comm (t : Route R m) (i : Nat) (hi : i ≤ m) :
    (∀ r, t.d i (t.L i r) = t.L i (t.d 0 r)) ∧
    (∀ r, t.H i (t.d i r) = t.d 0 (t.H i r)) := by
  induction i with
  | zero =>
    constructor
    · intro r; simp only [t.L0]
    · intro r; simp only [t.H0]
  | succ i ih =>
    obtain ⟨l, h⟩ := ih (Nat.le_of_succ_le hi)
    constructor
    · intro r
      rw [t.Lstep i hi, t.Lstep i hi, ← t.fb i hi, t.bf i hi, l]
    · intro r
      rw [t.Hstep i hi, t.Hstep i hi, ← t.fb i hi, t.bf i hi, h]

private theorem right_comm (t : Route R m) (i : Nat) (hi : i ≤ m) :
    (∀ r, t.d i (t.P i r) = t.P i (t.d m r)) ∧
    (∀ r, t.J i (t.d i r) = t.d m (t.J i r)) := by
  suffices aux : ∀ n k : Nat, k + n = m →
      (∀ r, t.d k (t.P k r) = t.P k (t.d m r)) ∧
      (∀ r, t.J k (t.d k r) = t.d m (t.J k r)) from
    aux (m-i) i (by omega)
  intro n
  induction n with
  | zero =>
    intro k hk
    have he : k = m := by omega
    subst k
    constructor
    · intro r; simp only [t.Pm]
    · intro r; simp only [t.Jm]
  | succ n ih =>
    intro k hk
    have lt : k < m := by omega
    obtain ⟨p, j⟩ := ih (k+1) (by omega)
    constructor
    · intro r
      rw [t.Pstep k lt, t.Pstep k lt, ← t.bf k lt, t.fb k lt, p]
    · intro r
      rw [t.Jstep k lt, t.Jstep k lt, ← t.bf k lt, t.fb k lt, j]

/-- The idempotent is base ∘ root. A split presentation allows an arbitrary
    type of roots, for example the subtype of fixed points. -/
structure Problem (X : Type u) (R : Type v) (m : Nat) where
  root : X → R
  base : R → X
  split : ∀ r, root (base r) = r
  a : X → X
  b : X → X
  g : X → X
  h : X → X
  t : Route R m
  rootA : ∀ x, root (a x) = t.d 0 (root x)
  rootB : ∀ x, root (b x) = t.d m (root x)
  rootG : ∀ x, root (g x) = t.L m (root x)
  rootH : ∀ x, root (h x) = t.P 0 (root x)
  baseA : ∀ r, a (base r) = base (t.d 0 r)
  baseB : ∀ r, b (base r) = base (t.d m r)
  baseG : ∀ r, g (base r) = base (t.J 0 r)
  baseH : ∀ r, h (base r) = base (t.H m r)
  ag : ∀ x, g (a x) = b (g x)
  bh : ∀ x, h (b x) = a (h x)
  gh : ∀ x, h (g x) = power a m x
  hg : ∀ x, g (h x) = power b m x

structure Row (R : Type v) (X : Type u) where
  tag : R
  fst : X
  snd : X

namespace Problem

variable (w : Problem X R m)

def star (i : Nat) (r : R) : Row R X :=
  ⟨r, w.base (w.t.H i r), w.base (w.t.J i r)⟩

def left (i : Nat) (x : X) : Row R X :=
  ⟨w.t.L i (w.root x), power w.a i x, w.g x⟩

def right (i : Nat) (y : X) : Row R X :=
  ⟨w.t.P i (w.root y), w.h y, power w.b (m-i) y⟩

inductive Valid (w : Problem X R m) (i : Nat) : Row R X → Prop where
  | center (r : R) : Valid w i (w.star i r)
  | fromLeft (x : X) : Valid w i (w.left i x)
  | fromRight (y : X) : Valid w i (w.right i y)

def up (i : Nat) (z : Row R X) : Row R X :=
  ⟨w.t.f i z.tag, w.a z.fst, z.snd⟩

def down (i : Nat) (z : Row R X) : Row R X :=
  ⟨w.t.b i z.tag, z.fst, w.b z.snd⟩

private theorem up_star (i : Nat) (hi : i < m) (r : R) :
    w.up i (w.star i r) = w.star (i+1) (w.t.f i r) := by
  simp only [up, star, w.t.Hstep i hi, w.t.bf i hi, (left_comm w.t i (by omega)).2,
    w.baseA, w.t.Jstep i hi]

private theorem down_star (i : Nat) (hi : i < m) (r : R) :
    w.down i (w.star (i+1) r) = w.star i (w.t.b i r) := by
  simp only [down, star, w.t.Jstep i hi, w.t.fb i hi, (right_comm w.t (i+1) hi).2,
    w.baseB, w.t.Hstep i hi]

private theorem up_left (i : Nat) (hi : i < m) (x : X) :
    w.up i (w.left i x) = w.left (i+1) x := by
  simp only [up, left, w.t.Lstep i hi, power]

private theorem down_right (i : Nat) (hi : i < m) (y : X) :
    w.down i (w.right (i+1) y) = w.right i y := by
  have eq : m-i = (m-(i+1))+1 := by omega
  simp only [down, right, w.t.Pstep i hi, eq, power]

private theorem up_valid (i : Nat) (hi : i < m) {z : Row R X} (hz : w.Valid i z) :
    w.Valid (i+1) (w.up i z) := by
  cases hz with
  | center r => rw [w.up_star i hi]; exact .center _
  | fromLeft x => rw [w.up_left i hi]; exact .fromLeft _
  | fromRight y =>
    have eq : m-i = (m-(i+1))+1 := by omega
    have e : w.up i (w.right i y) = w.right (i+1) (w.b y) := by
      simp only [up, right, w.t.Pstep i hi, w.t.fb i hi, (right_comm w.t (i+1) hi).1,
        w.rootB, w.bh, eq, power, power_move]
    rw [e]
    exact .fromRight _

private theorem down_valid (i : Nat) (hi : i < m) {z : Row R X}
    (hz : w.Valid (i+1) z) : w.Valid i (w.down i z) := by
  cases hz with
  | center r => rw [w.down_star i hi]; exact .center _
  | fromRight y => rw [w.down_right i hi]; exact .fromRight _
  | fromLeft x =>
    have e : w.down i (w.left (i+1) x) = w.left i (w.a x) := by
      simp only [down, left, w.t.Lstep i hi, w.t.bf i hi, (left_comm w.t i (by omega)).1,
        w.rootA, w.ag, power, power_move]
    rw [e]
    exact .fromLeft _

/-- Within each tag, inject the distinct nondistinguished rows into nonroots.
    The values of c outside this domain are irrelevant. -/
def Capacity (i : Nat) : Prop :=
  ∃ c : Row R X → X,
    (∀ z, w.Valid i z → z ≠ w.star i z.tag →
      w.root (c z) = z.tag ∧ c z ≠ w.base z.tag) ∧
    (∀ z y, w.Valid i z → w.Valid i y → z.tag = y.tag →
      z ≠ w.star i z.tag → y ≠ w.star i y.tag → c z = c y → z = y)

structure Chart (w : Problem X R m) (i : Nat) where
  read : X → Row R X
  write : Row R X → X
  valid : ∀ x, w.Valid i (read x)
  tag : ∀ x, (read x).tag = w.root x
  back : ∀ z, w.Valid i z → read (write z) = z
  point : ∀ r, write (w.star i r) = w.base r

private theorem chart_exists (i : Nat) (cap : w.Capacity i) :
    Nonempty (w.Chart i) := by
  classical
  obtain ⟨c, place, inj⟩ := cap
  let put := fun z : Row R X => if z = w.star i z.tag then w.base z.tag else c z
  have pt : ∀ r, put (w.star i r) = w.base r := by
    intro r
    exact ite_eq_left rfl
  have tag : ∀ z, w.Valid i z → w.root (put z) = z.tag := by
    intro z hz
    by_cases h : z = w.star i z.tag
    · simp only [put, ite_eq_left h, w.split]
    · simp only [put, ite_eq_right h, (place z hz h).1]
  have unique : ∀ z y, w.Valid i z → w.Valid i y → put z = put y → z = y := by
    intro z y hz hy eq
    have same := (tag z hz).symm.trans ((congrArg w.root eq).trans (tag y hy))
    by_cases h : z = w.star i z.tag
    · by_cases k : y = w.star i y.tag
      · exact h.trans ((congrArg (w.star i) same).trans k.symm)
      · simp only [put, ite_eq_left h, ite_eq_right k] at eq
        exact False.elim ((place y hy k).2 (eq.symm.trans (congrArg w.base same)))
    · by_cases k : y = w.star i y.tag
      · simp only [put, ite_eq_right h, ite_eq_left k] at eq
        exact False.elim ((place z hz h).2 (eq.trans (congrArg w.base same.symm)))
      · simp only [put, ite_eq_right h, ite_eq_right k] at eq
        exact inj z y hz hy same h k eq
  let hit := fun x : X => ∃ z, w.Valid i z ∧ put z = x
  let get := fun x : X => if h : hit x then Classical.choose h else w.star i (w.root x)
  refine ⟨⟨get, put, ?_, ?_, ?_, pt⟩⟩
  · intro x
    by_cases hx : hit x
    · simp only [get, dite_eq_left hx]
      exact (Classical.choose_spec hx).1
    · simp only [get, dite_eq_right hx]
      exact .center _
  · intro x
    by_cases hx : hit x
    · simp only [get, dite_eq_left hx]
      obtain ⟨hz, eq⟩ := Classical.choose_spec hx
      exact (tag _ hz).symm.trans (congrArg w.root eq)
    · simp only [get, dite_eq_right hx, star]
  · intro z hz
    have hx : hit (put z) := ⟨z, hz, rfl⟩
    simp only [get, dite_eq_left hx]
    exact unique _ _ (Classical.choose_spec hx).1 hz (Classical.choose_spec hx).2

private def start : w.Chart 0 where
  read := w.left 0
  write := Row.fst
  valid := fun x => .fromLeft x
  tag := fun x => w.t.L0 (w.root x)
  back := by
    intro z hz
    cases hz with
    | center r => simp only [left, star, w.t.H0, w.split, w.t.L0, power, w.baseG]
    | fromLeft x => rfl
    | fromRight y => simp only [left, right, w.t.L0, power, w.rootH, w.hg, Nat.sub_zero]
  point := by
    intro r
    exact congrArg w.base (w.t.H0 r)

private def finish : w.Chart m where
  read := w.right m
  write := Row.snd
  valid := fun y => .fromRight y
  tag := fun y => w.t.Pm (w.root y)
  back := by
    intro z hz
    cases hz with
    | center r => simp only [right, star, w.t.Jm, w.split, w.t.Pm, Nat.sub_self, power, w.baseH]
    | fromLeft x => simp only [right, left, w.t.Pm, Nat.sub_self, power, w.rootG, w.gh]
    | fromRight y => simp only [right, Nat.sub_self, power]
  point := by
    intro r
    exact congrArg w.base (w.t.Jm r)

private theorem charts (pos : 0 < m)
    (cap : ∀ i, 0 < i → i < m → w.Capacity i) :
    ∃ c : ∀ i, i ≤ m → w.Chart i,
      (∀ z, (c 0 (Nat.zero_le m)).write z = z.fst) ∧
      (∀ z, (c m (Nat.le_refl m)).write z = z.snd) := by
  classical
  let c : ∀ i, i ≤ m → w.Chart i := fun i hi =>
    if h : i = 0 then Eq.mp (congrArg (fun j => w.Chart j) h.symm) w.start
    else if k : i = m then Eq.mp (congrArg (fun j => w.Chart j) k.symm) w.finish
    else Classical.choice (w.chart_exists i (cap i (by omega) (by omega)))
  refine ⟨c, ?_, ?_⟩
  · intro z
    unfold c
    rw [dite_eq_left (show (0 : Nat) = 0 from rfl)]
    rfl
  · intro z
    have ne : m ≠ 0 := by omega
    unfold c
    rw [dite_eq_right ne, dite_eq_left (show m = m from rfl)]
    rfl

/-- The two trajectories record the composites by recurrence. All stage
    dynamics and all arrows live on the original X. -/
structure Realization (w : Problem X R m) where
  d : Nat → X → X
  f : Nat → X → X
  b : Nat → X → X
  l : Nat → X → X
  p : Nat → X → X
  first : ∀ x, d 0 x = w.a x
  last : ∀ y, d m y = w.b y
  bf : ∀ i, i < m → ∀ x, b i (f i x) = d i x
  fb : ∀ i, i < m → ∀ y, f i (b i y) = d (i+1) y
  forward : ∀ i, i < m → ∀ x, f i (w.base (w.root x)) = w.base (w.root (f i x))
  backward : ∀ i, i < m → ∀ y, b i (w.base (w.root y)) = w.base (w.root (b i y))
  onRootsF : ∀ i, i < m → ∀ r, f i (w.base r) = w.base (w.t.f i r)
  onRootsB : ∀ i, i < m → ∀ r, b i (w.base r) = w.base (w.t.b i r)
  l0 : ∀ x, l 0 x = x
  pm : ∀ y, p m y = y
  ls : ∀ i, i < m → ∀ x, l (i+1) x = f i (l i x)
  ps : ∀ i, i < m → ∀ y, p i y = b i (p (i+1) y)
  lm : ∀ x, l m x = w.g x
  p0 : ∀ y, p 0 y = w.h y

private def diag (i : Nat) (z : Row R X) : Row R X :=
  ⟨w.t.d i z.tag, w.a z.fst, w.b z.snd⟩

private theorem read_point {i : Nat} (c : w.Chart i) (r : R) :
    c.read (w.base r) = w.star i r := by
  rw [← c.point r]
  exact c.back _ (.center r)

private theorem write_tag {i : Nat} (c : w.Chart i) {z : Row R X} (hz : w.Valid i z) :
    w.root (c.write z) = z.tag :=
  (c.tag _).symm.trans (congrArg Row.tag (c.back z hz))

/-- Exact-length lifting for a prescribed root ladder and lag pair. -/
theorem lift (pos : 0 < m) (cap : ∀ i, 0 < i → i < m → w.Capacity i) :
    Nonempty w.Realization := by
  obtain ⟨c, first, last⟩ := w.charts pos cap
  let rd := fun i x => if hi : i ≤ m then (c i hi).read x else w.star i (w.root x)
  let wr := fun i z => if hi : i ≤ m then (c i hi).write z else z.fst
  have readEq (i : Nat) (hi : i ≤ m) (x : X) : rd i x = (c i hi).read x := dite_eq_left hi
  have writeEq (i : Nat) (hi : i ≤ m) (z : Row R X) : wr i z = (c i hi).write z :=
    dite_eq_left hi
  have ok (i : Nat) (hi : i ≤ m) (x : X) : w.Valid i (rd i x) := by
    rw [readEq i hi]
    exact (c i hi).valid x
  have cancel (i : Nat) (hi : i ≤ m) (z : Row R X) (hz : w.Valid i z) :
      rd i (wr i z) = z := by
    rw [readEq i hi, writeEq i hi]
    exact (c i hi).back z hz
  have zero (z : Row R X) : wr 0 z = z.fst :=
    (writeEq 0 (Nat.zero_le m) z).trans (first z)
  have endpt (z : Row R X) : wr m z = z.snd :=
    (writeEq m (Nat.le_refl m) z).trans (last z)
  have lzero (x : X) : wr 0 (w.left 0 x) = x := zero _
  have pend (y : X) : wr m (w.right m y) = y := by
    rw [endpt]
    simp only [right, Nat.sub_self, power]
  let f := fun i x => wr (i+1) (w.up i (rd i x))
  let b := fun i y => wr i (w.down i (rd (i+1) y))
  have fr (i : Nat) (hi : i < m) (r : R) : f i (w.base r) = w.base (w.t.f i r) := by
    unfold f
    rw [readEq i (Nat.le_of_lt hi), w.read_point, w.up_star i hi, writeEq (i+1) hi]
    exact (c (i+1) hi).point _
  have br (i : Nat) (hi : i < m) (r : R) : b i (w.base r) = w.base (w.t.b i r) := by
    unfold b
    rw [readEq (i+1) hi, w.read_point, w.down_star i hi, writeEq i (Nat.le_of_lt hi)]
    exact (c i (Nat.le_of_lt hi)).point _
  refine ⟨⟨fun i x => wr i (w.diag i (rd i x)), f, b,
    fun i x => wr i (w.left i x), fun i y => wr i (w.right i y),
    ?_, ?_, ?_, ?_, ?_, ?_, fr, br, lzero, pend, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    have e := cancel 0 (Nat.zero_le m) _ (.fromLeft x)
    rw [lzero] at e
    rw [e]
    exact zero (w.diag 0 (w.left 0 x))
  · intro y
    have e := cancel m (Nat.le_refl m) _ (.fromRight y)
    rw [pend] at e
    rw [e, endpt]
    simp only [diag, right, Nat.sub_self, power]
  · intro i hi x
    unfold b f
    rw [cancel (i+1) hi _ (w.up_valid i hi (ok i (Nat.le_of_lt hi) x))]
    simp only [down, up, diag, w.t.bf i hi]
  · intro i hi y
    unfold f b
    rw [cancel i (Nat.le_of_lt hi) _ (w.down_valid i hi (ok (i+1) hi y))]
    simp only [down, up, diag, w.t.fb i hi]
  · intro i hi x
    rw [fr i hi]
    unfold f
    rw [writeEq (i+1) hi, w.write_tag _ (w.up_valid i hi (ok i (Nat.le_of_lt hi) x)),
      readEq i (Nat.le_of_lt hi)]
    exact congrArg w.base (congrArg (w.t.f i) ((c i (Nat.le_of_lt hi)).tag x).symm)
  · intro i hi y
    rw [br i hi]
    unfold b
    rw [writeEq i (Nat.le_of_lt hi), w.write_tag _ (w.down_valid i hi (ok (i+1) hi y)),
      readEq (i+1) hi]
    exact congrArg w.base (congrArg (w.t.b i) ((c (i+1) hi).tag y).symm)
  · intro i hi x
    unfold f
    rw [cancel i (Nat.le_of_lt hi) _ (.fromLeft x), w.up_left i hi]
  · intro i hi y
    unfold b
    rw [cancel (i+1) hi _ (.fromRight y), w.down_right i hi]
  · intro x
    exact endpt (w.left m x)
  · intro y
    exact zero (w.right 0 y)

end Problem
end IdempotentCentralizers
