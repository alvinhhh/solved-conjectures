import Mathlib.Logic.Equiv.Basic

namespace Neighborhood

/-!
McDonough, Reitebuch and Skrodzki, Discrete Applied Mathematics 372 (2025),
Conjecture 5.11, p. 58.
Rows and columns in the code are zero based. Coordinates are one based.
-/

inductive Kind where
  | A | B | C
  deriving DecidableEq
open Kind

def flip : Kind → Kind
  | A => C
  | C => A
  | B => B

structure Entry where
  y : ℕ
  tag : Kind

def turn (n : ℕ) (p : Entry) : Entry := ⟨3*n+1-p.y, flip p.tag⟩

def Edge (p q : Entry) : Prop :=
  ((q.tag = A ∨ p.tag = C) → p.y < q.y) ∧
  (p.y < q.y → p.tag = A ∨ q.tag = C)

theorem Edge.turning {p q : Entry} {n : ℕ} (e : Edge p q)
    (hp : p.y ≤ 3*n) (hq : q.y ≤ 3*n) : Edge (turn n q) (turn n p) := by
  have ha (k : Kind) : flip k = A ↔ k = C := by cases k <;> simp [flip]
  have hc (k : Kind) : flip k = C ↔ k = A := by cases k <;> simp [flip]
  simp only [Edge, turn, ha, hc]
  exact ⟨fun h => by have := e.1 h.symm; omega, fun h => (e.2 (by omega)).symm⟩

abbrev Col := Fin 3
theorem cols (j : Col) : j = 0 ∨ j = 1 ∨ j = 2 := by unfold Col at *; omega

/-- Only rows below n are used. No assumption on the order of types is built in. -/
structure Reading (n : ℕ) where
  atR : Col → ℕ → Entry
  bounds : ∀ j i, i < n → 1 ≤ (atR j i).y ∧ (atR j i).y ≤ 3*n
  vert : ∀ j i r, i < r → r < n → (atR j i).y < (atR j r).y
  uniq : ∀ j i d r, i < n → r < n → (atR j i).y = (atR d r).y → j = d ∧ i = r
  horiz : ∀ i, i < n → Edge (atR 0 i) (atR 1 i) ∧ Edge (atR 1 i) (atR 2 i)

variable {n : ℕ}

def mirror (j : Col) : Col := ⟨2-j.val, by omega⟩

def rev (b : Reading n) : Reading n where
  atR j i := turn n (b.atR (mirror j) (n-1-i))
  bounds j i hi := by
    have := b.bounds (mirror j) (n-1-i) (by omega)
    simp only [turn]
    omega
  vert j i r h hr := by
    have := b.vert (mirror j) (n-1-r) (n-1-i) (by omega) (by omega)
    have := b.bounds (mirror j) (n-1-i) (by omega)
    simp only [turn]
    omega
  uniq j i d r hi hr h := by
    have := b.bounds (mirror j) (n-1-i) (by omega)
    have := b.bounds (mirror d) (n-1-r) (by omega)
    simp only [turn] at h
    obtain ⟨he, _⟩ := b.uniq (mirror j) (n-1-i) (mirror d) (n-1-r)
      (by omega) (by omega) (by omega)
    have he' := congrArg Fin.val he
    simp only [mirror] at he'
    exact ⟨Fin.ext (by omega), by omega⟩
  horiz i hi := by
    have hr : n-1-i < n := by omega
    have h := b.horiz _ hr
    exact ⟨h.2.turning (b.bounds 1 _ hr).2 (b.bounds 2 _ hr).2,
      h.1.turning (b.bounds 0 _ hr).2 (b.bounds 1 _ hr).2⟩

def Has (b : Reading n) (t : ℕ) (s : Kind) : Prop :=
  ∃ j i, i < n ∧ (b.atR j i).y = t ∧ (b.atR j i).tag = s

theorem Has.reverse {b : Reading n} {t : ℕ} {s : Kind} (h : Has b t s) :
    Has (rev b) (3*n+1-t) (flip s) := by
  obtain ⟨j,i,hi,hy,hs⟩ := h
  have hj : mirror (mirror j) = j := by rcases cols j with rfl|rfl|rfl <;> rfl
  refine ⟨mirror j, n-1-i, by omega, ?_⟩
  simp [rev, turn, hj, show n-1-(n-1-i) = i by omega, hy, hs]

structure Ht where
  l : ℕ
  m : ℕ
  r : ℕ

def Ht.get (h : Ht) (j : Col) := if j = 0 then h.l else if j = 1 then h.m else h.r
def flat (k : ℕ) : Ht := ⟨k,k,k⟩
def Cut (b : Reading n) (t : ℕ) (h : Ht) : Prop :=
  ∀ j, h.get j ≤ n ∧ ∀ i, i < n → ((b.atR j i).y ≤ t ↔ i < h.get j)

theorem empty (b : Reading n) : Cut b 0 (flat 0) := by
  intro j
  simp only [flat, Ht.get, ite_self]
  exact ⟨by omega, fun i hi => by have := b.bounds j i hi; omega⟩

theorem Cut.unique {b : Reading n} {t : ℕ} {h g : Ht}
    (c : Cut b t h) (d : Cut b t g) : h = g := by
  have e (j : Col) : h.get j = g.get j := by
    obtain ⟨hc, hc'⟩ := c j
    obtain ⟨hd, hd'⟩ := d j
    by_contra hn
    have := hc' (min (h.get j) (g.get j)) (by omega)
    have := hd' (min (h.get j) (g.get j)) (by omega)
    omega
  have el : h.l = g.l := e 0
  have em : h.m = g.m := e 1
  have er : h.r = g.r := e 2
  cases h; cases g; congr

def opp (n : ℕ) (h : Ht) : Ht := ⟨n-h.r,n-h.m,n-h.l⟩

theorem Cut.opposite {b : Reading n} {t : ℕ} {h : Ht} (c : Cut b t h)
    (ht : t ≤ 3*n) : Cut (rev b) (3*n-t) (opp n h) := by
  intro j
  have hj : (opp n h).get j = n - h.get (mirror j) := by
    rcases cols j with rfl|rfl|rfl <;> rfl
  rw [hj]
  refine ⟨by omega, fun i hi => ?_⟩
  have := (c (mirror j)).2 (n-1-i) (by omega)
  simp only [rev, turn]
  omega

/-- Prefix counts give the number of waiting A's along an edge by subtraction. -/
def bit (k : Kind) : ℤ := if k = A then 1 else 0
def count (b : Reading n) (j : Col) : ℕ → ℤ
  | 0 => 0
  | i+1 => count b j i + bit (b.atR j i).tag

def waitA (b : Reading n) (j : Col) (l r : ℕ) : ℤ :=
  count b j l - count b j (min l r)

def gap (h : Ht) : ℤ := ↑(h.m - h.l : ℕ) + ↑(h.r - h.m : ℕ)
def Q (b : Reading n) (h : Ht) : ℤ :=
  2 * ((h.l : ℤ) - waitA b 0 h.l h.m - waitA b 1 h.m h.r) + gap h

theorem Qflat (b : Reading n) (k : ℕ) : Q b (flat k) = 2 * (k : ℤ) := by
  simp [Q, flat, waitA, gap]

theorem cover {b : Reading n} {j d : Col} {t : ℕ} {h : Ht} (c : Cut b t h)
    (edge : ∀ i, i < n → Edge (b.atR j i) (b.atR d i)) :
    ((h.get j - h.get d : ℕ) : ℤ) ≤
      waitA b j (h.get j) (h.get d) +
      waitA (rev b) (mirror d) (n-h.get d) (n-h.get j) := by
  have hj := (c j).1
  have hd := (c d).1
  have step (i : ℕ) (lo : h.get d ≤ i) (hi : i < h.get j) :
      1 ≤ bit (b.atR j i).tag + bit ((rev b).atR (mirror d) (n-1-i)).tag := by
    have hy := ((c j).2 i (by omega)).mpr hi
    have hz := (c d).2 i (by omega)
    have e := (edge i (by omega)).2 (by omega)
    have dm : mirror (mirror d) = d := by rcases cols d with rfl|rfl|rfl <;> rfl
    simp only [rev, turn, dm, show n-1-(n-1-i) = i by omega, bit]
    rcases e with e|e <;> rw [e] <;> simp only [show flip C = A by rfl, ite_true] <;> split <;> omega
  have aux (u : ℕ) (hu : u ≤ h.get j) :
      ((u - h.get d : ℕ) : ℤ) ≤ waitA b j u (h.get d) +
        waitA (rev b) (mirror d) (n-h.get d) (n-u) := by
    induction u with
    | zero => simp [waitA, Nat.min_eq_left]
    | succ i ih =>
      by_cases hi : i < h.get d
      · simp [waitA, Nat.min_eq_left (show i+1 ≤ h.get d by omega),
          Nat.min_eq_left (show n-h.get d ≤ n-(i+1) by omega),
          Nat.sub_eq_zero_of_le (show i+1 ≤ h.get d by omega)]
      have he := step i (by omega) hu
      specialize ih (by omega)
      simp only [waitA, Nat.min_eq_right (show h.get d ≤ i by omega),
        Nat.min_eq_right (show h.get d ≤ i+1 by omega),
        Nat.min_eq_right (show n-i ≤ n-h.get d by omega),
        Nat.min_eq_right (show n-(i+1) ≤ n-h.get d by omega)] at ih ⊢
      rw [show n-i = (n-1-i)+1 by omega, count] at ih
      rw [count, show n-(i+1) = n-1-i by omega]
      omega
  exact aux _ (by omega)

theorem complement {b : Reading n} {t : ℕ} {h : Ht} (c : Cut b t h) :
    Q b h + Q (rev b) (opp n h) ≤ 2*(n : ℤ) := by
  have e : ((h.l - h.m : ℕ) : ℤ) ≤ waitA b 0 h.l h.m +
      waitA (rev b) 1 (n-h.m) (n-h.l) := cover c (j:=0) (d:=1) fun i hi => (b.horiz i hi).1
  have f : ((h.m - h.r : ℕ) : ℤ) ≤ waitA b 1 h.m h.r +
      waitA (rev b) 0 (n-h.r) (n-h.m) := cover c (j:=1) (d:=2) fun i hi => (b.horiz i hi).2
  have hl : h.l ≤ n := (c 0).1
  have hm : h.m ≤ n := (c 1).1
  have hr : h.r ≤ n := (c 2).1
  simp only [Q, gap, opp]
  rw [show n-h.m-(n-h.r) = h.r-h.m by omega, show n-h.l-(n-h.m) = h.m-h.l by omega]
  omega

def push (h : Ht) (j : Col) : Ht :=
  if j = 0 then ⟨h.l+1,h.m,h.r⟩ else if j = 1 then ⟨h.l,h.m+1,h.r⟩
  else ⟨h.l,h.m,h.r+1⟩

theorem get_push (h : Ht) (j d : Col) :
    (push h j).get d = if d = j then h.get d + 1 else h.get d := by
  rcases cols j with rfl|rfl|rfl <;> rcases cols d with rfl|rfl|rfl <;> rfl

structure New (b : Reading n) (t : ℕ) (h : Ht) (s : Kind) (j : Col) : Prop where
  cut : Cut b t h
  lt : h.get j < n
  y : (b.atR j (h.get j)).y = t+1
  tag : (b.atR j (h.get j)).tag = s

theorem insert {b : Reading n} {t : ℕ} {h : Ht} {s : Kind}
    (c : Cut b t h) (a : Has b (t+1) s) :
    ∃ j, New b t h s j ∧ Cut b (t+1) (push h j) := by
  obtain ⟨j,i,hi,hy,hs⟩ := a
  have ci := (c j).2 i hi
  have eq : i = h.get j := by
    by_contra hn
    have := b.vert j (h.get j) i (by omega) hi
    have := (c j).2 (h.get j) (by omega)
    omega
  subst i
  refine ⟨j, ⟨c,hi,hy,hs⟩, fun d => ?_⟩
  rw [get_push]
  obtain ⟨hd,hc⟩ := c d
  by_cases hj : d = j
  · subst d
    simp only [ite_true]
    refine ⟨by omega, fun i h' => ?_⟩
    specialize hc i h'
    by_cases he : i = h.get j
    · subst i; omega
    have ne : (b.atR j i).y ≠ t+1 :=
      fun hq => he (b.uniq j i j _ h' hi (hq.trans hy.symm)).2
    omega
  · simp only [hj, ite_false]
    refine ⟨hd, fun i h' => ?_⟩
    specialize hc i h'
    have ne : (b.atR d i).y ≠ t+1 :=
      fun hq => hj (b.uniq d i j _ h' hi (hq.trans hy.symm)).1
    omega

theorem moreLeft (b : Reading n) (j : Col) (l r : ℕ) :
    waitA b j (l+1) r = waitA b j l r +
      (if r ≤ l then bit (b.atR j l).tag else 0) := by
  unfold waitA
  split
  next h =>
    rw [Nat.min_eq_right (by omega : r ≤ l+1), Nat.min_eq_right h, count]
    omega
  next h =>
    rw [Nat.min_eq_left (by omega : l+1 ≤ r), Nat.min_eq_left (by omega : l ≤ r)]
    omega

theorem moreRight (b : Reading n) (j : Col) (l r : ℕ) :
    waitA b j l (r+1) = waitA b j l r -
      (if r < l then bit (b.atR j r).tag else 0) := by
  unfold waitA
  split
  next h =>
    rw [Nat.min_eq_right (by omega : r+1 ≤ l), Nat.min_eq_right (by omega : r ≤ l), count]
    omega
  next h =>
    rw [Nat.min_eq_left (by omega : l ≤ r+1), Nat.min_eq_left (by omega : l ≤ r)]
    omega

variable {b : Reading n} {h g : Ht} {t : ℕ} {s : Kind} {j d : Col}

theorem New.left (a : New b t h s j)
    (e : Edge (b.atR d (h.get j)) (b.atR j (h.get j))) :
    (s = A → h.get j < h.get d) ∧
    (s ≠ C → h.get j < h.get d → (b.atR d (h.get j)).tag = A) := by
  have c := (a.cut d).2 _ a.lt
  have y := a.y
  constructor
  · intro hs
    have := e.1 (.inl (a.tag.trans hs))
    omega
  · intro hs hd
    exact (e.2 (by omega)).resolve_right (fun he => hs (a.tag.symm.trans he))

theorem New.right (a : New b t h C j)
    (e : Edge (b.atR j (h.get j)) (b.atR d (h.get j))) :
    h.get d ≤ h.get j := by
  have := e.1 (.inr a.tag)
  have := (a.cut d).2 _ a.lt
  have := a.y
  omega

def L (h : Ht) : Ht := ⟨h.l+1,h.m,h.r⟩
def M (h : Ht) : Ht := ⟨h.l,h.m+1,h.r⟩
def R (h : Ht) : Ht := ⟨h.l,h.m,h.r+1⟩

/-- The insertion table. Keep the new left A for the next middle C. -/
inductive MA (b : Reading n) (h : Ht) : Ht → Prop where
  | left : (b.atR 0 h.l).tag = A →
      Q b (L h) = Q b h + (if h.l < h.m then 1 else 0) → MA b h (L h)
  | middle : h.m < h.l →
      Q b (M h) = Q b h + (if h.m < h.r then 1 else 0) → MA b h (M h)
  | right : h.r < h.m → Q b (R h) = Q b h + 2 → MA b h (R h)

inductive MB (b : Reading n) (h : Ht) : Ht → Prop where
  | left : Q b (L h) = Q b h + (if h.l < h.m then 1 else 2) → MB b h (L h)
  | middle : Q b (M h) = Q b h + (if h.m < h.l then 2 else 1) -
      (if h.m < h.r then 1 else 0) → MB b h (M h)
  | right : Q b (R h) = Q b h + (if h.r < h.m then 2 else 1) → MB b h (R h)

inductive MC (b : Reading n) (h : Ht) : Ht → Prop where
  | left : h.m ≤ h.l → Q b (L h) = Q b h + 2 → MC b h (L h)
  | middle : h.r ≤ h.m →
      Q b (M h) = Q b h + (if h.m < h.l then 2 * bit (b.atR 0 h.m).tag else 1) →
      MC b h (M h)
  | right : Q b (R h) = Q b h + (if h.r < h.m then 2 * bit (b.atR 1 h.r).tag else 1) →
      MC b h (R h)

theorem moveA (c : Cut b t h) (a : Has b (t+1) A) :
    ∃ g, Cut b (t+1) g ∧ MA b h g := by
  obtain ⟨j,x,y⟩ := insert c a
  refine ⟨_, y, ?_⟩
  rcases cols j with rfl|rfl|rfl
  · apply MA.left x.tag
    have e : (b.atR 0 h.l).tag = A := x.tag
    simp only [Q, L, gap, moreLeft, e, bit, ite_true]
    omega
  · obtain ⟨u,v⟩ := x.left (d:=0) (b.horiz _ x.lt).1
    have hl : h.m < h.l := u rfl
    have e : (b.atR 0 h.m).tag = A := v (by decide) hl
    have f : (b.atR 1 h.m).tag = A := x.tag
    apply MA.middle hl
    simp only [Q, M, gap, moreLeft, moreRight, e, f, bit, ite_true]
    omega
  · obtain ⟨u,v⟩ := x.left (d:=1) (b.horiz _ x.lt).2
    have hm : h.r < h.m := u rfl
    have e : (b.atR 1 h.r).tag = A := v (by decide) hm
    apply MA.right hm
    simp only [Q, R, gap, moreRight, e, bit, ite_true]
    omega

theorem moveB (c : Cut b t h) (a : Has b (t+1) B) :
    ∃ g, Cut b (t+1) g ∧ MB b h g := by
  obtain ⟨j,x,y⟩ := insert c a
  refine ⟨_, y, ?_⟩
  rcases cols j with rfl|rfl|rfl
  · apply MB.left
    have e : (b.atR 0 h.l).tag = B := x.tag
    simp [Q, L, gap, moreLeft, e, bit]
    omega
  · have e : h.m < h.l → (b.atR 0 h.m).tag = A :=
      (x.left (d:=0) (b.horiz _ x.lt).1).2 (by decide)
    have f : (b.atR 1 h.m).tag = B := x.tag
    apply MB.middle
    by_cases hl : h.m < h.l
    · simp [Q, M, gap, moreLeft, moreRight, e hl, f, bit, hl]; omega
    · simp [Q, M, gap, moreLeft, moreRight, f, bit, hl]; omega
  · have e : h.r < h.m → (b.atR 1 h.r).tag = A :=
      (x.left (d:=1) (b.horiz _ x.lt).2).2 (by decide)
    apply MB.right
    by_cases hm : h.r < h.m
    · simp [Q, R, gap, moreRight, e hm, bit, hm]; omega
    · simp [Q, R, gap, moreRight, hm]; omega

theorem moveC (c : Cut b t h) (a : Has b (t+1) C) :
    ∃ g, Cut b (t+1) g ∧ MC b h g := by
  obtain ⟨j,x,y⟩ := insert c a
  refine ⟨_, y, ?_⟩
  rcases cols j with rfl|rfl|rfl
  · have hm : h.m ≤ h.l := x.right (d:=1) (b.horiz _ x.lt).1
    have e : (b.atR 0 h.l).tag = C := x.tag
    apply MC.left hm
    simp [Q, L, gap, moreLeft, e, bit]
    omega
  · have hr : h.r ≤ h.m := x.right (d:=2) (b.horiz _ x.lt).2
    have f : (b.atR 1 h.m).tag = C := x.tag
    apply MC.middle hr
    simp only [Q, M, gap, moreLeft, moreRight, f, show bit C = 0 by rfl]
    omega
  · apply MC.right
    simp only [Q, R, gap, moreRight]
    omega

theorem bit_nonneg (k : Kind) : 0 ≤ bit k := by unfold bit; split <;> omega

theorem MA.mono (a : MA b h g) : Q b h ≤ Q b g := by cases a <;> omega
theorem MB.mono (a : MB b h g) : Q b h ≤ Q b g := by cases a <;> omega
theorem MC.mono (a : MC b h g) : Q b h ≤ Q b g := by
  have := bit_nonneg (b.atR 0 h.m).tag
  have := bit_nonneg (b.atR 1 h.r).tag
  cases a <;> omega

theorem MC.zero (a : MC b h g) (e : Q b g = Q b h) :
    h.r ≤ h.m ∧ (h.m < h.l ∨ h.r < h.m) := by
  cases a <;> omega

variable {u v w : Ht}

theorem ACzero (a : MA b h u) (c : MC b u v) (e : Q b v = Q b h) :
    h.m ≤ h.l ∧ h.r ≤ h.m := by
  have ha := a.mono
  have hc := c.mono
  have hz := (c.zero (by omega)).1
  cases a <;> simp only [L,M,R] at hz <;> omega

theorem BACgain (d : MB b h u) (a : MA b u v) (c : MC b v w)
    (small : Q b w < Q b h + 2) : Q b w = Q b h + 1 ∧ gap h = 1 := by
  have hd := d.mono
  have ha := a.mono
  have hc := c.mono
  by_cases eq : Q b u = Q b h
  · have shape : u.l < u.m ∧ u.m ≤ u.r := by
      cases d <;> simp only [L,M,R] <;> omega
    have res : Q b v = Q b u + 1 ∧ v.l ≤ v.m ∧ v.m ≤ v.r := by
      cases a <;> simp only [L,M,R] at * <;> omega
    have := c.zero (by omega)
    omega
  · have hz := ACzero a c (by omega)
    refine ⟨by omega, ?_⟩
    cases d <;> simp only [L,M,R,gap] at hz ⊢ <;> omega

theorem BACbound (d : MB b h u) (a : MA b u v) (c : MC b v w)
    {k : ℕ} (ih : 2*(k : ℤ) ≤ Q b h) : 2*((k+1 : ℕ) : ℤ) ≤ Q b w := by
  by_cases small : Q b w < Q b h + 2
  · obtain ⟨gain, odd⟩ := BACgain d a c small
    have parity : ∃ z : ℤ, Q b h = 2*z + 1 := by
      unfold Q; rw [odd]; exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := parity
    omega
  · omega

def Forward (b : Reading n) : Prop :=
  ∀ k, k < n → Has b (3*k+1) A ∧ Has b (3*k+2) C ∧ Has b (3*k+3) B

def Backward (b : Reading n) : Prop :=
  ∀ k, k < n → Has b (3*k+1) B ∧ Has b (3*k+2) A ∧ Has b (3*k+3) C

theorem Forward.reverse (f : Forward b) : Backward (rev b) := by
  intro k hk
  obtain ⟨a,c,d⟩ := f (n-1-k) (by omega)
  have x := d.reverse
  have y := a.reverse
  have z := c.reverse
  rw [show 3*n+1-(3*(n-1-k)+3) = 3*k+1 by omega] at x
  rw [show 3*n+1-(3*(n-1-k)+1) = 3*k+3 by omega] at y
  rw [show 3*n+1-(3*(n-1-k)+2) = 3*k+2 by omega] at z
  exact ⟨x,z,y⟩

theorem lower (f : Backward b) (k : ℕ) (hk : k ≤ n) :
    ∃ h, Cut b (3*k) h ∧ 2*(k : ℤ) ≤ Q b h := by
  induction k with
  | zero => exact ⟨_, empty b, by have := Qflat b 0; omega⟩
  | succ k ih =>
    obtain ⟨d,a,c⟩ := f k hk
    obtain ⟨h, ch, bound⟩ := ih (by omega)
    obtain ⟨u, cu, du⟩ := moveB ch d
    obtain ⟨v, cv, av⟩ := moveA cu a
    obtain ⟨w, cw, cw'⟩ := moveC cv c
    rw [show 3*(k+1) = 3*k+3 by omega]
    exact ⟨w, cw, BACbound du av cw' bound⟩

theorem upper (f : Forward b) {k : ℕ} (hk : k ≤ n) (c : Cut b (3*k) h) :
    Q b h ≤ 2*(k : ℤ) := by
  obtain ⟨g,d,bound⟩ := lower f.reverse (n-k) (by omega)
  rw [show 3*(n-k) = 3*n-3*k by omega] at d
  rw [d.unique (c.opposite (by omega))] at bound
  have := complement c
  omega

/-- At a triple boundary, equality in the right column forces a flat cut. -/
structure Good (b : Reading n) (k : ℕ) (h : Ht) : Prop where
  l : h.l ≤ k
  m : h.m ≤ k
  r : k ≤ h.r
  q : Q b h = 2*(k : ℤ)
  eq : h.r = k → h.l = k ∧ h.m = k

variable {k : ℕ}

structure AfterA (b : Reading n) (k : ℕ) (u : Ht) : Prop where
  l : u.l ≤ k+1
  m : u.m ≤ k
  r : k ≤ u.r
  q : 2*(k : ℤ) ≤ Q b u
  low : Q b u = 2*(k : ℤ) → u.m < u.l
  eq : u.r = k → u.l = k+1 ∧ u.m = k ∧ (b.atR 0 k).tag = A

theorem afterA (p : Good b k h) (a : MA b h u) : AfterA b k u ∧ u.r = h.r := by
  obtain ⟨hl,hm,hr,hq,he⟩ := p
  cases a with
  | left tag e =>
    refine ⟨⟨by simp only [L]; omega, hm, hr, by omega, ?_, ?_⟩, rfl⟩
    · simp only [L] at *; omega
    · intro r
      obtain ⟨x,y⟩ := he r
      rw [x] at tag
      exact ⟨congrArg Nat.succ x, y, tag⟩
  | middle lt e =>
    refine ⟨⟨by exact Nat.le.step hl, by simp only [M]; omega, hr,
      by omega, ?_, ?_⟩, rfl⟩
    · intro; omega
    · intro r
      have := he r
      omega
  | right lt e => omega

theorem MB.positive (d : MB b v w) (cond : v.m < v.l ∨ v.r ≤ v.m) :
    Q b v < Q b w := by cases d <;> omega

theorem forceRight (p : AfterA b k u) (c : MC b u v) (d : MB b v w)
    (bound : Q b w ≤ 2*(k : ℤ)+2) : v = R u ∧ Q b v = Q b u + 1 := by
  obtain ⟨hl,hm,hr,hq,_,he⟩ := p
  cases c with
  | left lt e =>
    have := d.positive (.inl (by simp only [L]; omega))
    omega
  | middle lt e =>
    obtain ⟨x,y,tag⟩ := he (by omega)
    rw [y,tag,show bit A = 1 by rfl] at e
    have := d.positive (.inr (by simp only [M]; omega))
    omega
  | right e => exact ⟨rfl, by omega⟩

theorem ACBstep (p : Good b k h) (a : MA b h u) (c : MC b u v) (d : MB b v w)
    (bound : Q b w ≤ 2*(k : ℤ)+2) : Good b (k+1) w ∧ h.r < w.r := by
  obtain ⟨pa,r⟩ := afterA p a
  obtain ⟨rfl,inc⟩ := forceRight pa c d bound
  obtain ⟨hl,hm,hr,hq,low,he⟩ := pa
  have qw : Q b w = 2*(k : ℤ)+2 := by
    have := d.mono
    by_cases eq : Q b u = 2*(k : ℤ)
    · have := d.positive (.inl (low eq))
      omega
    · omega
  have tie : u.r = k → u.l = k+1 ∧ u.m = k := fun t => ⟨(he t).1, (he t).2.1⟩
  have tie' : k < u.r ∨ (u.l = k+1 ∧ u.m = k) := by
    by_cases t : u.r = k
    · exact .inr (tie t)
    · exact .inl (by omega)
  cases d <;> simp only [L,M,R] at * <;>
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;> (try dsimp only) <;> omega

theorem allFlat (f : Forward b) (k : ℕ) (hk : k ≤ n) : Cut b (3*k) (flat k) := by
  have aux (i : ℕ) (hi : i ≤ n) :
      ∃ h, Cut b (3*i) h ∧ Good b i h ∧
        (h.r = i → ∀ j, j ≤ i → Cut b (3*j) (flat j)) := by
    induction i with
    | zero =>
      refine ⟨_, empty b, ⟨by exact Nat.le_refl _, by exact Nat.le_refl _,
        Nat.le_refl _, Qflat b 0, fun _ => ⟨rfl,rfl⟩⟩, ?_⟩
      intro _ j hj
      obtain rfl : j = 0 := by omega
      exact empty b
    | succ i ih =>
      obtain ⟨h,ch,p,prev⟩ := ih (by omega)
      obtain ⟨a,c,d⟩ := f i hi
      obtain ⟨u,cu,au⟩ := moveA ch a
      obtain ⟨v,cv,cv'⟩ := moveC cu c
      obtain ⟨w,cw,dw⟩ := moveB cv d
      rw [show 3*i+1+1+1 = 3*(i+1) by omega] at cw
      have bnd := upper f hi cw
      obtain ⟨pw,growth⟩ := ACBstep p au cv' dw (by omega)
      refine ⟨w,cw,pw,fun eq j hj => ?_⟩
      by_cases old : j ≤ i
      · have := p.r
        exact prev (by omega) j old
      · obtain ⟨el,em⟩ := pw.eq eq
        have ew : w = flat (i+1) := by
          cases w
          simp only at el em eq
          simp [flat,el,em,eq]
        rw [show j = i+1 by omega, ← ew]
        exact cw
  obtain ⟨h,ch,p,prev⟩ := aux n (by omega)
  have hr : h.r ≤ n := (ch 2).1
  exact prev (Nat.le_antisymm hr p.r) k hk

/-! From the actual rank points to the reading. -/

abbrev Slot (n : ℕ) := Fin 3 × Fin n

def X (n : ℕ) (j : Fin 3) (i : ℕ) : ℕ :=
  if j = 0 then i+1 else if j = 1 then 2*n-i else 2*n+i+1

def Y (j : Fin 3) (i : ℕ) : ℕ :=
  if j = 0 then 3*i+1 else if j = 1 then 3*i+3 else 3*i+2

def kind (j : Fin 3) : Kind := if j = 0 then A else if j = 1 then B else C

def point (s : Slot n) : ℕ × ℕ := (X n s.1 s.2.val, Y s.1 s.2.val)
def Points (n : ℕ) := {p : ℕ × ℕ // ∃ s : Slot n, point s = p}

/-- Explicit description using the paper's one-based row index. -/
theorem points_iff (p : ℕ × ℕ) :
    (∃ s : Slot n, point s = p) ↔
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧
      ((i,3*i-2) = p ∨ (2*n+1-i,3*i) = p ∨ (2*n+i,3*i-1) = p) := by
  constructor
  · rintro ⟨⟨j,i⟩,rfl⟩
    refine ⟨i.val+1,by omega,by omega,?_⟩
    rcases cols j with rfl|rfl|rfl <;> simp [point,X,Y] <;> omega
  · rintro ⟨i,lo,hi,hp⟩
    let r : Fin n := ⟨i-1,by omega⟩
    rcases hp with rfl|rfl|rfl
    · exact ⟨(0,r), by simp [point,X,Y,r]; omega⟩
    · exact ⟨(1,r), by simp [point,X,Y,r]; omega⟩
    · exact ⟨(2,r), by simp [point,X,Y,r]; omega⟩

theorem y_inj {s t : Slot n} (e : (point s).2 = (point t).2) : s = t := by
  obtain ⟨j,i⟩ := s
  obtain ⟨d,r⟩ := t
  rcases cols j with rfl|rfl|rfl <;> rcases cols d with rfl|rfl|rfl <;>
    simp [point,Y] at e ⊢ <;> omega

theorem x_inj {s t : Slot n} (e : (point s).1 = (point t).1) : s = t := by
  obtain ⟨j,i⟩ := s
  obtain ⟨d,r⟩ := t
  rcases cols j with rfl|rfl|rfl <;> rcases cols d with rfl|rfl|rfl <;>
    simp [point,X] at e ⊢ <;> omega

theorem y_range (s : Slot n) : 3*s.2.val < (point s).2 ∧ (point s).2 ≤ 3*s.2.val+3 := by
  obtain ⟨j,i⟩ := s
  rcases cols j with rfl|rfl|rfl <;> simp [point,Y]

theorem x_range (s : Slot n) : 1 ≤ (point s).1 ∧ (point s).1 ≤ 3*n := by
  obtain ⟨j,i⟩ := s
  rcases cols j with rfl|rfl|rfl <;> simp [point,X] <;> omega

def place (s : Slot n) : Points n := ⟨point s,s,rfl⟩

theorem place_bijective : Function.Bijective (place (n:=n)) := by
  constructor
  · intro s t e
    exact y_inj (congrArg (fun p : Points n => p.val.2) e)
  · rintro ⟨p,s,rfl⟩
    exact ⟨s,rfl⟩

noncomputable def canonical (n : ℕ) : Slot n ≃ Points n :=
  Equiv.ofBijective place place_bijective

def Stable (f : Slot n ≃ Points n) : Prop :=
  (∀ (i : Fin n) (j d : Fin 3), j < d → (f (j,i)).val.1 < (f (d,i)).val.1) ∧
  (∀ (j : Fin 3) (i r : Fin n), i < r → (f (j,i)).val.2 < (f (j,r)).val.2)

theorem x_sorted (i : Fin n) (j d : Fin 3) :
    X n j i.val < X n d i.val ↔ j < d := by
  have shape (c : Fin 3) :
      (c.val = 0 ∧ X n c i.val = i.val+1) ∨
      (c.val = 1 ∧ X n c i.val = 2*n-i.val) ∨
      (c.val = 2 ∧ X n c i.val = 2*n+i.val+1) := by
    rcases cols c with rfl|rfl|rfl
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inr ⟨rfl,rfl⟩)
  have := shape j
  have := shape d
  omega

theorem canonical_stable (n : ℕ) : Stable (canonical n) := by
  constructor
  · exact fun i j d h => (x_sorted i j d).mpr h
  · intro j i r h
    change Y j i.val < Y j r.val
    rcases cols j with rfl|rfl|rfl <;> simp [Y] <;> omega

def entry (s : Slot n) : Entry := ⟨(point s).2, kind s.1⟩

theorem edge_of_x {s t : Slot n} (lt : (point s).1 < (point t).1) :
    Edge (entry s) (entry t) := by
  obtain ⟨j,i⟩ := s
  obtain ⟨d,r⟩ := t
  rcases cols j with rfl|rfl|rfl <;> rcases cols d with rfl|rfl|rfl <;>
    simp [Edge,entry,point,kind,X,Y] at lt ⊢ <;> omega

variable {f : Slot n ≃ Points n}

noncomputable def label (f : Slot n ≃ Points n) : Slot n ≃ Slot n :=
  f.trans (canonical n).symm

theorem recover (f : Slot n ≃ Points n) (s : Slot n) :
    point (label f s) = (f s).val :=
  congrArg (fun p : Points n => p.val) ((canonical n).apply_symm_apply (f s))

noncomputable def cell (f : Slot n ≃ Points n) (j : Col) (i : ℕ) : Entry :=
  if h : i < n then entry (label f (j,⟨i,h⟩)) else ⟨0,A⟩

theorem cell_eq (hi : k < n) :
    cell f j k = entry (label f (j,⟨k,hi⟩)) := by simp [cell,hi]

noncomputable def read (hf : Stable f) : Reading n where
  atR := cell f
  bounds j i hi := by
    rw [cell_eq hi]
    have := y_range (label f (j,⟨i,hi⟩))
    simp only [entry]
    omega
  vert j i r lt hr := by
    have hi : i < n := by omega
    rw [cell_eq hi, cell_eq hr]
    simp only [entry,recover]
    exact hf.2 j _ _ lt
  uniq j i d r hi hr e := by
    rw [cell_eq hi, cell_eq hr] at e
    simp only [entry] at e
    have eq := (label f).injective (y_inj e)
    exact ⟨congrArg Prod.fst eq, congrArg (fun s : Slot n => s.2.val) eq⟩
  horiz i hi := by
    have row (j d : Col) (lt : j < d) : Edge (cell f j i) (cell f d i) := by
      rw [cell_eq hi, cell_eq hi]
      apply edge_of_x
      rw [recover,recover]
      exact hf.1 _ _ _ lt
    exact ⟨row 0 1 (by decide), row 1 2 (by decide)⟩

theorem read_forward (hf : Stable f) : Forward (read hf) := by
  intro i hi
  have get (j : Fin 3) : Has (read hf) (Y j i) (kind j) := by
    obtain ⟨⟨d,r⟩,e⟩ := (label f).surjective (j,⟨i,hi⟩)
    refine ⟨d,r.val,r.isLt,?_⟩
    change (cell f d r.val).y = _ ∧ (cell f d r.val).tag = _
    rw [cell_eq r.isLt]
    change (entry (label f (d,r))).y = _ ∧ (entry (label f (d,r))).tag = _
    rw [e]
    exact ⟨rfl,rfl⟩
  exact ⟨get 0,get 2,get 1⟩

theorem row_forced (hf : Stable f) (i : Fin n) (j : Fin 3) :
    (label f (j,i)).2 = i := by
  have before := (allFlat (read_forward hf) i.val (by omega) j).2 i.val i.isLt
  have after := (allFlat (read_forward hf) (i.val+1) i.isLt j).2 i.val i.isLt
  simp only [read, cell_eq i.isLt, entry, flat, Ht.get, ite_self] at before after
  change (point (label f (j,i))).2 ≤ 3*i.val ↔ i.val < i.val at before
  change (point (label f (j,i))).2 ≤ 3*(i.val+1) ↔ i.val < i.val+1 at after
  have := y_range (label f (j,i))
  apply Fin.ext
  omega

theorem stable_unique (hf : Stable f) : f = canonical n := by
  apply Equiv.ext
  rintro ⟨j,i⟩
  have same (d : Fin 3) : point (label f (d,i)) = point ((label f (d,i)).1,i) :=
    congrArg point (Prod.ext rfl (row_forced hf i d))
  have inc (d e : Fin 3) (lt : d < e) :
      (label f (d,i)).1 < (label f (e,i)).1 := by
    have h := hf.1 i d e lt
    rw [← recover, ← recover, same d, same e] at h
    exact (x_sorted i _ _).mp h
  have h₁ := inc 0 1 (by decide)
  have h₂ := inc 1 2 (by decide)
  have eq : (label f (j,i)).1 = j := by
    rcases cols j with rfl|rfl|rfl <;> omega
  apply Subtype.ext
  rw [← recover, same j, eq]
  rfl

/-- McDonough–Reitebuch–Skrodzki, Conjecture 5.11, with the proposed witness. -/
theorem conjecture_5_11 (n : ℕ) (_hn : 1 ≤ n) :
    ∃! f : Slot n ≃ Points n, Stable f :=
  ⟨canonical n, canonical_stable n, fun _ hf => stable_unique hf⟩

/-- Each coordinate is a permutation of the ranks 1 through 3n. -/
def Ranked (n : ℕ) (axis : ℕ × ℕ → ℕ) : Prop :=
  (∀ p : Points n, 1 ≤ axis p.val ∧ axis p.val ≤ 3*n) ∧
  ∀ a : ℕ, 1 ≤ a → a ≤ 3*n → ∃! p : Points n, axis p.val = a

theorem ranked_of_labels (axis : ℕ × ℕ → ℕ)
    (bounds : ∀ s : Slot n, 1 ≤ axis (point s) ∧ axis (point s) ≤ 3*n)
    (inj : ∀ {s t : Slot n}, axis (point s) = axis (point t) → s = t)
    (surj : ∀ a : ℕ, 1 ≤ a → a ≤ 3*n → ∃ s : Slot n, axis (point s) = a) :
    Ranked n axis := by
  constructor
  · rintro ⟨p,s,rfl⟩
    exact bounds s
  · intro a lo hi
    obtain ⟨s,e⟩ := surj a lo hi
    refine ⟨place s,e,?_⟩
    rintro ⟨p,t,rfl⟩ ht
    have eq : t = s := inj (ht.trans e.symm)
    subst t
    rfl

theorem x_ranked (n : ℕ) : Ranked n Prod.fst := by
  refine ranked_of_labels _ x_range (fun h => x_inj h) ?_
  intro a lo hi
  by_cases ha : a ≤ n
  · exact ⟨(0,⟨a-1,by omega⟩), by simp [point,X]; omega⟩
  by_cases hb : a ≤ 2*n
  · exact ⟨(1,⟨2*n-a,by omega⟩), by simp [point,X]; omega⟩
  · exact ⟨(2,⟨a-2*n-1,by omega⟩), by simp [point,X]; omega⟩

theorem y_ranked (n : ℕ) : Ranked n Prod.snd := by
  refine ranked_of_labels _ (fun s => by have := y_range s; omega) (fun h => y_inj h) ?_
  intro a lo hi
  let i : Fin n := ⟨(a-1)/3, by omega⟩
  have cases : a = 3*i.val+1 ∨ a = 3*i.val+2 ∨ a = 3*i.val+3 := by
    dsimp [i]; omega
  rcases cases with e|e|e
  · exact ⟨(0,i), e.symm⟩
  · exact ⟨(2,i), e.symm⟩
  · exact ⟨(1,i), e.symm⟩

/-- Existential point-set formulation, with all rank and order conditions explicit. -/
theorem unique_rank_grid (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℕ × ℕ → Prop,
      (∀ p : {p // P p}, 1 ≤ p.val.1 ∧ p.val.1 ≤ 3*n ∧ 1 ≤ p.val.2 ∧ p.val.2 ≤ 3*n) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ 3*n → ∃! p : {p // P p}, p.val.1 = a) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ 3*n → ∃! p : {p // P p}, p.val.2 = a) ∧
      ∃! f : (Fin 3 × Fin n) ≃ {p // P p},
        (∀ (i : Fin n) (j d : Fin 3), j < d → (f (j,i)).val.1 < (f (d,i)).val.1) ∧
        (∀ (j : Fin 3) (i r : Fin n), i < r → (f (j,i)).val.2 < (f (j,r)).val.2) := by
  refine ⟨fun p => ∃ s : Slot n, point s = p, ?_, (x_ranked n).2, (y_ranked n).2,
    conjecture_5_11 n hn⟩
  intro p
  exact ⟨((x_ranked n).1 p).1, ((x_ranked n).1 p).2, (y_ranked n).1 p⟩

#print axioms points_iff
#print axioms allFlat
#print axioms conjecture_5_11
#print axioms unique_rank_grid
end Neighborhood
