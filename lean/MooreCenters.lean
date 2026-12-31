import Init

set_option autoImplicit false
set_option warningAsError true

namespace MooreCenters

universe u

/-- Sum a natural-valued count over a list of incidences. -/
def total {V : Type u} : List V → (V → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + total xs f

section Lists

variable {V : Type u}

theorem total_append (xs ys : List V) (f : V → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

theorem total_flatten (ls : List (List V)) (f : V → Nat) :
    total ls (fun l => total l f) = total ls.flatten f := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    change total l f + total ls (fun t => total t f) = total (l ++ ls.flatten) f
    rw [ih, total_append]

theorem total_perm {xs ys : List V} (p : xs.Perm ys) (f : V → Nat) :
    total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [total, ih]
  | swap x y l => simp only [total]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem total_lower (xs : List V) (f : V → Nat) (m : Nat)
    (h : ∀ a ∈ xs, m ≤ f a) : xs.length * m ≤ total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (List.mem_cons.mpr (.inl rfl))
    have ht := ih (fun a ha => h a (List.mem_cons.mpr (.inr ha)))
    have len : (x :: xs).length * m = xs.length * m + m := Nat.succ_mul _ _
    rw [len, total]
    omega

/-- Retain the exact contribution of one designated entry. -/
theorem total_one (xs : List V) (f : V → Nat) (m : Nat)
    (h : ∀ a ∈ xs, m ≤ f a) (a : V) (ha : a ∈ xs) :
    xs.length * m + f a ≤ total xs f + m := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have hx := h x (List.mem_cons.mpr (.inl rfl))
    have ht : ∀ z ∈ xs, m ≤ f z := fun z hz => h z (List.mem_cons.mpr (.inr hz))
    have len : (x :: xs).length * m = xs.length * m + m := Nat.succ_mul _ _
    rw [len, total]
    rcases List.mem_cons.mp ha with e | e
    · subst a
      have := total_lower xs f m ht
      omega
    · have := ih ht e
      omega

/-- Retain the exact contributions of two distinct entries. -/
theorem total_two (xs : List V) (f : V → Nat) (m : Nat)
    (h : ∀ a ∈ xs, m ≤ f a) (a z : V) (ha : a ∈ xs) (hz : z ∈ xs) (hne : a ≠ z) :
    xs.length * m + f a + f z ≤ total xs f + 2 * m := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    have hx := h x (List.mem_cons.mpr (.inl rfl))
    have ht : ∀ v ∈ xs, m ≤ f v := fun v hv => h v (List.mem_cons.mpr (.inr hv))
    have len : (x :: xs).length * m = xs.length * m + m := Nat.succ_mul _ _
    rw [len, total]
    rcases List.mem_cons.mp ha with ea | ea
    · subst a
      have hz' := (List.mem_cons.mp hz).resolve_left (Ne.symm hne)
      have := total_one xs f m ht z hz'
      omega
    · rcases List.mem_cons.mp hz with ez | ez
      · subst z
        have := total_one xs f m ht a ea
        omega
      · have := ih ht ea ez
        omega

/-- A singleton in the list of other members corresponds to a two-member block. -/
def singletonWeight (l : List V) : Nat := if l.length = 1 then 1 else 0

theorem block_total (ls : List (List V)) (h : ∀ l ∈ ls, 1 ≤ l.length) :
    2 * ls.length ≤ total ls List.length + total ls singletonWeight := by
  induction ls with
  | nil => exact Nat.le_refl 0
  | cons l ls ih =>
    have hp := h l (List.mem_cons.mpr (.inl rfl))
    have ht := ih (fun t hmem => h t (List.mem_cons.mpr (.inr hmem)))
    have hl : 2 ≤ l.length + singletonWeight l := by
      unfold singletonWeight
      split <;> omega
    simp only [List.length_cons, total]
    omega

theorem singleton_of_pos (ls : List (List V)) (h : 0 < total ls singletonWeight) :
    ∃ l ∈ ls, l.length = 1 := by
  induction ls with
  | nil => simp [total] at h
  | cons l ls ih =>
    by_cases hl : l.length = 1
    · exact ⟨l,List.mem_cons.mpr (.inl rfl),hl⟩
    · have w : singletonWeight l = 0 := ite_eq_right hl
      rw [total, w, Nat.zero_add] at h
      obtain ⟨t,ht,he⟩ := ih h
      exact ⟨t,List.mem_cons.mpr (.inr ht),he⟩

theorem total_upper_one (xs : List V) (f : V → Nat) (h : ∀ x, f x ≤ 1) :
    total xs f ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have := h x
    rw [total, List.length_cons]
    omega

theorem total_ones (xs : List V) (f : V → Nat) (h : ∀ x, f x = 1) :
    total xs f = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total, h x, ih, List.length_cons, Nat.add_comm]

theorem cover (xs : List V) (f : V → Nat) :
    xs.length ≤ total xs f + total xs (fun z => 1 - f z) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.length_cons, total]
    omega

theorem simple_cost (xs : List V) (f : V → Nat) (h : ∀ a, f a ≤ 2) :
    2 * total xs (fun a => f a - 1) ≤ total xs f := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have := h x
    simp only [total]
    omega

theorem list_two {xs : List V} (h : xs.length = 2) : ∃ a z, xs = [a,z] := by
  cases xs with
  | nil => simp at h
  | cons a xs =>
    cases xs with
    | nil => simp at h
    | cons z xs =>
      cases xs with
      | nil => exact ⟨a,z,rfl⟩
      | cons t ts => simp only [List.length_cons] at h; omega

theorem third_impossible {xs : List V} (h : xs.length = 2)
    {a z v : V} (ha : a ∈ xs) (hz : z ∈ xs) (hv : v ∈ xs) (hne : a ≠ z) :
    v = a ∨ v = z := by
  obtain ⟨p,r,rfl⟩ := list_two h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hz hv
  rcases ha with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | exact False.elim (hne rfl) | exact hv | exact hv.elim Or.inr Or.inl

end Lists

/-- The path count is 1 + D, with the diagonal normalized to one. -/
def Simple {V : Type u} (paths : V → V → Nat) (x : V) : Prop :=
  ∀ y, paths x y ≤ 2

/--
Data on the noncenters. Each block through x is listed with x removed.
The residual list in packing comprises the vertices outside those lists.
The list far records nonadjacent endpoints of two-step paths in H, once
per endpoint. The count tri is the number of triangles at a vertex.
-/
structure Counts (V : Type u) (d b : Nat) where
  vertices : List V
  size : vertices.length = b
  start : V
  near : V → List V
  blocks : V → List (List V)
  far : V → List V
  paths : V → V → Nat
  k : V → Nat
  q : V → Nat
  s : V → Nat
  tri : V → Nat
  triangles : Nat
  degree : ∀ x, k x = (near x).length
  minimum : ∀ x, 2 ≤ k x
  adjacent : ∀ x y, y ∈ near x → x ∈ near y
  symmetric : ∀ x y, paths x y = paths y x
  positive : ∀ x, ∃ y, 2 ≤ paths x y
  twoStep : ∀ x, q x = total (near x) (fun a => k a - 1)
  centers : ∀ x, k x + (blocks x).length = d
  routes : ∀ x, 1 + k x + q x + total (blocks x) List.length = b
  balance : ∀ x, ∀ l ∈ blocks x, ∀ y,
    paths x y + total l (fun z => paths z y) = 1 + l.length
  packing : ∀ x, ∃ rest : List V, ((blocks x).flatten ++ rest).Perm vertices
  deficits : ∀ x, s x = total vertices (fun z => 1 - paths z x)
  excess : ∀ x, s x = 2 * tri x + total (far x) (fun z => paths x z - 1)
  costs : ∀ x, q x = 2 * tri x + total (far x) (paths x)
  incidence : total vertices tri = 3 * triangles
  triangle : ∀ x, 0 < tri x → ∃ a z,
    a ∈ near x ∧ z ∈ near x ∧ a ≠ z ∧ z ∈ near a ∧
    2 ≤ paths x a ∧ 2 ≤ paths x z ∧ 2 ≤ paths a z
  edgeIncidence : ∀ x, total (near x) (fun a => paths x a - 1) = 2 * tri x
  wedge : ∀ x a z, near x = [a,z] → s x + 1 = paths a z + tri x

namespace Counts

variable {V : Type u} {d b : Nat} (G : Counts V d b)

include G

theorem q_lower (m : Nat) (hm : ∀ v, m + 1 ≤ G.k v) (x : V) :
    G.k x * m ≤ G.q x := by
  rw [G.degree, G.twoStep]
  exact total_lower (G.near x) (fun v => G.k v - 1) m
    (fun a _ => by have := hm a; omega)

theorem q_one (m : Nat) (hm : ∀ v, m + 1 ≤ G.k v) (x a : V) (ha : a ∈ G.near x) :
    G.k x * m + (G.k a - 1) ≤ G.q x + m := by
  rw [G.degree x, G.twoStep]
  exact total_one (G.near x) (fun v => G.k v - 1) m
    (fun z _ => by have := hm z; omega) a ha

theorem q_pair (x a z : V) (ha : a ∈ G.near x) (hz : z ∈ G.near x) (hne : a ≠ z) :
    G.k x + G.k a + G.k z ≤ G.q x + 4 := by
  have t := total_two (G.near x) (fun v => G.k v - 1) 1
    (fun v _ => by have := G.minimum v; omega) a z ha hz hne
  rw [← G.degree x, ← G.twoStep x, Nat.mul_one] at t
  omega

theorem k_le_q (x : V) : G.k x ≤ G.q x := by
  have t := G.q_lower 1 G.minimum x
  rw [Nat.mul_one] at t
  exact t

theorem block_nonempty (x : V) (l : List V) (hl : l ∈ G.blocks x) : 1 ≤ l.length := by
  cases l with
  | nil =>
    obtain ⟨y,hy⟩ := G.positive x
    have h := G.balance x [] hl y
    simp only [total, List.length_nil] at h
    omega
  | cons a l => rw [List.length_cons]; omega

theorem q_upper (x : V) : G.q x + d + 1 ≤ b := by
  have t := total_lower (G.blocks x) List.length 1 (G.block_nonempty x)
  rw [Nat.mul_one] at t
  have := G.centers x
  have := G.routes x
  omega

/-- The other inequality in (2), with no truncated subtraction. -/
theorem pairs (x : V) :
    2 * d + 1 + G.q x ≤ b + G.k x + total (G.blocks x) singletonWeight := by
  have := block_total (G.blocks x) (G.block_nonempty x)
  have := G.centers x
  have := G.routes x
  omega

theorem simple (hb : b ≤ 2 * d) (x : V) : Simple G.paths x := by
  have := G.pairs x
  have := G.k_le_q x
  obtain ⟨l,hl,he⟩ := singleton_of_pos (G.blocks x) (by omega)
  intro y
  have := G.balance x l hl y
  omega

/-- The positive-entry inequality (3), including multiplicity. -/
theorem charge (x y : V) : (d - G.k y) * (G.paths x y - 1) ≤ G.s x := by
  let f := fun z => 1 - G.paths z x
  have per : ∀ l ∈ G.blocks y, G.paths x y - 1 ≤ total l f := by
    intro l hl
    have t := cover l (fun z => G.paths z x)
    have e := G.balance y l hl x
    rw [G.symmetric y x] at e
    unfold f
    omega
  have t := total_lower (G.blocks y) (fun l => total l f) (G.paths x y - 1) per
  rw [total_flatten] at t
  obtain ⟨rest,p⟩ := G.packing y
  have e := total_perm p f
  rw [total_append] at e
  have hs : G.s x = total G.vertices f := G.deficits x
  have n : d - G.k y = (G.blocks y).length := by have := G.centers y; omega
  rw [n]
  omega

theorem partner (x y : V) (h : 2 ≤ G.paths x y) : d ≤ G.s x + G.k y := by
  have h1 : 1 ≤ G.paths x y - 1 := by omega
  have t := Nat.mul_le_mul_left (d - G.k y) h1
  rw [Nat.mul_one] at t
  have := G.charge x y
  omega

theorem edgeCount (x : V) (h : Simple G.paths x) : 2 * G.tri x ≤ G.k x := by
  rw [← G.edgeIncidence x, G.degree x]
  exact total_upper_one (G.near x) (fun v => G.paths x v - 1)
    (fun v => by have := h v; omega)

theorem spare (x : V) (h : 2 * G.tri x < G.k x) :
    ∃ v ∈ G.near x, G.paths x v ≤ 1 := by
  apply Classical.byContradiction
  intro bad
  have paid : ∀ v ∈ G.near x, 1 ≤ G.paths x v - 1 := by
    intro v hv
    have ne : ¬ G.paths x v ≤ 1 := fun t => bad ⟨v,hv,t⟩
    omega
  have t := total_lower (G.near x) (fun v => G.paths x v - 1) 1 paid
  rw [Nat.mul_one, G.edgeIncidence x, ← G.degree x] at t
  omega

theorem simple_bound (hb : b ≤ 2 * d) (x : V) :
    2 * G.s x ≤ G.q x + 2 * G.tri x := by
  have := simple_cost (G.far x) (G.paths x) (G.simple hb x)
  rw [G.excess x, G.costs x]
  omega

theorem row_bound (hb : b ≤ 2 * d) (x : V) :
    2 * G.s x ≤ G.q x + G.k x := by
  have := G.simple_bound hb x
  have := G.edgeCount x (G.simple hb x)
  omega

theorem two_bound (hb : b ≤ 2 * d) (x : V) (hx : G.k x = 2) :
    G.s x ≤ G.tri x + 1 ∧ G.s x ≤ 2 := by
  obtain ⟨a,z,h⟩ := list_two ((G.degree x).symm.trans hx)
  have := G.wedge x a z h
  have := G.simple hb a z
  have := G.edgeCount x (G.simple hb x)
  constructor <;> omega

theorem all_single (h : ∀ x, G.tri x = 1) : b = 3 * G.triangles := by
  exact G.size.symm.trans ((total_ones G.vertices G.tri h).symm.trans G.incidence)

/-- At degree four, seven noncenters would each be on one triangle. -/
theorem four (hd : d = 4) : 8 ≤ b := by
  apply Classical.byContradiction
  intro bad
  have hb : b ≤ 2 * d := by omega
  have deg : ∀ x, G.k x = 2 := by
    intro x
    have := G.minimum x
    have := G.k_le_q x
    have := G.q_upper x
    omega
  have tr : ∀ x, G.tri x = 1 := by
    intro x
    obtain ⟨y,hy⟩ := G.positive x
    have := G.partner x y hy
    have := deg y
    have := (G.two_bound hb x (deg x)).1
    have := G.edgeCount x (G.simple hb x)
    have := deg x
    omega
  have := G.all_single tr
  have := G.q_upper G.start
  have := G.k_le_q G.start
  have := deg G.start
  omega

/-- A degree-two vertex outside triangles would force a triangle at its
partner, between two other vertices of degree two. -/
theorem two_triangle (hd : 5 ≤ d) (hb : b ≤ 2 * d) (x : V) (hx : G.k x = 2) :
    0 < G.tri x := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨y,hy⟩ := G.positive x
  have sx := (G.two_bound hb x hx).1
  have forward := G.partner x y hy
  have reverse := G.partner y x (by rw [G.symmetric y x]; exact hy)
  have qy := G.q_upper y
  have sy := G.simple_bound hb y
  have ty : 0 < G.tri y := by omega
  have small : ∀ v ∈ G.near y, G.k v = 2 := by
    intro v hv
    have t := G.q_one 1 G.minimum y v hv
    rw [Nat.mul_one] at t
    have := G.minimum v
    omega
  obtain ⟨a,z,ha,hz,_,_,_,_,haz⟩ := G.triangle y ty
  have := (G.two_bound hb a (small a ha)).2
  have := small z hz
  have := G.partner a z haz
  omega

theorem two_edge (hd : 5 ≤ d) (hb : b ≤ 2 * d) (x : V) (hx : G.k x = 2)
    (v : V) (hv : v ∈ G.near x) : 2 ≤ G.paths x v := by
  obtain ⟨a,z,ha,hz,hne,_,pa,pz,_⟩ := G.triangle x (G.two_triangle hd hb x hx)
  rcases third_impossible ((G.degree x).symm.trans hx) ha hz hv hne with e | e
  · rw [e]
    exact pa
  · rw [e]
    exact pz

/-- The only possible triangle at a degree-two vertex has d = 5 and
two degree-three neighbors. A spare edge then gives a contradiction. -/
theorem min_three (hd : 5 ≤ d) (hb : b ≤ 2 * d) (x : V) : 3 ≤ G.k x := by
  apply Classical.byContradiction
  intro bad
  have hx : G.k x = 2 := by have := G.minimum x; omega
  obtain ⟨a,z,ha,hz,hne,hza,pa,pz,paz⟩ := G.triangle x (G.two_triangle hd hb x hx)
  have := (G.two_bound hb x hx).2
  have := G.partner x a pa
  have := G.partner x z pz
  have := G.q_pair x a z ha hz hne
  have := G.q_upper x
  have ka : G.k a = 3 := by omega
  have := G.edgeCount a (G.simple hb a)
  obtain ⟨v,hv,pv⟩ := G.spare a (by omega)
  have distinct : z ≠ v := by
    intro e
    rw [e] at paz
    omega
  have := G.q_pair a z v hza hv distinct
  have := G.q_upper a
  have := G.minimum v
  have kv : G.k v = 2 := by omega
  have t := G.two_edge hd hb v kv a (G.adjacent a v hv)
  rw [G.symmetric v a] at t
  omega

/-- If every degree were at least four, q would dominate three times
the degree. Apply that estimate at both ends of a positive pair. -/
theorem exists_three (hd : 5 ≤ d) (hb : b ≤ 2 * d) : ∃ x, G.k x = 3 := by
  apply Classical.byContradiction
  intro bad
  have large : ∀ x, 3 + 1 ≤ G.k x := by
    intro x
    have ne : G.k x ≠ 3 := fun e => bad ⟨x,e⟩
    have := G.min_three hd hb x
    omega
  obtain ⟨y,hy⟩ := G.positive G.start
  have := G.q_lower 3 large G.start
  have := G.q_lower 3 large y
  have := G.q_upper G.start
  have := G.q_upper y
  have := G.row_bound hb G.start
  have := G.partner G.start y hy
  omega

/-- A cubic vertex needs a triangle as soon as d is at least seven.
At nine both other vertices of this triangle would have degree four. -/
theorem cubic (hd : 5 ≤ d) (hb : b ≤ 2 * d) (x : V) (hx : G.k x = 3) :
    7 ≤ d ∧ d ≤ 8 ∧ G.tri x = 1 := by
  have min3 := G.min_three hd hb
  obtain ⟨y,hy⟩ := G.positive x
  have := G.q_lower 2 min3 x
  have := G.q_lower 2 min3 y
  have := G.q_upper x
  have := G.q_upper y
  have := G.partner x y hy
  have := G.edgeCount x (G.simple hb x)
  have := G.simple_bound hb x
  have tx : G.tri x = 1 := by omega
  refine ⟨by omega, ?_, tx⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,z,_,_,_,hza,pa,pz,_⟩ := G.triangle x (by omega)
  have := G.partner x a pa
  have := G.partner x z pz
  have := G.q_one 2 min3 a z hza
  have := G.q_upper a
  omega

theorem noncenters (hd : 5 ≤ d) : 2 * d + 1 ≤ b := by
  apply Classical.byContradiction
  intro bad
  have hb : b ≤ 2 * d := by omega
  obtain ⟨x,hx⟩ := G.exists_three hd hb
  obtain ⟨lo,hi,tx⟩ := G.cubic hd hb x hx
  have regular : ∀ v, G.k v = 3 := by
    intro v
    have := G.min_three hd hb v
    have := G.q_lower 2 (G.min_three hd hb) v
    have := G.q_upper v
    omega
  have := G.all_single (fun v => (G.cubic hd hb v (regular v)).2.2)
  obtain ⟨y,hy⟩ := G.positive x
  have := G.partner x y hy
  have := regular y
  have := G.simple_bound hb x
  have := G.q_upper x
  have := G.q_lower 2 (G.min_three hd hb) x
  omega

theorem centers_bound (hd : 5 ≤ d) (c : Nat) (order : c + b = d * d + 1) :
    c ≤ d * d - 2 * d := by
  have := G.noncenters hd
  omega

end Counts

end MooreCenters
