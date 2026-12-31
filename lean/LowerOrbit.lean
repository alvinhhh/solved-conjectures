import Init

/-! Total transformations separating the two lower bounds for Otto conjugacy.
Every vertex is a component name, a ray position, and a finite list. A list
which fails a descent test is attached directly to the next ray vertex.
Consequently the carrier does not depend on the code. -/

noncomputable section
open scoped Classical

namespace LowerOrbit

universe u v w

def Hom {X : Type u} (a b : X → X) (g : X → X) : Prop :=
  ∀ x, g (a x) = b (g x)

def Otto {X : Type u} (a b : X → X) : Prop :=
  (∃ g, Hom a b g) ∧ (∃ h, Hom b a h)

def walk {X : Type u} (a : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => a (walk a x n)

def Connected {X : Type u} (a : X → X) : Prop :=
  ∀ x y, ∃ m n, walk a x m = walk a y n

def NoPast {X : Type u} (a : X → X) : Prop :=
  WellFounded (fun x y => a x = y)

private theorem walk_add {X : Type u} (a : X → X) (x : X) (m n : Nat) :
    walk a x (m+n) = walk a (walk a x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg a ih

private theorem hom_walk {X : Type u} {a b g : X → X} (h : Hom a b g)
    (x : X) (n : Nat) : g (walk a x n) = walk b (g x) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h (walk a x n)).trans (congrArg b ih)

/-- A common alphabet suffices when each strict initial segment can be listed
using that alphabet. Repetitions and out-of-segment entries are harmless. -/
structure Atlas (L : Type u) (A : Type v) where
  ord : WellFoundedRelation L
  pick : L → A → L
  covers : ∀ x y, ord.rel x y → ∃ a, pick y a = x

variable {L : Type u} {A : Type v} {I : Type w}

structure Ray (d : Atlas L A) where
  val : Nat → L
  grows : ∀ i, d.ord.rel (val i) (val (i+1))

abbrev Space (I : Type w) (A : Type v) := I × Nat × List A

section Forest

variable {d : Atlas L A}

def level (s : Ray d) (n : Nat) : List A → L
  | [] => s.val n
  | a :: t =>
    let y := level s n t
    if d.ord.rel (d.pick y a) y then d.pick y a else s.val n

def rank (S : I → Ray d) (x : Space I A) : L :=
  level (S x.1) x.2.1 x.2.2

def mapOf (S : I → Ray d) : Space I A → Space I A
  | (i, n, []) => (i, n+1, [])
  | (i, n, a :: t) =>
    let y := level (S i) n t
    if d.ord.rel (d.pick y a) y then (i, n, t) else (i, n+1, [])

private theorem rises (S : I → Ray d) (x : Space I A) :
    d.ord.rel (rank S x) (rank S (mapOf S x)) := by
  obtain ⟨i, n, t⟩ := x
  cases t with
  | nil => exact (S i).grows n
  | cons a t =>
    by_cases h : d.ord.rel (d.pick (level (S i) n t) a) (level (S i) n t)
    · simpa only [rank, mapOf, level, ite_eq_left h] using h
    · simpa only [rank, mapOf, level, ite_eq_right h] using (S i).grows n

theorem noPast (S : I → Ray d) : NoPast (mapOf S) := by
  apply Subrelation.wf (r := InvImage d.ord.rel (rank S)) _ (InvImage.wf _ d.ord.wf)
  intro x y e
  subst y
  exact rises S x

private theorem attain (S : I → Ray d) (x : Space I A) (z : L)
    (hz : d.ord.rel z (rank S x)) :
    ∃ y, mapOf S y = x ∧ rank S y = z := by
  obtain ⟨i, n, t⟩ := x
  change d.ord.rel z (level (S i) n t) at hz
  obtain ⟨a, ha⟩ := d.covers z _ hz
  refine ⟨(i, n, a :: t), ?_, ?_⟩
  · simp only [mapOf, ha, ite_eq_left hz]
  · simp only [rank, level, ha, ite_eq_left hz]

/-- A putative drop yields another one at a strictly smaller target rank. -/
private theorem no_drop {S T : I → Ray d} {g : Space I A → Space I A}
    (hg : Hom (mapOf S) (mapOf T) g) (x : Space I A) :
    ¬ d.ord.rel (rank T (g x)) (rank S x) := by
  refine (InvImage.wf (fun y => rank T (g y)) d.ord.wf).induction
    (C := fun y => ¬ d.ord.rel (rank T (g y)) (rank S y)) x ?_
  intro y ih hy
  obtain ⟨z, hz, ez⟩ := attain S y _ hy
  have lt : d.ord.rel (rank T (g z)) (rank T (g y)) := by
    rw [← hz, hg z]
    exact rises T (g z)
  apply ih z lt
  rw [ez]
  exact lt

private theorem on_ray (S : I → Ray d) (i : I) (n k : Nat) :
    walk (mapOf S) (i, n, []) k = (i, n+k, []) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (mapOf S) ih

private theorem lands (S : I → Ray d) (x : Space I A) :
    ∃ k j, walk (mapOf S) x k = (x.1, j, []) := by
  obtain ⟨i, n, t⟩ := x
  induction t with
  | nil => exact ⟨0, n, rfl⟩
  | cons a t ih =>
    by_cases h : d.ord.rel (d.pick (level (S i) n t) a) (level (S i) n t)
    · obtain ⟨k, j, e⟩ := ih
      refine ⟨1+k, j, ?_⟩
      rw [walk_add]
      change walk (mapOf S) (mapOf S (i,n,a :: t)) k = (i, j, [])
      simpa only [mapOf, ite_eq_left h] using e
    · refine ⟨1, n+1, ?_⟩
      change mapOf S (i,n,a :: t) = (i, n+1, [])
      simp only [mapOf, ite_eq_right h]

theorem connected (S : Unit → Ray d) : Connected (mapOf S) := by
  intro x y
  obtain ⟨k, a, hx⟩ := lands S x
  obtain ⟨l, b, hy⟩ := lands S y
  have e : x.1 = y.1 := Subsingleton.elim _ _
  refine ⟨k+b, l+a, ?_⟩
  rw [walk_add, walk_add, hx, hy, on_ray, on_ray, Nat.add_comm a b, e]

/-- Each source ray eventually runs on a target ray. Neither offset is fixed
in advance, and different components may choose the same target. -/
theorem compare_rays {S T : I → Ray d} {g : Space I A → Space I A}
    (hg : Hom (mapOf S) (mapOf T) g) (i : I) :
    ∃ j k l, ∀ n, ¬ d.ord.rel ((T j).val (l+n)) ((S i).val (k+n)) := by
  obtain ⟨k, l, hk⟩ := lands T (g (i,0,[]))
  let j := (g (i,0,[])).1
  have h0 := hom_walk hg (i,0,[]) k
  rw [on_ray, Nat.zero_add, hk] at h0
  refine ⟨j, k, l, ?_⟩
  intro n
  have e := hom_walk hg (i,k,[]) n
  rw [on_ray, h0, on_ray] at e
  have h := no_drop hg (i,k+n,[])
  rw [e] at h
  exact h

end Forest

/- Triangular blocks. Each offset is visited in every sufficiently wide block. -/

def start : Nat → Nat
  | 0 => 0
  | n+1 => start n + (n+1)

private theorem start_ge (n : Nat) : n ≤ start n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => rw [start]; omega

private theorem start_le {m n : Nat} (h : m ≤ n) : start m ≤ start n := by
  induction n with
  | zero =>
    have e : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    by_cases hm : m = n + 1
    · subst m
      exact Nat.le_refl _
    · have h' := ih (by omega)
      rw [start]
      omega

private theorem cover (i : Nat) : ∃ b, start b ≤ i ∧ i < start (b+1) := by
  induction i with
  | zero => exact ⟨0, Nat.le_refl _, Nat.zero_lt_succ 0⟩
  | succ i ih =>
    obtain ⟨b, lo, hi⟩ := ih
    by_cases h : i+1 < start (b+1)
    · exact ⟨b, by omega, h⟩
    · refine ⟨b+1, by omega, ?_⟩
      rw [start]
      omega

def block (i : Nat) : Nat := Classical.choose (cover i)

private theorem bounds (i : Nat) :
    start (block i) ≤ i ∧ i < start (block i+1) :=
  Classical.choose_spec (cover i)

private theorem block_le {i j : Nat} (h : i ≤ j) : block i ≤ block j := by
  by_cases e : block i ≤ block j
  · exact e
  · have h₁ := start_le (m := block j + 1) (n := block i) (by omega)
    have h₂ := bounds i
    have h₃ := bounds j
    omega

private theorem block_at (b t : Nat) (ht : t ≤ b) : block (start b + t) = b := by
  let i := start b + t
  have lo : start b ≤ i := Nat.le_add_right _ _
  have hi : i < start (b+1) := by rw [start]; unfold i; omega
  have h := bounds i
  change block i = b
  rcases Nat.lt_trichotomy (block i) b with lt | eq | gt
  · have e := start_le (m := block i + 1) (n := b) lt
    omega
  · exact eq
  · have e := start_le (m := b + 1) (n := block i) gt
    omega

def slot (b : Nat) : Nat := b - start (block b)

private theorem recurring (i k l : Nat) :
    ∃ b, k ≤ b ∧ l ≤ b ∧ slot b = i := by
  let t := i + k + l
  have big : i + k + l ≤ start t := start_ge t
  refine ⟨start t + i, by omega, by omega, ?_⟩
  unfold slot
  rw [block_at t i (by unfold t; omega), Nat.add_sub_cancel_left]

/-- Each bit and its complement are tested at separate slots. -/
def tag (x : Nat → Bool) (i : Nat) : Nat :=
  if x (i / 2) = true then i % 2 else 1 - (i % 2)

private theorem tag_small (x : Nat → Bool) (i : Nat) : tag x i ≤ 1 := by
  unfold tag
  split <;> omega

private theorem tag_eq {x y : Nat → Bool} (h : ∀ i, ¬ tag y i < tag x i) :
    x = y := by
  funext k
  have e := h (2*k)
  have o := h (2*k+1)
  unfold tag at e o
  rw [show 2*k/2 = k by omega, show 2*k%2 = 0 by omega] at e
  rw [show (2*k+1)/2 = k by omega, show (2*k+1)%2 = 1 by omega] at o
  cases hx : x k <;> cases hy : y k
  · rfl
  · exact False.elim (e (by rw [hx, hy] <;> decide))
  · exact False.elim (o (by rw [hx, hy] <;> decide))
  · rfl

section Coding

variable {B : Type u}

def codeAtlas (r : WellFoundedRelation B) : Atlas (Nat × B × Nat) (Nat × B × Nat) where
  ord := Prod.lex Nat.lt_wfRel (Prod.lex r Nat.lt_wfRel)
  pick := fun _ x => x
  covers := fun x _ _ => ⟨x, rfl⟩

def token (x : Nat → Bool) (f : Nat → B) (n : Nat) : Nat × B × Nat :=
  (2 * block n + tag x (slot (block n)), f (slot (block n)), n)

def rayOf (r : WellFoundedRelation B) (x : Nat → Bool) (f : Nat → B) :
    Ray (codeAtlas r) where
  val := token x f
  grows := by
    intro n
    change Prod.Lex Nat.lt (Prod.Lex r.rel Nat.lt) (token x f n) (token x f (n+1))
    have h := block_le (i := n) (j := n+1) (by omega)
    unfold token
    by_cases e : block n = block (n+1)
    · rw [e]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Nat.lt_succ_self n))
    · have h' := tag_small x (slot (block n))
      apply Prod.Lex.left
      change (_ : Nat) < _
      omega

/-- A single intertwiner recovers the binary address and forces each label
on the image ray to be at least the corresponding label on the source. -/
private theorem recover {r : WellFoundedRelation B} {x y : Nat → Bool}
    {f g : Nat → B} {k l : Nat}
    (h : ∀ n, ¬ (codeAtlas r).ord.rel ((rayOf r y g).val (l+n))
      ((rayOf r x f).val (k+n))) :
    x = y ∧ ∀ i, ¬ r.rel (g i) (f i) := by
  have compare (i : Nat) :
      ¬ tag y i < tag x i ∧ (tag x i = tag y i → ¬ r.rel (g i) (f i)) := by
    obtain ⟨b, hk, hl, e⟩ := recurring i k l
    have hn := h (start b)
    change ¬ Prod.Lex Nat.lt (Prod.Lex r.rel Nat.lt)
      (token y g (l + start b)) (token x f (k + start b)) at hn
    unfold token at hn
    rw [Nat.add_comm l (start b)] at hn
    have ek : block (k + start b) = b := by
      rw [Nat.add_comm k (start b)]
      exact block_at b k hk
    have el : block (start b + l) = b := block_at b l hl
    rw [el, ek, e] at hn
    constructor
    · intro lt
      apply hn
      apply Prod.Lex.left
      change (_ : Nat) < _
      omega
    · intro eq lt
      apply hn
      rw [eq]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ lt)
  have same : x = y := tag_eq (fun i => (compare i).1)
  exact ⟨same, fun i => (compare i).2 (congrArg (fun f => tag f i) same)⟩

def code (r : WellFoundedRelation B) (addr : I → Nat → Bool)
    (f : I → Nat → B) : Space I (Nat × B × Nat) → Space I (Nat × B × Nat) :=
  mapOf (fun i => rayOf r (addr i) (f i))

theorem order_reflection {r : WellFoundedRelation B} {addr : I → Nat → Bool}
    (sep : ∀ i j, addr i = addr j → i = j) {f g : I → Nat → B}
    {h : Space I (Nat × B × Nat) → Space I (Nat × B × Nat)}
    (hh : Hom (code r addr f) (code r addr g) h) (i : I) (n : Nat) :
    ¬ r.rel (g i n) (f i n) := by
  obtain ⟨j, k, l, hkl⟩ := compare_rays (S := fun a => rayOf r (addr a) (f a))
    (T := fun a => rayOf r (addr a) (g a)) hh i
  obtain ⟨same, dom⟩ := recover (r := r) (f := f i) (g := g j)
    (x := addr i) (y := addr j) (k := k) (l := l) hkl
  have eq := sep i j same
  subst j
  exact dom n

theorem decode {r : WellFoundedRelation B}
    (tri : ∀ a b, r.rel a b ∨ a = b ∨ r.rel b a)
    {addr : I → Nat → Bool} (sep : ∀ i j, addr i = addr j → i = j)
    {f g : I → Nat → B} (h : Otto (code r addr f) (code r addr g)) :
    f = g := by
  obtain ⟨⟨_, hf⟩, ⟨_, hg⟩⟩ := h
  funext i n
  rcases tri (f i n) (g i n) with lt | eq | gt
  · exact False.elim (order_reflection sep hg i n lt)
  · exact eq
  · exact False.elim (order_reflection sep hf i n gt)

/-- Connected lower bound. The carrier has cardinality |B| when B is infinite. -/
theorem connected_codes (r : WellFoundedRelation B)
    (tri : ∀ a b, r.rel a b ∨ a = b ∨ r.rel b a) :
    ∃ F : (Nat → B) → Space Unit (Nat × B × Nat) → Space Unit (Nat × B × Nat),
      (∀ f, Connected (F f) ∧ NoPast (F f)) ∧
      ∀ f g, Otto (F f) (F g) → f = g := by
  let addr : Unit → Nat → Bool := fun _ _ => false
  refine ⟨fun f => code r addr (fun _ => f), ?_, ?_⟩
  · intro f
    let S := fun i => rayOf r (addr i) f
    exact ⟨connected S, noPast S⟩
  · intro f g h
    have e := decode tri (addr := addr) (fun _ _ _ => Subsingleton.elim _ _)
      (f := fun _ => f) (g := fun _ => g) h
    exact congrFun e ()

/-- Disjoint unions. Addresses can be any family of distinct binary streams. -/
theorem union_codes (r : WellFoundedRelation B)
    (tri : ∀ a b, r.rel a b ∨ a = b ∨ r.rel b a)
    (addr : I → Nat → Bool) (sep : ∀ i j, addr i = addr j → i = j) :
    ∃ F : (I → B) → Space I (Nat × B × Nat) → Space I (Nat × B × Nat),
      (∀ f, NoPast (F f)) ∧ ∀ f g, Otto (F f) (F g) → f = g := by
  refine ⟨fun f => code r addr (fun i _ => f i), ?_, ?_⟩
  · intro f
    exact noPast (fun i => rayOf r (addr i) (fun _ => f i))
  · intro f g h
    have e := decode tri sep (f := fun i _ => f i) (g := fun i _ => g i) h
    funext i
    exact congrFun (congrFun e i) 0

end Coding

section InitialSegments

variable {B : Type u}

/-- The initial ordinal of size κ⁺ has strict initial segments of size at most κ.
The row-indexed listing is what allows this family to live on the small carrier. -/
def cuts (r : WellFoundedRelation B) (enum : B → A → B)
    (all_lt : ∀ x y, r.rel x y → ∃ a, enum y a = x) :
    Atlas (B × Nat) (Option A × Nat) where
  ord := Prod.lex r Nat.lt_wfRel
  pick := fun y a => ((match a.1 with | none => y.1 | some u => enum y.1 u), a.2)
  covers := by
    intro x y h
    change Prod.Lex r.rel Nat.lt x y at h
    rcases Prod.lex_def.mp h with lt | ⟨eq, _⟩
    · obtain ⟨a, ha⟩ := all_lt _ _ lt
      refine ⟨(some a, x.2), ?_⟩
      change (enum y.1 a, x.2) = x
      rw [ha]
    · refine ⟨(none, x.2), ?_⟩
      change (y.1, x.2) = x
      rw [← eq]

def straight (r : WellFoundedRelation B) (enum : B → A → B)
    (all_lt : ∀ x y, r.rel x y → ∃ a, enum y a = x) (b : B) :
    Ray (cuts r enum all_lt) where
  val := fun n => (b, n)
  grows := fun n => Prod.Lex.right b (Nat.lt_succ_self n)

theorem initial_codes (r : WellFoundedRelation B)
    (tri : ∀ a b, r.rel a b ∨ a = b ∨ r.rel b a)
    (enum : B → A → B) (all_lt : ∀ x y, r.rel x y → ∃ a, enum y a = x) :
    ∃ F : B → Space Unit (Option A × Nat) → Space Unit (Option A × Nat),
      (∀ b, Connected (F b) ∧ NoPast (F b)) ∧
      ∀ b c, Otto (F b) (F c) → b = c := by
  let S := fun (b : B) (_ : Unit) => straight r enum all_lt b
  have one (b c : B) (h : ∃ g, Hom (mapOf (S b)) (mapOf (S c)) g) :
      ¬ r.rel c b := by
    obtain ⟨g, hg⟩ := h
    obtain ⟨_, _, _, cmp⟩ := compare_rays hg ()
    intro lt
    exact cmp 0 (Prod.Lex.left _ _ lt)
  refine ⟨fun b => mapOf (S b), ?_, ?_⟩
  · intro b
    exact ⟨connected (S b), noPast (S b)⟩
  · intro b c h
    rcases tri b c with lt | eq | gt
    · exact False.elim (one c b h.2 lt)
    · exact eq
    · exact False.elim (one b c h.1 gt)

end InitialSegments

end LowerOrbit
