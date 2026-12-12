/-
Dailly, Moncel and Parreau, Connected Subtraction Games on Subdivided
Stars, arXiv:1807.10468, section 5. A counterexample to equality of
least eventual periods. The game has move sizes 1, 4 and 5. The
certificate covers all cases including arms with zero vertices.

Theorems in namespace Periods:
* grundy_mex and star_move give the game and the structural equivalence.
* seg_value and tripod_value evaluate positions with no bound on the
  variable arm. The finite table is checked against all legal options.
* base_path and attached_spec identify the rooted path and attachment.
* path_least, attached_least, mismatch and negative_answer give the result.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Find

/-! Connected subtraction on finite induced subgraphs. Connectivity is the
edge-cut definition, vacuous on the empty set. The move size is positive. -/
namespace Periods
open Finset
variable {V : Type} [DecidableEq V]

def Connected (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ P : V → Prop, (∀ x ∈ S, ∀ y ∈ S, E x y → P x → P y) →
    ∀ x ∈ S, P x → ∀ y ∈ S, P y

def Move (E : V → V → Prop) (L : Finset ℕ) (S T : Finset V) : Prop :=
  T ⊆ S ∧ 0 < (S \ T).card ∧ (S \ T).card ∈ L ∧ Connected E (S \ T) ∧ Connected E T

def IsMex (P : ℕ → Prop) (n : ℕ) := ¬ P n ∧ ∀ m < n, P m

theorem IsMex.unique {P : ℕ → Prop} {m n : ℕ} (h : IsMex P m) (g : IsMex P n) :
    m = n := by
  rcases lt_trichotomy m n with a|a|a
  · exact (h.1 (g.2 _ a)).elim
  · exact a
  · exact (g.1 (h.2 _ a)).elim

private theorem missing (S : Finset ℕ) : ∃ n, n ∉ S := by
  by_cases h : S.Nonempty
  · exact ⟨S.max' h + 1, fun a => Nat.not_succ_le_self _ (S.le_max' _ a)⟩
  · exact ⟨0, fun a => h ⟨_,a⟩⟩

noncomputable def mex (S : Finset ℕ) := Nat.find (missing S)

theorem mex_spec (S : Finset ℕ) : IsMex (· ∈ S) (mex S) :=
  ⟨Nat.find_spec (missing S), fun _ h => by
    exact of_not_not (Nat.find_min (missing S) h)⟩

variable {E : V → V → Prop} {L : Finset ℕ} {S T : Finset V}

theorem Move.lt (h : Move E L S T) : T.card < S.card := by
  have a := h.2.1
  rw [card_sdiff_of_subset h.1] at a
  omega

open scoped Classical in
private noncomputable def play (E : V → V → Prop) (L : Finset ℕ) :
    ℕ → Finset V → ℕ
  | 0, _ => 0
  | t+1, S => mex ((S.powerset.filter (Move E L S)).image (play E L t))

noncomputable def grundy (E : V → V → Prop) (L : Finset ℕ) (S : Finset V) :=
  play E L (S.card+1) S

private theorem play_step (E : V → V → Prop) (L : Finset ℕ) (t : ℕ) (S : Finset V) :
    IsMex (fun m => ∃ T, Move E L S T ∧ play E L t T = m) (play E L (t+1) S) := by
  classical
  rw [play]
  have h := mex_spec ((S.powerset.filter (Move E L S)).image (play E L t))
  have eq : (fun m => ∃ T, Move E L S T ∧ play E L t T = m) =
      (fun m => m ∈ (S.powerset.filter (Move E L S)).image (play E L t)) := by
    funext m
    simp only [mem_image, mem_filter, mem_powerset]
    exact propext ⟨fun ⟨T,a,b⟩ => ⟨T,⟨a.1,a⟩,b⟩, fun ⟨T,a,b⟩ => ⟨T,a.2,b⟩⟩
  rw [eq]
  exact h

private theorem stable (E : V → V → Prop) (L : Finset ℕ) (t u : ℕ) (S : Finset V)
    (ht : S.card ≤ t) (hu : S.card ≤ u) : play E L (t+1) S = play E L (u+1) S := by
  induction t using Nat.strongRecOn generalizing u S with
  | ind t ih =>
    apply (play_step E L _ S).unique
    have eq : (fun m => ∃ T, Move E L S T ∧ play E L t T = m) =
        (fun m => ∃ T, Move E L S T ∧ play E L u T = m) := by
      funext m
      apply propext
      apply exists_congr
      intro T
      apply and_congr_right
      intro h
      have hlt := h.lt
      cases t with
      | zero => omega
      | succ t =>
        cases u with
        | zero => omega
        | succ u => rw [ih t (by omega) u T (by omega) (by omega)]
    rw [eq]
    exact play_step E L u S

theorem grundy_mex (E : V → V → Prop) (L : Finset ℕ) (S : Finset V) :
    IsMex (fun m => ∃ T, Move E L S T ∧ grundy E L T = m) (grundy E L S) := by
  have h := play_step E L S.card S
  have eq : (fun m => ∃ T, Move E L S T ∧ play E L S.card T = m) =
      (fun m => ∃ T, Move E L S T ∧ grundy E L T = m) := by
    funext m
    apply propext
    apply exists_congr
    intro T
    apply and_congr_right
    intro a
    have b := a.lt
    unfold grundy
    rw [show S.card = S.card - 1 + 1 by omega, stable E L (S.card-1) T.card T (by omega) le_rfl]
  rw [eq] at h
  exact h
end Periods

namespace Periods
open Finset
inductive Arm | left | right | stem deriving DecidableEq
inductive Vertex | hub | tip (a : Arm) (i : ℕ) deriving DecidableEq
open Arm Vertex
abbrev Board := Finset Vertex

/-- Indices on each ray start at zero, one step from the hub. -/
def edge : Vertex → Vertex → Prop
  | hub, hub => False
  | hub, tip _ i | tip _ i, hub => i = 0
  | tip a i, tip b j => a = b ∧ (i + 1 = j ∨ j + 1 = i)

theorem edge_symm {x y : Vertex} : edge x y → edge y x := by
  cases x <;> cases y <;> simp [edge, eq_comm, or_comm]

def seg (a : Arm) (l n : ℕ) : Board := (range n).image (fun i => tip a (l+i))
def star (w : Arm → ℕ) : Board :=
  insert hub (seg left 0 (w left) ∪ seg right 0 (w right) ∪ seg stem 0 (w stem))

def widths (i j k : ℕ) : Arm → ℕ
  | left => i
  | right => j
  | stem => k
abbrev tripod (i j k : ℕ) := star (widths i j k)

variable {a b : Arm} {i j l n : ℕ} {S T : Board} {w : Arm → ℕ}

@[simp] theorem hub_seg : hub ∉ seg a l n := by simp [seg]
@[simp] theorem tip_seg : tip b i ∈ seg a l n ↔ b = a ∧ l ≤ i ∧ i < l+n := by
  simp only [seg, mem_image, mem_range, Vertex.tip.injEq]
  constructor
  · rintro ⟨x,h,rfl,rfl⟩
    exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl,h,g⟩
    exact ⟨i-l, by omega, rfl, by omega⟩
@[simp] theorem seg_card : (seg a l n).card = n := by
  rw [seg, card_image_of_injective, card_range]
  intro x y h
  exact Nat.add_left_cancel (Vertex.tip.inj h).2
@[simp] theorem hub_star : hub ∈ star w := by simp [star]
@[simp] theorem tip_star : tip a i ∈ star w ↔ i < w a := by cases a <;> simp [star]

theorem seg_disj (h : a ≠ b) (n m : ℕ) : Disjoint (seg a 0 n) (seg b 0 m) := by
  rw [disjoint_left]
  rintro (_|⟨c,i⟩) <;> simp
  exact fun p _ => by subst c; exact fun q => (h q).elim

@[simp] theorem star_card : (star w).card = 1 + w left + w right + w stem := by
  rw [star, card_insert_of_notMem (by simp), card_union_of_disjoint
    (disjoint_union_left.mpr ⟨seg_disj (by decide) _ _,seg_disj (by decide) _ _⟩),
    card_union_of_disjoint (seg_disj (by decide) _ _)]
  simp only [seg_card]
  omega

private theorem rooted (v : Vertex)
    (h : ∀ P : Vertex → Prop, (∀ x ∈ S, ∀ y ∈ S, edge x y → P x → P y) →
       P v → ∀ y ∈ S, P y) : Connected edge S := by
  intro P step x hx px
  apply h P step
  by_contra hn
  exact h (fun z => ¬ P z)
    (fun u hu w hw e nu pw => nu (step w hw u hu (edge_symm e) pw)) hn x hx px

theorem seg_conn (a : Arm) (l n : ℕ) : Connected edge (seg a l n) := by
  apply rooted (tip a l)
  intro P step base x hx
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
  replace hm := mem_range.mp hm
  clear hx
  induction m with
  | zero => exact base
  | succ m ih =>
    exact step (tip a (l+m)) (tip_seg.mpr ⟨rfl,by omega,by omega⟩) _
      (tip_seg.mpr ⟨rfl,by omega,by omega⟩) ⟨rfl,Or.inl rfl⟩ (ih (by omega))

theorem star_conn (w : Arm → ℕ) : Connected edge (star w) := by
  apply rooted hub
  intro P step base x hx
  cases x with
  | hub => exact base
  | tip a m =>
    replace hx := tip_star.mp hx
    induction m with
    | zero => exact step hub hub_star _ (tip_star.mpr hx) rfl base
    | succ m ih =>
      exact step (tip a m) (tip_star.mpr (by omega)) _
        (tip_star.mpr hx) ⟨rfl,Or.inl rfl⟩ (ih (by omega))

/-- Missing a vertex separates the rest of its ray from everything else. -/
theorem beyond (c : Connected edge S) (gap : tip a i ∉ S)
    (h : tip a j ∈ S) (lt : i < j) :
    ∀ y ∈ S, ∃ k, y = tip a k ∧ i < k := by
  apply c (fun y => ∃ k, y = tip a k ∧ i < k) _ _ h ⟨j,rfl,lt⟩
  rintro _ hx y hy e ⟨k,rfl,hk⟩
  cases y with
  | hub => simp only [edge] at e; omega
  | tip b m =>
    obtain ⟨rfl,r⟩ := (show a = b ∧ (k + 1 = m ∨ m + 1 = k) from e)
    have ne : m ≠ i := fun eq => gap (eq ▸ hy)
    exact ⟨m,rfl,by omega⟩

theorem noHub_segment (sub : S ⊆ star w) (c : Connected edge S) (nh : hub ∉ S) :
    ∃ a l n, l+n ≤ w a ∧ S = seg a l n := by
  classical
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx⟩ := ne
    cases x with
    | hub => contradiction
    | tip a t =>
      have one : ∀ y ∈ S, ∃ m, y = tip a m := by
        apply c (fun y => ∃ m, y = tip a m) _ _ hx ⟨t,rfl⟩
        rintro _ _ y hy e ⟨m,rfl⟩
        cases y with
        | hub => contradiction
        | tip b k =>
          have ab : a = b := e.1
          exact ⟨k,by rw [ab]⟩
      have ex : ∃ m, tip a m ∈ S := ⟨t,hx⟩
      let l := Nat.find ex
      have hl : tip a l ∈ S := Nat.find_spec ex
      have bound := tip_star.mp (sub hl)
      have miss : ∃ n, tip a (l+n) ∉ S :=
        ⟨w a,fun h => by have := tip_star.mp (sub h); omega⟩
      let n := Nat.find miss
      have hn : tip a (l+n) ∉ S := Nat.find_spec miss
      have low : ∀ d < n, tip a (l+d) ∈ S :=
        fun _ hd => of_not_not (Nat.find_min miss hd)
      refine ⟨a,l,n,?_,?_⟩
      · by_contra! big
        have h := tip_star.mp (sub (low (w a-l) (by omega)))
        omega
      · ext y
        constructor
        · intro h
          obtain ⟨m,rfl⟩ := one y h
          have le : l ≤ m := Nat.find_min' ex h
          refine tip_seg.mpr ⟨rfl,le,?_⟩
          rcases lt_trichotomy m (l+n) with hlt|eq|gt
          · exact hlt
          · exact (hn (eq ▸ h)).elim
          · obtain ⟨k,eq,hk⟩ := beyond c hn h gt _ hl
            have := (Vertex.tip.inj eq).2
            omega
        · intro h
          obtain ⟨d,hd,rfl⟩ := mem_image.mp h
          exact low d (mem_range.mp hd)
  · exact ⟨left,0,0,by omega,by simp [not_nonempty_iff_eq_empty.mp ne,seg]⟩

theorem suffix (sub : S ⊆ star w) (c : Connected edge S) (nh : hub ∉ S)
    (rest : Connected edge (star w \ S)) :
    ∃ a l, l ≤ w a ∧ S = seg a l (w a - l) := by
  obtain ⟨a,l,n,le,rfl⟩ := noHub_segment sub c nh
  by_cases hn : n = 0
  · exact ⟨a,w a,le_rfl,by simp [hn,seg]⟩
  have eq : l+n = w a := by
    by_contra h
    have gap : tip a l ∉ star w \ seg a l n := by simp; omega
    have endpt : tip a (l+n) ∈ star w \ seg a l n := by simp; omega
    obtain ⟨k,hk,_⟩ := beyond rest gap endpt (by omega) hub (by simp)
    contradiction
  exact ⟨a,l,by omega,by rw [show w a - l = n by omega]⟩

def trim (w : Arm → ℕ) (a : Arm) (d : ℕ) : Arm → ℕ :=
  fun b => if b = a then w a - d else w b

def tail (w : Arm → ℕ) (a : Arm) (d : ℕ) := seg a (w a - d) d

theorem tail_sub (h : n ≤ w a) : tail w a n ⊆ star w := by
  intro x hx
  cases x with
  | hub => exact hub_star
  | tip b m =>
    obtain ⟨rfl,_,hi⟩ := tip_seg.mp hx
    exact tip_star.mpr (by omega)

theorem cut (h : n ≤ w a) : star w \ tail w a n = star (trim w a n) := by
  ext x
  cases x with
  | hub => simp [tail]
  | tip b m =>
    by_cases eq : b = a
    · subst b; simp [tail,trim]; omega
    · simp [tail,trim,eq]

theorem cut_card (h : n ≤ w a) : (star (trim w a n)).card = (star w).card - n := by
  rw [← cut h, card_sdiff_of_subset (tail_sub h),tail,seg_card]

theorem split_star (sub : T ⊆ star w) (c : Connected edge T)
    (cc : Connected edge (star w \ T)) :
    ∃ a d, d ≤ w a ∧ (T = star (trim w a d) ∨ T = tail w a d) := by
  by_cases h : hub ∈ T
  · have q : star w \ (star w \ T) = T := Finset.sdiff_sdiff_eq_self sub
    obtain ⟨a,l,le,eq⟩ := suffix (sdiff_subset : star w \ T ⊆ star w) cc
      (by simp [h]) (by rw [q]; exact c)
    refine ⟨a,w a-l,by omega,Or.inl ?_⟩
    rw [← cut (show w a-l ≤ w a by omega),tail,show w a-(w a-l)=l by omega,← eq,q]
  · obtain ⟨a,l,le,eq⟩ := suffix sub c h cc
    exact ⟨a,w a-l,by omega,Or.inr (by rw [tail,show w a-(w a-l)=l by omega,eq])⟩

/-- Complete move classification, including an empty survivor as a length-zero tail. -/
theorem star_move {L : Finset ℕ} :
    Move edge L (star w) T ↔
      ∃ a d, d ≤ w a ∧
        ((T = star (trim w a d) ∧ 0 < d ∧ d ∈ L) ∨
         (T = tail w a d ∧ 0 < (star w).card - d ∧ (star w).card - d ∈ L)) := by
  constructor
  · rintro ⟨sub,pos,legal,c,cc⟩
    obtain ⟨a,d,le,rfl|rfl⟩ := split_star sub cc c
    · have q : star w \ star (trim w a d) = tail w a d := by
        rw [← cut le, Finset.sdiff_sdiff_eq_self (tail_sub le)]
      rw [q,tail,seg_card] at pos legal
      exact ⟨a,d,le,Or.inl ⟨rfl,pos,legal⟩⟩
    · rw [card_sdiff_of_subset sub,tail,seg_card] at pos legal
      exact ⟨a,d,le,Or.inr ⟨rfl,pos,legal⟩⟩
  · rintro ⟨a,d,le,⟨rfl,pos,legal⟩|⟨rfl,pos,legal⟩⟩
    · rw [← cut le, Move, Finset.sdiff_sdiff_eq_self (tail_sub le)]
      refine ⟨sdiff_subset,?_,?_,seg_conn _ _ _,by rw [cut le]; exact star_conn _⟩
      · simpa [tail] using pos
      · simpa [tail] using legal
    · rw [Move,card_sdiff_of_subset (tail_sub le),cut le]
      simp only [tail,seg_card]
      exact ⟨tail_sub le,pos,legal,star_conn _,seg_conn _ _ _⟩

end Periods


namespace Periods
def sizes : List ℕ := [1,4,5]
def L : Finset ℕ := {1,4,5}

theorem sizes_iff {d : ℕ} : d ∈ sizes ↔ d ∈ L := by simp [sizes,L]
theorem sizes_bounds {d : ℕ} (h : d ∈ sizes) : 0 < d ∧ d ≤ 5 := by
  simp [sizes] at h
  omega

/-- The first argument is the number of vertices. -/
def p (n : ℕ) := n % 2 + if 4 ≤ n % 8 then 2 else 0

/-- Decimal digits, low digit first, are a proposed 16-entry word.
Only the 5 by 5 square is used. -/
def word : ℕ → ℕ → ℕ
  | 0, 0 => 323210103232101
  | 0, 1 => 1032321010323210
  | 0, 2 => 103232101032321
  | 0, 3 => 1010323210103232
  | 0, 4 => 2101032321010323
  | 1, 0 => 1032321010323210
  | 1, 1 => 103232101032321
  | 1, 2 => 1010323210103232
  | 1, 3 => 2101032321010323
  | 1, 4 => 3210103232101032
  | 2, 0 => 103232101032321
  | 2, 1 => 1010323210103232
  | 2, 2 => 2301012323010123
  | 2, 3 => 3210103232101032
  | 2, 4 => 2321010323210103
  | 3, 0 => 1010323210103232
  | 3, 1 => 2101032321010323
  | 3, 2 => 3210103232101032
  | 3, 3 => 2321010323210103
  | 3, 4 => 3232101032321010
  | 4, 0 => 2101032321010323
  | 4, 1 => 3210103232101032
  | 4, 2 => 2321010323210103
  | 4, 3 => 3232101032321010
  | 4, 4 => 4023213103202101
  | _, _ => 0

def f (i j k : ℕ) := (word i j / 10^(k%16)) % 10

def shorten (x : ℕ) (v : ℕ → ℕ) (d : ℕ) : List ℕ :=
  if d ≤ x then [v (x-d)] else []

def center (N M d : ℕ) : List ℕ :=
  if d ≤ N ∧ N-d ≤ M then [p (N-d)] else []

def opts (i j k : ℕ) := sizes.flatMap fun d =>
  shorten i (fun x => f x j k) d ++
  shorten j (fun x => f i x k) d ++
  shorten k (f i j) d ++ center (1+i+j+k) (max (max i j) k) d

def pathOpts (n : ℕ) := sizes.flatMap (shorten n p)

def Checks (xs : List ℕ) (v : ℕ) := v ∉ xs ∧ ∀ m < v, m ∈ xs
instance (xs : List ℕ) (v : ℕ) : Decidable (Checks xs v) := by
  unfold Checks
  infer_instance

theorem p8 (n : ℕ) : p (n+8) = p n := by
  unfold p
  rw [Nat.add_mod_right,show (n+8)%2=n%2 by omega]
theorem p16 (n : ℕ) : p (n+16) = p n := (p8 (n+8)).trans (p8 n)
theorem f16 (i j k : ℕ) : f i j (k+16) = f i j k := by
  simp only [f,Nat.add_mod_right]

private theorem p_small : ∀ n < 13, Checks (pathOpts n) (p n) := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem small : ∀ i < 5, ∀ j < 5, ∀ k < 21, Checks (opts i j k) (f i j k) := by
  decide +kernel

private theorem by_size {u v : ℕ → List ℕ} (h : ∀ d ∈ sizes, u d = v d) :
    sizes.flatMap u = sizes.flatMap v := by
  simp only [sizes,List.flatMap_cons,List.flatMap_nil,
    h 1 (by decide),h 4 (by decide),h 5 (by decide)]

private theorem path_shift (n : ℕ) (h : 5 ≤ n) : pathOpts (n+8) = pathOpts n := by
  apply by_size
  intro d hd
  have := sizes_bounds hd
  simp only [shorten,ite_eq_left (show d ≤ n+8 by omega),ite_eq_left (show d ≤ n by omega),
    show n+8-d = n-d+8 by omega,p8]

/-- After five vertices, even a move through the hub repeats its
availability test and its surviving path value under the shift. -/
private theorem shift (i j k : ℕ) (hi : i < 5) (hj : j < 5) (hk : 5 ≤ k) :
    opts i j (k+16) = opts i j k := by
  apply by_size
  intro d hd
  have := sizes_bounds hd
  have test : (d ≤ 1+i+j+(k+16) ∧ 1+i+j+k-d+16 ≤ max (max i j) (k+16)) ↔
      (d ≤ 1+i+j+k ∧ 1+i+j+k-d ≤ max (max i j) k) := by omega
  simp only [shorten, center, test, show k+16-d = k-d+16 by omega,
    show 1+i+j+(k+16)-d = 1+i+j+k-d+16 by omega,
    ite_eq_left (show d ≤ k+16 by omega), ite_eq_left (show d ≤ k by omega), f16,p16]

theorem path_check (n : ℕ) : Checks (pathOpts n) (p n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 13
    · exact p_small n h
    · obtain ⟨r,rfl⟩ : ∃ r, n = r+8 := ⟨n-8,by omega⟩
      rw [path_shift _ (by omega),p8]
      exact ih r (by omega)

theorem star_check (i j k : ℕ) (hi : i < 5) (hj : j < 5) :
    Checks (opts i j k) (f i j k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 21
    · exact small i hi j hj k h
    · obtain ⟨r,rfl⟩ : ∃ r, k = r+16 := ⟨k-16,by omega⟩
      rw [shift _ _ _ hi hj (by omega),f16]
      exact ih r (by omega)

end Periods

namespace Periods
open Finset Arm Vertex
noncomputable abbrev g := grundy edge L

theorem shorten_mem {x d v m} : m ∈ shorten x v d ↔ d ≤ x ∧ v (x-d) = m := by
  unfold shorten
  split <;> simp_all [eq_comm]

theorem center_mem {N M d m} :
    m ∈ center N M d ↔ d ≤ N ∧ N-d ≤ M ∧ p (N-d) = m := by
  by_cases h : d ≤ N ∧ N-d ≤ M
  · simp [center,h,eq_comm]
  · simp only [center,ite_eq_right h,List.not_mem_nil]
    exact iff_of_false id (fun q => h ⟨q.1,q.2.1⟩)

theorem seg_value (a : Arm) (l n : ℕ) : g (seg a l n) = p n := by
  induction n using Nat.strongRecOn generalizing a l with
  | ind n ih =>
    have eq : (fun m => ∃ T, Move edge L (seg a l n) T ∧ g T = m) =
        (fun m => m ∈ pathOpts n) := by
      funext m
      apply propext
      simp only [pathOpts,List.mem_flatMap,shorten_mem]
      constructor
      · rintro ⟨T,h,rfl⟩
        have lt := h.lt
        have sub : seg a l n ⊆ star (fun _ => l+n) := by
          rintro (_|⟨b,i⟩) hx
          · exact (hub_seg hx).elim
          · exact tip_star.mpr (tip_seg.mp hx).2.2
        obtain ⟨b,t,r,_,rfl⟩ := noHub_segment (Subset.trans h.1 sub) h.2.2.2.2
          (fun hh => hub_seg (h.1 hh))
        have hd := h.2.2.1
        rw [card_sdiff_of_subset h.1,seg_card,seg_card] at hd
        simp only [seg_card] at lt
        exact ⟨n-r,sizes_iff.mpr hd,by omega,by rw [ih r lt,show n-(n-r)=r by omega]⟩
      · rintro ⟨d,hd,le,rfl⟩
        have pos := (sizes_bounds hd).1
        have sub : seg a l (n-d) ⊆ seg a l n := by
          rintro (_|⟨b,i⟩) hx
          · exact (hub_seg hx).elim
          · obtain ⟨rfl,lo,hi⟩ := tip_seg.mp hx
            exact tip_seg.mpr ⟨rfl,lo,by omega⟩
        have diff : seg a l n \ seg a l (n-d) = seg a (l+(n-d)) d := by
          ext v
          cases v with
          | hub => simp
          | tip b i =>
            by_cases e : b = a
            · simp [e]; omega
            · simp [e]
        refine ⟨seg a l (n-d),?_,ih _ (by omega) _ _⟩
        rw [Move,diff,seg_card]
        exact ⟨sub,pos,sizes_iff.mp hd,seg_conn _ _ _,seg_conn _ _ _⟩
    apply (grundy_mex edge L _).unique
    change IsMex (fun m => ∃ T, Move edge L (seg a l n) T ∧ g T = m) _
    rw [eq]
    exact path_check n

def val (w : Arm → ℕ) := f (w left) (w right) (w stem)
def N (w : Arm → ℕ) := (star w).card

private theorem arms (P : Arm → Prop) : (∃ a, P a) ↔ P left ∨ P right ∨ P stem := by
  constructor
  · rintro ⟨a,h⟩
    cases a <;> simp [h]
  · rintro (h|h|h)
    · exact ⟨left,h⟩
    · exact ⟨right,h⟩
    · exact ⟨stem,h⟩

theorem opts_mem (w : Arm → ℕ) (m : ℕ) :
    m ∈ opts (w left) (w right) (w stem) ↔
    ∃ d ∈ sizes,
      (∃ a, d ≤ w a ∧ val (trim w a d) = m) ∨
      (d ≤ N w ∧ (∃ a, N w-d ≤ w a) ∧ p (N w-d) = m) := by
  simp only [opts,List.mem_flatMap,List.mem_append,shorten_mem,center_mem,arms,
    val,trim,N,star_card,le_max_iff]
  simp [or_assoc]

theorem options_eq (w : Arm → ℕ)
    (ih : ∀ a d, d ≤ w a → 0 < d → g (star (trim w a d)) = val (trim w a d)) :
    (fun m => ∃ T, Move edge L (star w) T ∧ g T = m) =
      (fun m => m ∈ opts (w left) (w right) (w stem)) := by
  funext m
  apply propext
  rw [opts_mem]
  constructor
  · rintro ⟨T,H,rfl⟩
    obtain ⟨a,d,le,⟨rfl,pos,legal⟩|⟨rfl,pos,legal⟩⟩ := star_move.mp H
    · exact ⟨d,sizes_iff.mpr legal,Or.inl ⟨a,le,(ih a d le pos).symm⟩⟩
    · have hd : d ≤ N w := by
        have h := card_le_card (tail_sub le)
        rw [tail,seg_card] at h
        exact h
      refine ⟨N w-d,sizes_iff.mpr legal,Or.inr ?_⟩
      rw [show N w-(N w-d) = d by omega,tail,seg_value]
      exact ⟨by omega,⟨a,le⟩,rfl⟩
  · rintro ⟨d,hd,h⟩
    have pos := (sizes_bounds hd).1
    have legal := sizes_iff.mp hd
    rcases h with ⟨a,le,eq⟩|⟨le,⟨a,fit⟩,eq⟩
    · exact ⟨_,star_move.mpr ⟨a,d,le,Or.inl ⟨rfl,pos,legal⟩⟩,(ih a d le pos).trans eq⟩
    · refine ⟨tail w a (N w-d),star_move.mpr ⟨a,_,fit,Or.inr ⟨rfl,?_⟩⟩,
        (seg_value _ _ _).trans eq⟩
      change 0 < N w - (N w-d) ∧ N w - (N w-d) ∈ L
      rw [show N w-(N w-d)=d by omega]
      exact ⟨pos,legal⟩

theorem star_value (w : Arm → ℕ) (hi : w left < 5) (hj : w right < 5) :
    g (star w) = val w := by
  induction hn : N w using Nat.strongRecOn generalizing w with
  | ind n ih =>
    have rec_step : ∀ a d, d ≤ w a → 0 < d → g (star (trim w a d)) = val (trim w a d) := by
      intro a d le pos
      have bound : ∀ b, trim w a d b ≤ w b := by
        intro b
        by_cases h : b = a
        · simp [trim,h]
        · simp [trim,h]
      apply ih (N (trim w a d)) _ _ (lt_of_le_of_lt (bound left) hi)
        (lt_of_le_of_lt (bound right) hj) rfl
      unfold N at *
      rw [cut_card le]
      have hp : 0 < (star w).card := by rw [star_card]; omega
      omega
    apply (grundy_mex edge L _).unique
    change IsMex (fun m => ∃ T, Move edge L (star w) T ∧ g T = m) _
    rw [options_eq w rec_step]
    exact star_check _ _ _ hi hj

theorem tripod_value (i j k : ℕ) (hi : i < 5) (hj : j < 5) :
    g (tripod i j k) = f i j k := star_value (widths i j k) hi hj

end Periods


namespace Periods
open Finset Arm Vertex

section Graph
variable {V : Type} [DecidableEq V]

def Simple (E : V → V → Prop) :=
  (∀ x y, E x y → E y x) ∧ (∀ x, ¬ E x x)

/-- A path on n vertices listed in order. -/
def ListsPath (E : V → V → Prop) (S : Finset V) (n : ℕ) (u : ℕ → V) :=
  S = (range n).image u ∧
  (∀ i < n, ∀ j < n, u i = u j → i = j) ∧
  (∀ i < n, ∀ j < n, E (u i) (u j) ↔ i+1 = j ∨ j+1 = i)

def IsPath (E : V → V → Prop) (S : Finset V) (n : ℕ) :=
  ∃ u, ListsPath E S n u

/-- Exactly n new vertices, with the only possible cross-edge from the
specified root to the first new vertex. It is required when n is positive. -/
def Attaches (E : V → V → Prop) (B : Finset V) (r : V) (n : ℕ) (S : Finset V) :=
  ∃ A u, ListsPath E A n u ∧ Disjoint B A ∧ S = B ∪ A ∧
    ∀ x ∈ B, ∀ i < n, E x (u i) ↔ x = r ∧ i = 0
end Graph

def path : ℕ → Board
  | 0 => ∅
  | n+1 => tripod 0 0 n

def ray : ℕ → Vertex
  | 0 => hub
  | i+1 => tip stem i

theorem simple_edge : Simple edge := by
  refine ⟨fun _ _ => edge_symm,?_⟩
  rintro (_|⟨a,i⟩) <;> simp [edge]

theorem path_isPath (n : ℕ) : IsPath edge (path n) n := by
  refine ⟨ray,?_,?_,?_⟩
  · cases n with
    | zero => simp [path]
    | succ k =>
      ext x
      rw [path,mem_image]
      constructor
      · intro h
        cases x with
        | hub => exact ⟨0,mem_range.mpr (by omega),rfl⟩
        | tip a i =>
          replace h := tip_star.mp h
          cases a <;> simp [widths] at h
          exact ⟨i+1,mem_range.mpr (by omega),rfl⟩
      · rintro ⟨i,hi,rfl⟩
        replace hi := mem_range.mp hi
        cases i with
        | zero => exact hub_star
        | succ j => exact tip_star.mpr (show j < k by omega)
  · rintro (_|i) _ (_|j) _ <;> simp [ray]
  · rintro (_|i) _ (_|j) _ <;> simp [ray,edge]

def base := tripod 4 4 0
def attached (k : ℕ) := tripod 4 4 k

def across (i : ℕ) : Vertex :=
  if i < 4 then tip left (3-i) else if i = 4 then hub else tip right (i-5)

theorem base_path : ListsPath edge base 9 across ∧ across 4 = hub := by
  refine ⟨⟨?_,?_,?_⟩,rfl⟩
  · ext x
    rw [mem_image]
    constructor
    · intro h
      cases x with
      | hub => exact ⟨4,by decide,rfl⟩
      | tip a i =>
        replace h := tip_star.mp h
        cases a <;> simp [widths] at h
        · exact ⟨3-i,mem_range.mpr (by omega),by simp [across,show 3-i < 4 by omega]; omega⟩
        · exact ⟨i+5,mem_range.mpr (by omega),by simp [across,show ¬i+5 < 4 by omega,show i+5 ≠ 4 by omega]⟩
    · rintro ⟨i,hi,rfl⟩
      replace hi := mem_range.mp hi
      unfold across
      split
      · exact tip_star.mpr (show 3-i < 4 by omega)
      · split
        · exact hub_star
        · exact tip_star.mpr (show i-5 < 4 by omega)
  · intro i hi j hj
    unfold across
    split_ifs <;> simp <;> omega
  · intro i hi j hj
    unfold across
    split_ifs <;> simp [edge] <;> omega

theorem attached_spec (n : ℕ) : Attaches edge base hub n (attached n) := by
  refine ⟨seg stem 0 n,tip stem,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · simp [seg]
  · simp
  · simp [edge]
  · rw [disjoint_left]
    rintro (_|⟨a,i⟩) hx hy
    · exact hub_seg hy
    · obtain ⟨rfl,_⟩ := tip_seg.mp hy
      exact Nat.not_lt_zero _ (tip_star.mp hx)
  · ext x
    cases x with
    | hub => simp [base,attached,tripod]
    | tip a i => cases a <;> simp [attached,base,tripod,widths]
  · rintro (_|⟨a,i⟩) hx j hj
    · simp [edge]
    · replace hx := tip_star.mp hx
      cases a <;> simp [widths] at hx <;> simp [edge]
end Periods


namespace Periods
open Finset Arm Vertex

def Eventual (u : ℕ → ℕ) (t : ℕ) := 0 < t ∧ ∃ b, ∀ n ≥ b, u (n+t) = u n
def Least (u : ℕ → ℕ) (t : ℕ) := Eventual u t ∧ ∀ d, Eventual u d → t ≤ d

/-- In a purely periodic word any eventual shift must work from zero. -/
theorem from_zero {u : ℕ → ℕ} {t d : ℕ} (pos : 0 < t)
    (rep : ∀ n, u (n+t) = u n) (ev : Eventual u d) (i : ℕ) : u (i+d) = u i := by
  obtain ⟨_,b,h⟩ := ev
  have go : ∀ n k, u (n+t*k) = u n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,rep,ih]
  have ht := Nat.mul_le_mul_right b (show 1 ≤ t by omega)
  rw [← go (i+d) b,show i+d+t*b = i+t*b+d by omega,h _ (by omega),go]

theorem path_value (n : ℕ) : g (path n) = p n := by
  cases n with
  | zero =>
    have h : path 0 = seg left 0 0 := by simp [path,seg]
    rw [h,seg_value]
  | succ k =>
    rw [path,tripod_value _ _ _ (by decide) (by decide)]
    have small : ∀ r < 16, f 0 0 r = p (r+1) := by decide +kernel
    have h := small (k%16) (by omega)
    unfold f p at *
    rw [Nat.mod_mod,show (k%16+1)%2 = (k+1)%2 by omega,
      show (k%16+1)%8 = (k+1)%8 by omega] at h
    exact h

theorem attached_value (k : ℕ) : g (attached k) = f 4 4 k :=
  tripod_value 4 4 k (by decide) (by decide)

theorem path_pure (n : ℕ) : g (path (n+8)) = g (path n) := by
  rw [path_value,path_value,p8]
theorem attached_pure (n : ℕ) : g (attached (n+16)) = g (attached n) := by
  rw [attached_value,attached_value,f16]

theorem path_least : Least (fun n => g (path n)) 8 := by
  refine ⟨⟨by decide,0,fun n _ => path_pure n⟩,?_⟩
  intro d hd
  by_contra! lt
  have test : ∀ r < 8, 0 < r → ¬ (p (0+r) = p 0 ∧ p (2+r) = p 2) := by decide +kernel
  have e := from_zero (u := fun n => g (path n)) (by decide : 0 < 8) path_pure hd
  simp only [path_value] at e
  exact test d lt hd.1 ⟨e 0,e 2⟩

theorem attached_least : Least (fun n => g (attached n)) 16 := by
  refine ⟨⟨by decide,0,fun n _ => attached_pure n⟩,?_⟩
  intro d hd
  by_contra! lt
  have test : ∀ r < 16, 0 < r → f 4 4 (15+r) ≠ f 4 4 15 := by decide +kernel
  have e := from_zero (u := fun n => g (attached n)) (by decide : 0 < 16) attached_pure hd 15
  simp only [attached_value] at e
  exact test d lt hd.1 e

theorem mismatch (b : ℕ) : ∃ k ≥ b, g (attached k) = 0 ∧ g (attached (k+8)) = 3 := by
  refine ⟨16*b+1,by omega,?_⟩
  rw [attached_value,attached_value]
  unfold f
  rw [show (16*b+1)%16=1 by omega, show (16*b+1+8)%16=9 by omega]
  decide +kernel

/-- The least path period always works eventually after attachment.
This consequence of period equality already fails. The ambient type
may be infinite, but every graph position is a finite induced graph. -/
def PathPeriodAlwaysWorks : Prop :=
  ∀ (V : Type) [DecidableEq V] (E : V → V → Prop), Simple E →
  ∀ D : Finset ℕ, D.Nonempty → (∀ d ∈ D, 0 < d) →
  ∀ (B : Finset V) (r : V), r ∈ B → Connected E B →
  ∀ P A : ℕ → Finset V, (∀ n, IsPath E (P n) n) →
    (∀ n, Attaches E B r n (A n)) →
    ∀ t, Least (fun n => grundy E D (P n)) t → Eventual (fun n => grundy E D (A n)) t

theorem negative_answer : ¬ PathPeriodAlwaysWorks := by
  intro H
  have hL : ∀ d ∈ L, 0 < d := fun _ hd => (sizes_bounds (sizes_iff.mpr hd)).1
  have h := H Vertex edge simple_edge L ⟨1,by simp [L]⟩ hL base hub hub_star
    (star_conn _) path attached path_isPath attached_spec 8 path_least
  exact absurd (attached_least.2 8 h) (by decide)

end Periods
#print axioms Periods.grundy_mex
#print axioms Periods.star_move
#print axioms Periods.tripod_value
#print axioms Periods.base_path
#print axioms Periods.path_least
#print axioms Periods.attached_least
#print axioms Periods.mismatch
#print axioms Periods.negative_answer
