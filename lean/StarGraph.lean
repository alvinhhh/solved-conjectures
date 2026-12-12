import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Find

/-! Connected subtraction on finite induced subgraphs. Connectivity is the
edge-cut definition, vacuous on the empty set. The move size is positive. -/
namespace StarPlay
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
end StarPlay

namespace Reduction
open Finset StarPlay
abbrev Arm := ℕ
inductive Vertex | hub | tip (a : Arm) (i : ℕ) deriving DecidableEq
open Vertex
abbrev Board := Finset Vertex

/-- Indices on each ray start at zero, one step from the hub. -/
def edge : Vertex → Vertex → Prop
  | hub, hub => False
  | hub, tip _ i | tip _ i, hub => i = 0
  | tip a i, tip b j => a = b ∧ (i + 1 = j ∨ j + 1 = i)

theorem edge_symm {x y : Vertex} : edge x y → edge y x := by
  cases x <;> cases y <;> simp [edge, eq_comm, or_comm]

def seg (a : Arm) (l n : ℕ) : Board := (range n).image (fun i => tip a (l+i))
def width (A : List ℕ) (a : ℕ) := A[a]?.getD 0

def rays : ℕ → List ℕ → Board
  | _, [] => ∅
  | a, x::L => seg a 0 x ∪ rays (a+1) L

def star (A : List ℕ) : Board := insert hub (rays 0 A)

variable {a b : Arm} {i j l n : ℕ} {S T : Board} {w : List ℕ}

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
@[simp] theorem hub_rays (a : ℕ) (A : List ℕ) : hub ∉ rays a A := by
  induction A generalizing a <;> simp_all [rays]
@[simp] theorem width_zero (x : ℕ) (A : List ℕ) : width (x::A) 0 = x := rfl
@[simp] theorem width_succ (x : ℕ) (A : List ℕ) (b : ℕ) :
    width (x::A) (b+1) = width A b := rfl
@[simp] theorem width_nil (b : ℕ) : width [] b = 0 := by simp [width]
theorem tip_rays (A : List ℕ) (a b i : ℕ) :
    tip b i ∈ rays a A ↔ a ≤ b ∧ i < width A (b-a) := by
  induction A generalizing a with
  | nil => simp [rays]
  | cons x L ih =>
    rw [rays,mem_union,tip_seg,ih]
    rcases lt_trichotomy b a with h|rfl|h
    · simp [show b ≠ a by omega,show ¬a ≤ b by omega,show ¬a+1 ≤ b by omega]
    · simp
    · rw [show b-a=b-(a+1)+1 by omega,width_succ]
      simp [show b ≠ a by omega,show a ≤ b by omega,show a+1 ≤ b by omega]
@[simp] theorem hub_star : hub ∈ star w := by simp [star]
@[simp] theorem tip_star : tip a i ∈ star w ↔ i < width w a := by simp [star,tip_rays]
@[simp] theorem rays_card (a : ℕ) (A : List ℕ) : (rays a A).card = A.sum := by
  induction A generalizing a with
  | nil => simp [rays]
  | cons x L ih =>
    rw [rays,card_union_of_disjoint,seg_card,ih,List.sum_cons]
    rw [disjoint_left]
    rintro (_|⟨b,i⟩) h
    · exact (hub_seg h).elim
    have e := (tip_seg.mp h).1
    intro q
    have := (tip_rays _ _ _ _).mp q
    subst b; exact Nat.not_succ_le_self _ this.1
@[simp] theorem star_card : (star w).card = w.sum + 1 := by
  rw [star,card_insert_of_notMem (by simp),rays_card]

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

theorem star_conn (w : List ℕ) : Connected edge (star w) := by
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
    ∃ a l n, l+n ≤ width w a ∧ S = seg a l n := by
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
        ⟨width w a,fun h => by have := tip_star.mp (sub h); omega⟩
      let n := Nat.find miss
      have hn : tip a (l+n) ∉ S := Nat.find_spec miss
      have low : ∀ d < n, tip a (l+d) ∈ S :=
        fun _ hd => of_not_not (Nat.find_min miss hd)
      refine ⟨a,l,n,?_,?_⟩
      · by_contra! big
        have h := tip_star.mp (sub (low (width w a-l) (by omega)))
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
  · exact ⟨0,0,0,by omega,by simp [not_nonempty_iff_eq_empty.mp ne,seg]⟩

theorem suffix (sub : S ⊆ star w) (c : Connected edge S) (nh : hub ∉ S)
    (rest : Connected edge (star w \ S)) :
    ∃ a l, l ≤ width w a ∧ S = seg a l (width w a - l) := by
  obtain ⟨a,l,n,le,rfl⟩ := noHub_segment sub c nh
  by_cases hn : n = 0
  · exact ⟨a,width w a,le_rfl,by simp [hn,seg]⟩
  have eq : l+n = width w a := by
    by_contra h
    have gap : tip a l ∉ star w \ seg a l n := by simp; omega
    have endpt : tip a (l+n) ∈ star w \ seg a l n := by simp; omega
    obtain ⟨k,hk,_⟩ := beyond rest gap endpt (by omega) hub (by simp)
    contradiction
  exact ⟨a,l,by omega,by rw [show width w a - l = n by omega]⟩

def trim (w : List ℕ) (a d : ℕ) := w.set a (width w a - d)
theorem width_trim (w : List ℕ) (a b d : ℕ) :
    width (trim w a d) b = if b = a then width w a - d else width w b := by
  induction w generalizing a b with
  | nil => simp [trim]
  | cons x L ih =>
    cases a <;> cases b <;> simp [trim] at *; apply ih

def tail (w : List ℕ) (a : Arm) (d : ℕ) := seg a (width w a - d) d

theorem tail_sub (h : n ≤ width w a) : tail w a n ⊆ star w := by
  intro x hx
  cases x with
  | hub => exact hub_star
  | tip b m =>
    obtain ⟨rfl,_,hi⟩ := tip_seg.mp hx
    exact tip_star.mpr (by omega)

theorem cut (h : n ≤ width w a) : star w \ tail w a n = star (trim w a n) := by
  ext x
  cases x with
  | hub => simp [tail]
  | tip b m =>
    by_cases eq : b = a
    · subst b; simp [tail,width_trim]; omega
    · simp [tail,width_trim,eq]

theorem cut_card (h : n ≤ width w a) : (star (trim w a n)).card = (star w).card - n := by
  rw [← cut h, card_sdiff_of_subset (tail_sub h),tail,seg_card]

theorem split_star (sub : T ⊆ star w) (c : Connected edge T)
    (cc : Connected edge (star w \ T)) :
    ∃ a d, d ≤ width w a ∧ (T = star (trim w a d) ∨ T = tail w a d) := by
  by_cases h : hub ∈ T
  · have q : star w \ (star w \ T) = T := Finset.sdiff_sdiff_eq_self sub
    obtain ⟨a,l,le,eq⟩ := suffix (sdiff_subset : star w \ T ⊆ star w) cc
      (by simp [h]) (by rw [q]; exact c)
    refine ⟨a,width w a-l,by omega,Or.inl ?_⟩
    rw [← cut (show width w a-l ≤ width w a by omega),tail,show width w a-(width w a-l)=l by omega,← eq,q]
  · obtain ⟨a,l,le,eq⟩ := suffix sub c h cc
    exact ⟨a,width w a-l,by omega,Or.inr (by rw [tail,show width w a-(width w a-l)=l by omega,eq])⟩

/-- Complete move classification, including an empty survivor as a length-zero tail. -/
theorem star_move {L : Finset ℕ} :
    Move edge L (star w) T ↔
      ∃ a d, d ≤ width w a ∧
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


end Reduction
