import Periods

/-!
# Least eventual periods for interval connected subtraction

Dailly (2018), §5.7 item 3, periodicity part.
For each nonempty finite connected rooted graph and N ≥ 1, appending k
vertices as a path gives a row of nimbers of least eventual period N+1.
The main results are IntervalGame.attached_least and attached_period.
-/

/-! Transport finite induced positions, including all of their followers. -/
namespace IntervalGame
open Finset Periods
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  {E : V → V → Prop} {F : W → W → Prop} {S T : Finset V} {f : V → W}

structure Embeds (E : V → V → Prop) (F : W → W → Prop) (S : Finset V) (f : V → W) : Prop where
  inj : Set.InjOn f ↑S
  edge : ∀ x ∈ S, ∀ y ∈ S, E x y ↔ F (f x) (f y)

omit [DecidableEq V] [DecidableEq W] in
theorem Embeds.restrict (e : Embeds E F S f) (sub : T ⊆ S) : Embeds E F T f :=
  ⟨fun _ hx _ hy => e.inj (sub hx) (sub hy),
   fun x hx y hy => e.edge x (sub hx) y (sub hy)⟩

omit [DecidableEq V] in
theorem Embeds.connected (e : Embeds E F S f) :
    Connected F (S.image f) ↔ Connected E S := by
  constructor
  · intro c P step x hx px y hy
    let Q := fun z => ∃ a ∈ S, f a = z ∧ P a
    have q : ∀ a ∈ S.image f, ∀ b ∈ S.image f, F a b → Q a → Q b := by
      rintro _ _ _ hb0 ed ⟨a,ha,rfl,pa⟩
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hb0
      exact ⟨b,hb,rfl,step a ha b hb ((e.edge _ ha _ hb).mpr ed) pa⟩
    obtain ⟨a,ha,eq,pa⟩ := c Q q _ (mem_image_of_mem f hx) ⟨x,hx,rfl,px⟩ _
      (mem_image_of_mem f hy)
    exact e.inj ha hy eq ▸ pa
  · intro c P step x hx px y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact c (fun z => P (f z)) (fun u hu v hv he =>
      step _ (mem_image_of_mem f hu) _ (mem_image_of_mem f hv)
        ((e.edge u hu v hv).mp he)) a ha px b hb

theorem Embeds.move (e : Embeds E F S f) (sub : T ⊆ S) (D : Finset ℕ) :
    Move F D (S.image f) (T.image f) ↔ Move E D S T := by
  have eq : S.image f \ T.image f = (S \ T).image f := by
    ext z
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_sdiff.mp h).1
      exact mem_image_of_mem f (mem_sdiff.mpr ⟨ha,fun ht =>
        (mem_sdiff.mp h).2 (mem_image_of_mem f ht)⟩)
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      obtain ⟨hs,ht⟩ := mem_sdiff.mp ha
      refine mem_sdiff.mpr ⟨mem_image_of_mem f hs,?_⟩
      intro h'
      obtain ⟨b,hb,eq⟩ := mem_image.mp h'
      exact ht (e.inj (sub hb) hs eq ▸ hb)
  have d := e.restrict (sdiff_subset : S \ T ⊆ S)
  rw [Move, Move, eq, card_image_of_injOn d.inj, d.connected, (e.restrict sub).connected,
      and_iff_right (image_subset_image (f := f) sub), and_iff_right sub]

theorem Embeds.value (e : Embeds E F S f) (D : Finset ℕ) :
    grundy F D (S.image f) = grundy E D S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    apply (grundy_mex F D _).unique
    have eq : (fun m => ∃ U, Move F D (S.image f) U ∧ grundy F D U = m) =
        (fun m => ∃ T, Move E D S T ∧ grundy E D T = m) := by
      funext m
      apply propext
      constructor
      · rintro ⟨U,h,v⟩
        obtain ⟨T,sub,rfl⟩ := subset_image_iff.mp h.1
        have ht := (e.move sub D).mp h
        rw [ih T ⟨sub,fun hs => (Nat.not_le.mpr ht.lt) (card_le_card hs)⟩ (e.restrict sub)] at v
        exact ⟨T,ht,v⟩
      · rintro ⟨T,h,v⟩
        refine ⟨_,(e.move h.1 D).mpr h,?_⟩
        rw [ih T ⟨h.1,fun hs => (Nat.not_le.mpr h.lt) (card_le_card hs)⟩ (e.restrict h.1),v]
    rw [eq]
    exact grundy_mex _ _ _

def sizes (N : ℕ) := (range (N+1)).erase 0
@[simp] theorem mem_sizes {d N : ℕ} : d ∈ sizes N ↔ 0 < d ∧ d ≤ N := by
  simp [sizes]
  omega

end IntervalGame

namespace IntervalGame
open Finset Periods

def next (i j : ℕ) := i + 1 = j ∨ j + 1 = i
def block (l h : ℕ) := range h \ range l

@[simp] theorem in_block {i l h : ℕ} : i ∈ block l h ↔ l ≤ i ∧ i < h := by
  simp [block]; omega

theorem block_size {l h : ℕ} (le : l ≤ h) : (block l h).card = h-l := by
  rw [block,card_sdiff_of_subset (range_mono le),card_range,card_range]

theorem block_conn (l h : ℕ) : Connected next (block l h) := by
  intro P step x hx px y hy
  have aux : ∀ d, ∀ z ∈ block l h, (z ≤ x + d ∧ x ≤ z + d) → P z := by
    intro d
    induction d with
    | zero =>
      intro z hz dz
      rwa [show z = x by omega]
    | succ d ih =>
      intro z hz dz
      have := in_block.mp hx
      have := in_block.mp hz
      rcases lt_trichotomy z x with lt|eq|gt
      · have hu : z+1 ∈ block l h := in_block.mpr (by omega)
        exact step _ hu _ hz (Or.inr rfl) (ih _ hu (by omega))
      · exact eq.symm ▸ px
      · have hu : z-1 ∈ block l h := in_block.mpr (by omega)
        exact step _ hu _ hz (Or.inl (by omega)) (ih _ hu (by omega))
  exact aux (x+y) y hy (by omega)

theorem as_block {S : Finset ℕ} (c : Connected next S) (ne : S.Nonempty) :
    ∃ l h, l ≤ h ∧ S = block l h := by
  let l := S.min' ne
  let m := S.max' ne
  have hl : l ∈ S := S.min'_mem ne
  have hm : m ∈ S := S.max'_mem ne
  have le : l ≤ m := S.min'_le m hm
  refine ⟨l,m+1,by omega,?_⟩
  ext i
  rw [in_block]
  constructor
  · intro hi
    exact ⟨S.min'_le i hi,Nat.lt_succ_of_le (S.le_max' i hi)⟩
  · intro hi
    by_contra gap
    have t : m < i := by
      apply c (fun z => z < i) _ l hl (by
        have : l ≠ i := fun e => gap (e ▸ hl)
        omega) m hm
      intro x _ y hy ed lt
      have : y ≠ i := fun e => gap (e ▸ hy)
      unfold next at ed
      omega
    omega

theorem mod_distinct {x y N : ℕ} (lt : x < y) (le : y ≤ x+N) :
    x % (N+1) ≠ y % (N+1) := by
  let m := N+1
  let d := y-x
  have hx := Nat.mod_lt x (show 0 < m by omega)
  change x % m ≠ y % m
  rw [show y = x+d by omega, ← Nat.mod_add_mod]
  by_cases h : x % m + d < m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),
        Nat.mod_eq_of_lt (show x % m + d - m < m by omega)]
    omega

theorem line_value (N : ℕ) (S : Finset ℕ) (c : Connected next S) :
    grundy next (sizes N) S = S.card % (N+1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    apply (grundy_mex _ _ _).unique
    constructor
    · rintro ⟨T,h,v⟩
      rw [ih T ⟨h.1,fun hs => Nat.not_le.mpr h.lt (card_le_card hs)⟩ h.2.2.2.2] at v
      have le := (mem_sizes.mp h.2.2.1).2
      rw [card_sdiff_of_subset h.1] at le
      exact mod_distinct h.lt (by omega) v
    · intro x hx
      have pos := Nat.mod_le S.card (N+1)
      have bound := Nat.mod_lt S.card (Nat.succ_pos N)
      obtain ⟨l,h,le,eq⟩ := as_block c (card_pos.mp (by omega))
      have card : S.card = h-l := by rw [eq,block_size le]
      let d := S.card % (N+1) - x
      have dx : d + x = S.card % (N+1) := Nat.sub_add_cancel hx.le
      have bd : d + x < N+1 := dx.trans_lt bound
      let T := block l (h-d)
      have sub : T ⊆ S := by
        rw [eq]
        intro i hi
        exact in_block.mpr (by have := in_block.mp hi; omega)
      have diff : S \ T = block (h-d) h := by
        rw [eq]
        ext i
        simp only [T,mem_sdiff,in_block]
        omega
      have tc : T.card = h-d-l := block_size (by omega)
      refine ⟨T,⟨sub,?_,?_,by rw [diff]; exact block_conn _ _,block_conn _ _⟩,?_⟩
      · rw [card_sdiff_of_subset sub]; omega
      · rw [card_sdiff_of_subset sub,mem_sizes]; omega
      · rw [ih T ⟨sub,fun hs => by have := card_le_card hs; omega⟩ (block_conn _ _)]
        have t : T.card = x + (N+1) * (S.card / (N+1)) := by
          have := Nat.mod_add_div S.card (N+1)
          omega
        rw [t,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx.trans bound)]

theorem path_value {V : Type} [DecidableEq V] {E : V → V → Prop}
    {S : Finset V} {n : ℕ} (N : ℕ) (p : IsPath E S n) :
    grundy E (sizes N) S = n % (N+1) := by
  obtain ⟨f,rfl,inj,edges⟩ := p
  have e : Embeds next E (range n) f :=
    ⟨fun i hi j hj => inj i (mem_range.mp hi) j (mem_range.mp hj),
     fun i hi j hj => (edges i (mem_range.mp hi) j (mem_range.mp hj)).symm⟩
  have c : Connected next (range n) := by simpa [block] using block_conn 0 n
  rw [e.value,line_value _ _ c,card_range]

end IntervalGame

/-! A common ambient graph for every extension of a fixed rooted graph. -/
namespace IntervalGame
open Finset Periods Sum
variable {V : Type} [DecidableEq V]
  {E : V → V → Prop} {r : V} {B C : Finset V} {i k N : ℕ}

def join (E : V → V → Prop) (r : V) : V ⊕ ℕ → V ⊕ ℕ → Prop
  | inl x, inl y => E x y
  | inl x, inr j | inr j, inl x => x = r ∧ j = 0
  | inr i, inr j => next i j

abbrev old (B : Finset V) : Finset (V ⊕ ℕ) := B.image inl
abbrev ray (V : Type) [DecidableEq V] (l h : ℕ) : Finset (V ⊕ ℕ) :=
  (block l h).image inr
def board (B : Finset V) (k : ℕ) := old B ∪ (range k).image (inr : ℕ → V ⊕ ℕ)

@[simp] theorem left_mem {x : V} : inl x ∈ board B k ↔ x ∈ B := by simp [board,old]
@[simp] theorem right_mem : inr i ∈ board B k ↔ i < k := by simp [board,old]
@[simp] theorem left_old {x : V} : inl x ∈ old B ↔ x ∈ B := by simp [old]
@[simp] theorem right_old : inr i ∉ old B := by simp [old]
@[simp] theorem left_ray {x : V} : inl x ∉ ray V i k := by simp [ray]
@[simp] theorem right_ray {j : ℕ} : inr j ∈ ray V i k ↔ i ≤ j ∧ j < k := by simp [ray]

@[simp] theorem board_card (B : Finset V) (k : ℕ) : (board B k).card = B.card+k := by
  have d : Disjoint (old B) ((range k).image (inr : ℕ → V ⊕ ℕ)) := by
    rw [disjoint_left]
    rintro (x|j) <;> simp
  rw [board,card_union_of_disjoint d, old, card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ Sum.inr_injective, card_range]

theorem old_conn : Connected (join E r) (old B) ↔ Connected E B :=
  (show Embeds E (join E r) B inl from
    ⟨fun _ _ _ _ h => Sum.inl.inj h,fun _ _ _ _ => Iff.rfl⟩).connected

omit [DecidableEq V] in
theorem ray_embeds : Embeds next (join E r) (block i k) inr :=
  ⟨fun _ _ _ _ h => Sum.inr.inj h,fun _ _ _ _ => Iff.rfl⟩

theorem ray_conn : Connected (join E r) (ray V i k) :=
  ray_embeds.connected.mpr (block_conn _ _)

theorem ray_value (le : i ≤ k) :
    grundy (join E r) (sizes N) (ray V i k) = (k-i) % (N+1) := by
  rw [ray,ray_embeds.value,line_value _ _ (block_conn _ _),block_size le]

theorem board_conn (hr : r ∈ B) (hc : Connected E B) :
    Connected (join E r) (board B k) := by
  intro P step x hx px y hy
  have base : ∀ a ∈ B, ∀ b ∈ B, P (inl a) → P (inl b) :=
    fun a ha b hb pa => hc (fun z => P (inl z))
      (fun _ hu _ hv h => step _ (left_mem.mpr hu) _ (left_mem.mpr hv) h) a ha pa b hb
  have reach : ∀ j < k, P (inr j) ↔ P (inl r) := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨step _ (right_mem.mpr hj) _ (left_mem.mpr hr) ⟨rfl,rfl⟩,
        step _ (left_mem.mpr hr) _ (right_mem.mpr hj) ⟨rfl,rfl⟩⟩
    | succ j ih =>
      have hj' : j < k := by omega
      apply Iff.trans _ (ih hj')
      exact ⟨step _ (right_mem.mpr hj) _ (right_mem.mpr hj') (Or.inr rfl),
        step _ (right_mem.mpr hj') _ (right_mem.mpr hj) (Or.inl rfl)⟩
  have pr : P (inl r) := by
    cases x with
    | inl a => exact base a (left_mem.mp hx) r hr px
    | inr j => exact (reach j (right_mem.mp hx)).mp px
  cases y with
  | inl b => exact base r hr b (left_mem.mp hy) pr
  | inr j => exact (reach j (right_mem.mp hy)).mpr pr

theorem base_conn (hc : Connected (join E r) (board B k)) :
    Connected E B := by
  intro P step x hx px y hy
  apply hc (Sum.elim P (fun _ => P r)) _ _ (left_mem.mpr hx) px _ (left_mem.mpr hy)
  rintro (a|i) ha (b|j) hb ed
  · exact step _ (left_mem.mp ha) _ (left_mem.mp hb) ed
  · change a = r ∧ j = 0 at ed
    rw [ed.1]; exact id
  · change b = r ∧ i = 0 at ed
    rw [ed.1]; exact id
  · exact id

theorem trim_diff (B : Finset V) (i k : ℕ) :
    board B k \ board B i = ray V i k := by
  ext x
  cases x <;> simp
  omega

theorem trim_sub (B : Finset V) (le : i ≤ k) : board B i ⊆ board B k := by
  rintro (x|j) <;> simp
  omega

theorem base_diff (B C : Finset V) (k : ℕ) :
    board B k \ board C k = old (B \ C) := by
  ext x
  cases x <;> simp

theorem base_sub (sub : C ⊆ B) (k : ℕ) : board C k ⊆ board B k := by
  rintro (x|j) <;> simp
  exact fun h => sub h

end IntervalGame

namespace IntervalGame
open Finset Periods Sum
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {r : V}
  {B C : Finset V} {S T : Finset (V ⊕ ℕ)} {i k N : ℕ}

/-- The side of a two-sided connected cut containing the root either contains
all new vertices or contains the whole base and a proper initial segment. -/
theorem root_piece (sub : S ⊆ board B k) (c : Connected (join E r) S)
    (d : Connected (join E r) (board B k \ S)) (hs : inl r ∈ S) :
    (∃ C ⊆ B, r ∈ C ∧ S = board C k) ∨ (∃ i < k, S = board B i) := by
  classical
  by_cases ex : ∃ j, j < k ∧ inr j ∉ S
  · right
    let i := Nat.find ex
    obtain ⟨hi,gap⟩ : i < k ∧ inr i ∉ S := Nat.find_spec ex
    have before : ∀ j < i, inr j ∈ S :=
      fun j hj => Classical.byContradiction fun h => Nat.find_min ex hj ⟨by omega,h⟩
    have after : ∀ j, inr j ∈ S → j < i := by
      intro j hj
      apply c (Sum.elim (fun _ => True) (fun z => z < i)) _ _ hs trivial _ hj
      rintro (x|a) hx (y|b) hy ed px
      · trivial
      · change x = r ∧ b = 0 at ed
        have ne : b ≠ i := fun eq => gap (eq ▸ hy)
        change b < i
        omega
      · trivial
      · change a + 1 = b ∨ b + 1 = a at ed
        have ne : b ≠ i := fun eq => gap (eq ▸ hy)
        change a < i at px
        change b < i
        omega
    have all : ∀ x ∈ B, inl x ∈ S := by
      intro x hx
      by_contra hn
      have h := mem_sdiff.mpr ⟨(right_mem (B := B)).mpr hi,gap⟩
      apply d (Sum.elim (fun _ => False) (fun _ => True)) _ _ h trivial _
        (mem_sdiff.mpr ⟨left_mem.mpr hx,hn⟩)
      rintro (y|a) hy (z|b) hz ed py
      · exact py
      · trivial
      · have eq : z = r := ed.1
        exact (mem_sdiff.mp hz).2 (eq.symm ▸ hs)
      · trivial
    refine ⟨i,hi,?_⟩
    ext x
    cases x with
    | inl x => rw [left_mem]; exact ⟨fun h => left_mem.mp (sub h),all x⟩
    | inr j => rw [right_mem]; exact ⟨after j,before j⟩
  · left
    refine ⟨B.filter (fun x => inl x ∈ S),filter_subset _ _,mem_filter.mpr
      ⟨left_mem.mp (sub hs),hs⟩,?_⟩
    ext x
    cases x with
    | inl x =>
      rw [left_mem,mem_filter]
      exact ⟨fun h => ⟨left_mem.mp (sub h),h⟩,And.right⟩
    | inr j =>
      rw [right_mem]
      exact ⟨fun h => right_mem.mp (sub h),fun hj => Classical.byContradiction fun hn => ex ⟨j,hj,hn⟩⟩

theorem trim_move (hr : r ∈ B) (hc : Connected E B) (lt : i < k) (le : k ≤ i+N) :
    Move (join E r) (sizes N) (board B k) (board B i) := by
  have sub := trim_sub B lt.le
  refine ⟨sub,?_,?_,by rw [trim_diff _ i k]; exact ray_conn,board_conn hr hc⟩
  · rw [card_sdiff_of_subset sub,board_card,board_card]; omega
  · rw [card_sdiff_of_subset sub,board_card,board_card,mem_sizes]; omega

theorem old_move (sub : C ⊆ B) (hr : r ∈ C) :
    Move (join E r) (sizes N) (board B k) (board C k) ↔ Move E (sizes N) B C := by
  have eq : (old (B \ C)).card = (B \ C).card :=
    card_image_of_injective _ Sum.inl_injective
  rw [Move,Move,base_diff,eq,old_conn,and_iff_right (base_sub sub k),and_iff_right sub]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨base_conn,board_conn hr⟩

theorem root_move (hr : r ∈ B) (hc : Connected E B) (le : i ≤ k) :
    Move (join E r) (sizes N) (board B k) (ray V i k) ↔ B.card + i ≤ N := by
  have eq := trim_diff B i k
  rw [← eq,Move,Finset.sdiff_sdiff_eq_self (trim_sub B le),board_card,mem_sizes,eq]
  have pos := card_pos.mpr (show B.Nonempty from ⟨_,hr⟩)
  have sub : ray V i k ⊆ board B k := by rw [← eq]; exact sdiff_subset
  exact ⟨fun h => h.2.2.1.2,fun h =>
    ⟨sub,by omega,⟨by omega,h⟩,board_conn hr hc,ray_conn⟩⟩

/-- All legal followers once at least N new vertices have been added. -/
theorem moves (hr : r ∈ B) (hc : Connected E B) (hk : N ≤ k) :
    Move (join E r) (sizes N) (board B k) T ↔
      (∃ i, i < k ∧ k ≤ i+N ∧ T = board B i) ∨
      (∃ C, r ∈ C ∧ Move E (sizes N) B C ∧ T = board C k) ∨
      (∃ i, B.card + i ≤ N ∧ T = ray V i k) := by
  constructor
  · intro h
    obtain ⟨sub,pos,legal,cd,ct⟩ := h
    have le := (mem_sizes.mp legal).2
    by_cases hs : inl r ∈ T
    · rcases root_piece sub ct cd hs with ⟨C,ss,hc',rfl⟩|⟨i,lt,rfl⟩
      · exact Or.inr (Or.inl ⟨C,hc',(old_move ss hc').mp ⟨sub,pos,legal,cd,ct⟩,rfl⟩)
      · rw [card_sdiff_of_subset sub,board_card,board_card] at le
        exact Or.inl ⟨i,lt,by omega,rfl⟩
    · have eq := Finset.sdiff_sdiff_eq_self sub
      have hs' := mem_sdiff.mpr ⟨(left_mem (k := k)).mpr hr,hs⟩
      rcases root_piece sdiff_subset cd (by rw [eq]; exact ct) hs' with
        ⟨C,_,hr',e⟩|⟨i,lt,e⟩
      · rw [e,board_card] at le
        have := card_pos.mpr (show C.Nonempty from ⟨_,hr'⟩)
        omega
      · rw [e,board_card] at le
        rw [e,trim_diff _ i k] at eq
        exact Or.inr (Or.inr ⟨i,le,eq.symm⟩)
  · rintro (⟨i,lt,le,rfl⟩|⟨C,hr',h,rfl⟩|⟨i,le,rfl⟩)
    · exact trim_move hr hc lt le
    · exact (old_move h.1 hr').mpr h
    · exact (root_move hr hc (by omega)).mpr le

end IntervalGame

namespace IntervalGame
open Finset Periods Sum
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {r : V}
  {B S : Finset V} {k N : ℕ}

noncomputable def row (E : V → V → Prop) (N : ℕ) (B : Finset V) (r : V) (k : ℕ) :=
  grundy (join E r) (sizes N) (board B k)

/-- The canonical board itself realizes the attachment, even if V is finite. -/
theorem realization (E : V → V → Prop) (B : Finset V) (r : V) (k : ℕ) :
    Attaches (join E r) (old B) (inl r) k (board B k) := by
  refine ⟨(range k).image inr,inr,⟨rfl,?_,?_⟩,?_,rfl,?_⟩
  · exact fun _ _ _ _ h => Sum.inr.inj h
  · exact fun _ _ _ _ => Iff.rfl
  · rw [disjoint_left]
    rintro (x|i) <;> simp
  · rintro (x|i) hx j _
    · simp [join]
    · exact (right_old hx).elim

/-- The listing may vary independently at every length. -/
theorem attached_value (hE : Simple E) (a : Attaches E B r k S) :
    grundy E (sizes N) S = row E N B r k := by
  obtain ⟨A,u,⟨eq,inj,edge⟩,dis,rfl,cross⟩ := a
  have mem : ∀ i < k, u i ∈ A := by
    intro i hi
    rw [eq]
    exact mem_image_of_mem u (mem_range.mpr hi)
  let f : V ⊕ ℕ → V := Sum.elim id u
  have e : Embeds (join E r) E (board B k) f := by
    constructor
    · rintro (x|i) hx (y|j) hy h
      · exact congrArg inl (show x = y from h)
      · exact (disjoint_left.mp dis (left_mem.mp hx)
          ((show u j = x from h.symm) ▸ mem _ (right_mem.mp hy))).elim
      · exact (disjoint_left.mp dis (left_mem.mp hy)
          ((show u i = y from h) ▸ mem _ (right_mem.mp hx))).elim
      · exact congrArg inr (inj i (right_mem.mp hx) j (right_mem.mp hy) h)
    · rintro (x|i) hx (y|j) hy
      · exact Iff.rfl
      · exact (cross x (left_mem.mp hx) j (right_mem.mp hy)).symm
      · exact (cross y (left_mem.mp hy) i (right_mem.mp hx)).symm.trans
          ⟨hE.1 _ _,hE.1 _ _⟩
      · exact (edge i (right_mem.mp hx) j (right_mem.mp hy)).symm
  have im : (board B k).image f = B ∪ A := by
    rw [board,image_union,old,image_image,image_image,eq]
    simp [Function.comp_def,f]
  rw [← im,e.value,row]

def listing (r : V) : ℕ → V ⊕ ℕ
  | 0 => inl r
  | i+1 => inr i

theorem singleton_path (hE : Simple E) (r : V) (k : ℕ) :
    IsPath (join E r) (board {r} k) (k+1) := by
  refine ⟨listing r,?_,?_,?_⟩
  · ext x
    rw [mem_image]
    constructor
    · cases x with
      | inl x =>
        intro hx
        have : x = r := mem_singleton.mp (left_mem.mp hx)
        exact ⟨0,mem_range.mpr (by omega),by simp [listing,this]⟩
      | inr j =>
        intro hj
        exact ⟨j+1,mem_range.mpr (Nat.succ_lt_succ (right_mem.mp hj)),rfl⟩
    · rintro ⟨(_|j),hj,rfl⟩
      · simp [listing]
      · exact right_mem.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hj))
  · rintro (_|i) _ (_|j) _ <;> simp [listing]
  · rintro (_|i) _ (_|j) _ <;> simp [listing,join,next,hE.2 r]

end IntervalGame

namespace IntervalGame
open Finset Periods Sum
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {r : V} {B : Finset V}

def pairList (s r : V) : ℕ → V ⊕ ℕ
  | 0 => inl s
  | i+1 => listing r i

theorem pair_path (hE : Simple E) {s : V} (ne : s ≠ r) (adj : E s r) (k : ℕ) :
    IsPath (join E r) (board {s,r} k) (k+2) := by
  refine ⟨pairList s r,?_,?_,?_⟩
  · ext x
    rw [mem_image]
    constructor
    · cases x with
      | inl x =>
        intro hx
        rcases mem_insert.mp (left_mem.mp hx) with eq|h
        · exact ⟨0,mem_range.mpr (by omega),congrArg inl eq.symm⟩
        · exact ⟨1,mem_range.mpr (by omega),congrArg inl (mem_singleton.mp h).symm⟩
      | inr j =>
        intro hj
        have := right_mem.mp hj
        exact ⟨j+2,mem_range.mpr (by omega),rfl⟩
    · rintro ⟨(_|(_|j)),hj,rfl⟩
      · simp [pairList]
      · simp [pairList,listing]
      · exact right_mem.mpr (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (mem_range.mp hj)))
  · rintro (_|(_|i)) _ (_|(_|j)) _ <;> simp [pairList,listing,ne,Ne.symm ne]
  · rintro (_|(_|i)) _ (_|(_|j)) _ <;>
      simp [pairList,listing,join,next,ne,hE.2 s,hE.2 r,adj,hE.1 _ _ adj]

theorem small_path (hE : Simple E) (hr : r ∈ B) (hc : Connected E B)
    (small : B.card ≤ 2) (k : ℕ) : IsPath (join E r) (board B k) (k+B.card) := by
  have pos := card_pos.mpr (show B.Nonempty from ⟨_,hr⟩)
  by_cases one : B.card = 1
  · have eq : {r} = B := eq_of_subset_of_card_le (singleton_subset_iff.mpr hr) (by simp [one])
    rw [one,← eq]
    exact singleton_path hE r k
  have two : B.card = 2 := by omega
  obtain ⟨s,hs⟩ := card_eq_one.mp (show (B.erase r).card = 1 by
    rw [card_erase_of_mem hr,two])
  have h := mem_erase.mp (show s ∈ B.erase r by rw [hs]; simp)
  have eq : B = {s,r} := by
    rw [← insert_erase hr,hs]
    ext x
    simp [or_comm]
  have adj : E s r := by
    by_contra hn
    apply h.1
    symm
    apply hc (fun x => x = s) _ _ h.2 rfl r hr
    intro x _ y hy ed ex
    rw [eq] at hy
    rcases mem_insert.mp hy with e|e
    · exact e
    · rw [ex,mem_singleton.mp e] at ed
      exact (hn ed).elim
  rw [two,eq]
  exact pair_path hE h.1 adj k

end IntervalGame

/-! A bound independent of the size of the Grundy values. -/
namespace IntervalGame
open Finset Periods

def Separated (N : ℕ) (w : ℕ → ℕ) :=
  ∀ i k, i < k → k ≤ i+N → w i ≠ w k

def Lag (N : ℕ) (w : ℕ → ℕ) (k x : ℕ) :=
  ∃ i, i < k ∧ k ≤ i+N ∧ w i = x

variable {N K : ℕ} {w : ℕ → ℕ} {ext : ℕ → ℕ → Prop}

structure StableOptions (N K : ℕ) (w : ℕ → ℕ) (ext : ℕ → ℕ → Prop) : Prop where
  sep : Separated N w
  spec : ∀ k ≥ K, IsMex (fun x => Lag N w k x ∨ ext k x) (w k)
  rep : ∀ k ≥ K, ∀ x, ext (k+(N+1)) x ↔ ext k x

namespace StableOptions
variable (a : StableOptions N K w ext)
include a

theorem weak (k : ℕ) (hk : K ≤ k) : w (k+(N+1)) ≤ w k := by
  by_contra! h
  rcases (a.spec _ (by omega : K ≤ k+(N+1))).2 _ h with ⟨i,lt,le,e⟩|e
  · exact a.sep k i (by omega) (by omega) e.symm
  · exact (a.spec k hk).1 (.inr ((a.rep _ hk _).mp e))

theorem residue (i k : ℕ) (hi : K ≤ i) (le : i ≤ k)
    (eq : i % (N+1) = k % (N+1)) : w k ≤ w i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k ≤ i + N
    · have : i = k := by
        by_contra ne
        exact mod_distinct (by omega : i < k) h eq
      exact this ▸ le_rfl
    · let j := k-(N+1)
      have e : j+(N+1) = k := by omega
      have eq' : i % (N+1) = j % (N+1) := by rw [eq,← e,Nat.add_mod_right]
      have hw := a.weak j (by omega)
      rw [e] at hw
      exact hw.trans (ih j (by omega) (by omega) eq')

theorem previous (k : ℕ) (hk : K+N ≤ k) (drop : w (k+(N+1)) < w k) :
    ∃ i, K ≤ i ∧ i < k ∧ k ≤ i+N ∧ w (i+(N+1)) < w (k+(N+1)) ∧ w (i+(N+1)) < w i := by
  rcases (a.spec k (by omega)).2 _ drop with ⟨i,lt,le,e⟩|e
  · have ne := a.sep (i+(N+1)) (k+(N+1)) (by omega) (by omega)
    have hw := a.weak i (by omega)
    exact ⟨i,by omega,lt,le,by omega,by omega⟩
  · exact ((a.spec (k+(N+1)) (by omega)).1 (.inr ((a.rep k (by omega) _).mpr e))).elim

/-- Backtracking t steps from a strict decrease visits t+1 different residues.
Record an upper bound on shifted values at the visited indices. -/
theorem residues (t k : ℕ) (hk : K + t*N ≤ k) (drop : w (k+(N+1)) < w k) :
    ∃ s : Finset ℕ, s ⊆ range (N+1) ∧ t < s.card ∧
      ∀ r ∈ s, ∃ j, K ≤ j ∧ j ≤ k ∧ j % (N+1) = r ∧ w (j+(N+1)) ≤ w (k+(N+1)) := by
  have mem := mem_range.mpr (Nat.mod_lt k (Nat.succ_pos N))
  induction t generalizing k with
  | zero =>
    refine ⟨{k % (N+1)},singleton_subset_iff.mpr mem,by simp,?_⟩
    intro r hr
    exact ⟨k,by omega,le_rfl,(mem_singleton.mp hr).symm,le_rfl⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨i,hi,lt,le,small,d⟩ := a.previous k (by omega) drop
    obtain ⟨s,sub,card,prop⟩ := ih i (by omega) d (mem_range.mpr (Nat.mod_lt i (Nat.succ_pos N)))
    have fresh : k % (N+1) ∉ s := by
      intro h
      obtain ⟨j,hj,ji,e,b⟩ := prop _ h
      have hw := a.residue (j+(N+1)) (k+(N+1)) (by omega) (by omega)
        (by rw [Nat.add_mod_right,Nat.add_mod_right,e])
      omega
    refine ⟨insert (k % (N+1)) s,insert_subset mem sub,?_,?_⟩
    · rw [card_insert_of_notMem fresh]; omega
    · intro r hr
      rcases mem_insert.mp hr with eq|h
      · exact ⟨k,by omega,le_rfl,eq.symm,le_rfl⟩
      · obtain ⟨j,hj,ji,e,b⟩ := prop _ h
        exact ⟨j,hj,by omega,e,b.trans small.le⟩

theorem periodic (k : ℕ) (hk : K + (N+1)*N ≤ k) : w (k+(N+1)) = w k := by
  apply Nat.le_antisymm (a.weak k (by omega))
  apply Nat.le_of_not_lt
  intro drop
  obtain ⟨s,sub,card,_⟩ := a.residues _ _ hk drop
  have := card_le_card sub
  rw [card_range] at this
  omega

end StableOptions

theorem least_of_period {b : ℕ} (s : Separated N w)
    (p : ∀ k ≥ b, w (k+(N+1)) = w k) : Least w (N+1) := by
  refine ⟨⟨by omega,b,p⟩,?_⟩
  rintro d ⟨pos,t,h⟩
  by_contra! lt
  exact s t (t+d) (by omega) (by omega) (h t le_rfl).symm

end IntervalGame

/-!
Interval connected subtraction. The row uses the actual finite induced game
of Periods. Only the intermediate numerical lemma abstracts from the graph.
-/
namespace IntervalGame
open Finset Periods
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {r : V}
  {B : Finset V} {A : ℕ → Finset V} {k N : ℕ}

theorem separated (hr : r ∈ B) (hc : Connected E B) : Separated N (row E N B r) := by
  intro i j lt le e
  exact (grundy_mex _ _ _).1 ⟨_,trim_move hr hc lt le,e⟩

def external (E : V → V → Prop) (N : ℕ) (B : Finset V) (r : V) (k x : ℕ) :=
  (∃ C, r ∈ C ∧ Move E (sizes N) B C ∧ row E N C r k = x) ∨
  (∃ i, B.card + i ≤ N ∧ (k-i) % (N+1) = x)

theorem options (hr : r ∈ B) (hc : Connected E B) (hk : N ≤ k) :
    IsMex (fun x => Lag N (row E N B r) k x ∨ external E N B r k x) (row E N B r k) := by
  have eq : (fun x => Lag N (row E N B r) k x ∨ external E N B r k x) =
      (fun x => ∃ T, Move (join E r) (sizes N) (board B k) T ∧
        grundy (join E r) (sizes N) T = x) := by
    funext x
    apply propext
    constructor
    · rintro (⟨i,lt,le,v⟩|⟨C,hc',h,v⟩|⟨i,le,v⟩)
      · exact ⟨_,trim_move hr hc lt le,v⟩
      · exact ⟨_,(old_move h.1 hc').mpr h,v⟩
      · exact ⟨_,(root_move hr hc (by omega : i ≤ k)).mpr le,
          (ray_value (by omega : i ≤ k)).trans v⟩
    · rintro ⟨T,h,v⟩
      rcases (moves hr hc hk).mp h with
        ⟨i,lt,le,rfl⟩|⟨C,hc',hm,rfl⟩|⟨i,le,rfl⟩
      · exact Or.inl ⟨i,lt,le,v⟩
      · exact Or.inr (.inl ⟨C,hc',hm,v⟩)
      · rw [ray_value (by omega : i ≤ k)] at v
        exact Or.inr (.inr ⟨i,le,v⟩)
  rw [eq]
  exact grundy_mex _ _ _

theorem external_rep (hk : N ≤ k)
    (child : ∀ C, r ∈ C → Move E (sizes N) B C →
      row E N C r (k+(N+1)) = row E N C r k) (x : ℕ) :
    external E N B r (k+(N+1)) x ↔ external E N B r k x := by
  apply or_congr
  · apply exists_congr
    intro C
    apply and_congr_right
    intro hr
    apply and_congr_right
    intro h
    rw [child C hr h]
  · apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    rw [show k+(N+1)-i = k-i+(N+1) by omega,Nat.add_mod_right]

/-- Sufficient start, with the path cases treated separately. -/
def start (N n : ℕ) := if n ≤ 2 then 0 else N + (n-2)*((N+1)*N)

theorem row_period (hE : Simple E) (hr : r ∈ B) (hc : Connected E B)
    (k : ℕ) (hk : start N B.card ≤ k) :
    row E N B r (k+(N+1)) = row E N B r k := by
  induction B using Finset.strongInductionOn generalizing k with
  | _ B ih =>
    by_cases small : B.card ≤ 2
    · unfold row
      rw [path_value N (small_path hE hr hc small _),path_value N (small_path hE hr hc small _),
        show k+(N+1)+B.card = k+B.card+(N+1) by omega,Nat.add_mod_right]
    let K := N + (B.card-3)*((N+1)*N)
    have init : N ≤ K := Nat.le_add_right _ _
    have cutoff : start N B.card = K + (N+1)*N := by
      rw [start,ite_eq_right small,show B.card-2 = (B.card-3)+1 by omega,Nat.succ_mul]
      exact (Nat.add_assoc _ _ _).symm
    have a : StableOptions N K (row E N B r) (external E N B r) := by
      refine ⟨separated hr hc,fun j hj => options hr hc (init.trans hj),?_⟩
      intro j hj
      apply external_rep (init.trans hj)
      intro C hr' h
      have lt := h.lt
      apply ih C ⟨h.1,fun hs => Nat.not_le.mpr lt (card_le_card hs)⟩ hr' h.2.2.2.2
      apply Nat.le_trans _ hj
      unfold start
      split
      · exact Nat.zero_le _
      · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : C.card-2 ≤ B.card-3)) _
    exact a.periodic k (cutoff ▸ hk)

theorem attached_period (hE : Simple E) (hr : r ∈ B) (hc : Connected E B)
    (ha : ∀ k, Attaches E B r k (A k)) (k : ℕ) (hk : start N B.card ≤ k) :
    grundy E (sizes N) (A (k+(N+1))) = grundy E (sizes N) (A k) := by
  rw [attached_value hE (ha _),attached_value hE (ha _),row_period hE hr hc k hk]

/-- For every positive interval and every finite connected rooted base,
the least eventual period of the nimbers is exactly N+1. -/
theorem attached_least (_hN : 0 < N) (hE : Simple E) (hr : r ∈ B)
    (hc : Connected E B) (ha : ∀ k, Attaches E B r k (A k)) :
    Least (fun k => grundy E (sizes N) (A k)) (N+1) := by
  apply least_of_period _ (attached_period hE hr hc ha)
  intro i j lt le
  dsimp only
  rw [attached_value hE (ha _),attached_value hE (ha _)]
  exact separated hr hc i j lt le

theorem canonical_least (hE : Simple E) (hr : r ∈ B) (hc : Connected E B) :
    Least (row E N B r) (N+1) :=
  least_of_period (separated hr hc) (row_period hE hr hc)

end IntervalGame
#print axioms IntervalGame.moves
#print axioms IntervalGame.path_value
#print axioms IntervalGame.attached_period
#print axioms IntervalGame.attached_least
#print axioms IntervalGame.canonical_least

namespace IntervalGame
open Periods Finset Sum
variable {V : Type} [DecidableEq V] {E : V → V → Prop} {r : V}
  {B : Finset V} {A P : ℕ → Finset V} {N : ℕ}

omit [DecidableEq V] in
theorem simple_join (h : Simple E) (r : V) : Simple (join E r) := by
  constructor
  · rintro (x|i) (y|j) ed
    · exact h.1 _ _ ed
    · exact ed
    · exact ed
    · exact Or.elim ed Or.inr Or.inl
  · rintro (x|i)
    · exact h.2 x
    · simp [join,next]

/-- The interval heap and every rooted extension have the same least
eventual period. The path family is listed independently of the extension. -/
theorem path_least (hp : ∀ k, IsPath E (P k) k) :
    Least (fun k => grundy E (sizes N) (P k)) (N+1) := by
  apply least_of_period (b := 0)
  · intro i k lt le
    dsimp only
    rw [path_value N (hp _),path_value N (hp _)]
    exact mod_distinct lt le
  · intro k _
    rw [path_value N (hp _),path_value N (hp _),Nat.add_mod_right]

/-- A positive period starting at b forces the canonical shift from b
itself. This includes the case of pure periodicity (b = 0). -/
theorem attached_from (hN : 0 < N) (hE : Simple E) (hr : r ∈ B)
    (hc : Connected E B) (ha : ∀ k, Attaches E B r k (A k)) {b t : ℕ}
    (ht : 0 < t) (rep : ∀ k ≥ b, grundy E (sizes N) (A (k+t)) = grundy E (sizes N) (A k))
    (k : ℕ) (hk : b ≤ k) :
    grundy E (sizes N) (A (k+(N+1))) = grundy E (sizes N) (A k) := by
  let w := fun j => grundy E (sizes N) (A (k+j))
  have ev : Eventual w (N+1) := by
    obtain ⟨p,c,h⟩ := (attached_least hN hE hr hc ha).1
    refine ⟨p,c,?_⟩
    intro i hi
    dsimp [w]
    rw [← Nat.add_assoc]
    exact h _ (by omega)
  have per : ∀ i, w (i+t) = w i := by
    intro i
    dsimp [w]
    rw [← Nat.add_assoc]
    exact rep _ (by omega)
  simpa [w] using from_zero ht per ev 0

end IntervalGame
#print axioms IntervalGame.simple_join
#print axioms IntervalGame.realization
#print axioms IntervalGame.path_least
#print axioms IntervalGame.attached_from
