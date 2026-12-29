import DuelSize

/-! A full binary tree records which pairs are merged. Its root probability
depends only on its number of leaves, while its total loss depends on shape. -/
namespace DegreeGap.Duel
noncomputable section

inductive Tree where
  | leaf
  | fork (left right : Tree)

namespace Tree

def size : Tree → ℕ
  | leaf => 1
  | fork a b => a.size + b.size

def height : Tree → ℕ
  | leaf => 0
  | fork a b => max a.height b.height + 1

def prob : Tree → ℝ
  | leaf => 1
  | fork a b => a.prob*b.prob/2

def cost : Tree → ℝ
  | leaf => 0
  | fork a b => a.cost + b.cost + (fork a b).prob

theorem size_pos (a : Tree) : 0 < a.size := by
  induction a with
  | leaf => exact Nat.zero_lt_one
  | fork a b ha hb => rw [size]; omega

theorem height_lt (a : Tree) : a.height < a.size := by
  induction a with
  | leaf => exact Nat.zero_lt_one
  | fork a b ha hb => rw [height,size]; omega

theorem prob_pos (a : Tree) : 0 < a.prob := by
  induction a with
  | leaf => exact zero_lt_one
  | fork a b ha hb => rw [prob]; positivity

theorem cost_nonneg (a : Tree) : 0 ≤ a.cost := by
  induction a with
  | leaf => exact le_rfl
  | fork a b ha hb => rw [cost]; exact add_nonneg (add_nonneg ha hb) (prob_pos _).le

theorem prob_size (a : Tree) : a.prob = (1/2 : ℝ)^(a.size-1) := by
  induction a with
  | leaf => simp [size,prob]
  | fork a b ha hb =>
    have he : a.size + b.size - 1 = a.size-1 + (b.size-1) + 1 := by
      have := a.size_pos
      have := b.size_pos
      omega
    rw [prob,ha,hb,size,he,pow_add,pow_add,pow_one]
    ring

def balanced : ℕ → Tree
  | 0 => leaf
  | s+1 => fork (balanced s) (balanced s)

theorem balanced_size (s : ℕ) : (balanced s).size = 2^s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [balanced,size,ih,pow_succ]; omega

theorem balanced_height (s : ℕ) : (balanced s).height = s := by
  induction s with
  | zero => rfl
  | succ s ih => rw [balanced,height,ih,max_self]

theorem balanced_prob (s : ℕ) : (balanced s).prob = level s := by
  rw [prob_size,balanced_size,level_power]

end Tree
end
end DegreeGap.Duel

/-! The tournament proof uses only finite fair branching. A realization
property extracts one deterministic input, rather than a policy-dependent
choice of a row based on the realized used set. -/
namespace DegreeGap.Duel
noncomputable section

structure Mix (X : Type) where
  onPath : X → Prop
  mean : (X → ℝ) → ℝ
  const : ∀ a, mean (fun _ => a) = a
  add : ∀ f g, mean (fun x => f x + g x) = mean f + mean g
  divide : ∀ f, mean (fun x => f x / 2) = mean f / 2
  mono : ∀ {f g}, (∀ x, onPath x → f x ≤ g x) → mean f ≤ mean g
  witness : ∀ f, ∃ x, onPath x ∧ mean f ≤ f x

namespace Mix
variable {X : Type}

def point (x : X) : Mix X where
  onPath y := y = x
  mean f := f x
  const _ := rfl
  add _ _ := rfl
  divide _ := rfl
  mono := fun h => h x rfl
  witness _ := ⟨x,rfl,le_rfl⟩

def branch (e : Mix X) (left right : X → X) : Mix X where
  onPath y := ∃ x, e.onPath x ∧ (y = left x ∨ y = right x)
  mean f := e.mean (fun x => (f (left x) + f (right x))/2)
  const a := by rw [e.const]; ring
  add f g := by
    have he : (fun x => (f (left x) + g (left x) + (f (right x) + g (right x)))/2) =
        (fun x => (f (left x)+f (right x))/2 + (g (left x)+g (right x))/2) := by
      funext; ring
    rw [he,e.add]
  divide f := by
    have he : (fun x => (f (left x)/2 + f (right x)/2)/2) =
        (fun x => ((f (left x)+f (right x))/2)/2) := by
      funext; ring
    rw [he,e.divide]
  mono := by
    intro f g h
    apply e.mono
    intro x hx
    exact div_le_div_of_nonneg_right
      (add_le_add (h _ ⟨x,hx,Or.inl rfl⟩) (h _ ⟨x,hx,Or.inr rfl⟩)) (by norm_num)
  witness f := by
    obtain ⟨x,hx,hb⟩ := e.witness (fun x => (f (left x)+f (right x))/2)
    rcases le_total (f (left x)) (f (right x)) with h|h
    · exact ⟨right x,⟨x,hx,Or.inr rfl⟩,hb.trans (by linarith only [h])⟩
    · exact ⟨left x,⟨x,hx,Or.inl rfl⟩,hb.trans (by linarith only [h])⟩

theorem transfer (e : Mix X) (left right : X → X) (f g : X → ℝ)
    (h : ∀ x, e.onPath x → f x ≤ (g (left x) + g (right x))/2) :
    e.mean f ≤ (e.branch left right).mean g := e.mono h

end Mix
end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset
noncomputable section

variable {V S B C : Block} {i j : ℕ}

theorem clear_nonneg (S B : Block) : 0 ≤ clearSet S B := by
  rw [clearSet]; split <;> norm_num

private theorem one_survives (ne : i ≠ j) (hm : Allowed {i,j} B C) (hi : i ∉ B)
    (hj : j ∉ B) : i ∉ C ∨ j ∉ C := by
  by_contra! he
  have hs : ({i,j} : Block) ⊆ C \ B :=
    insert_subset (mem_sdiff.mpr ⟨he.1,hi⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨he.2,hj⟩))
  have h2 := (card_le_card hs).trans hm.2.2
  rw [card_eq_two.mpr ⟨i,j,ne,rfl⟩] at h2
  omega

theorem clear_pair (ne : i ≠ j) (hd : Disjoint S ({i,j} : Block))
    (hm : Allowed {i,j} B C) :
    clearSet (insert i (insert j S)) B ≤
      clearSet (insert i S) C + clearSet (insert j S) C := by
  by_cases he : Disjoint (insert i (insert j S)) B
  · rw [clearSet,ite_eq_left he]
    obtain ⟨hi,hj,hb⟩ := (show i ∉ B ∧ j ∉ B ∧ Disjoint S B by
      simpa only [disjoint_insert_left] using he)
    have hc : Disjoint S C := by
      apply disjoint_left.mpr
      intro t ht hm'
      exact disjoint_left.mp hd ht (hm.2.1 (mem_sdiff.mpr ⟨hm',disjoint_left.mp hb ht⟩))
    rcases one_survives ne hm hi hj with hn|hn
    · exact le_add_of_le_of_nonneg
        (by rw [clearSet,ite_eq_left (disjoint_insert_left.mpr ⟨hn,hc⟩)]) (clear_nonneg ..)
    · exact le_add_of_nonneg_of_le (clear_nonneg ..)
        (by rw [clearSet,ite_eq_left (disjoint_insert_left.mpr ⟨hn,hc⟩)])
  rw [clearSet,ite_eq_right he]
  exact add_nonneg (clear_nonneg ..) (clear_nonneg ..)

theorem vac_survives (P : RandomPolicy V) (h : History) (ne : i ≠ j)
    (hd : Disjoint S ({i,j} : Block)) :
    vac P h (insert i (insert j S)) ≤
      vac P ({i,j}::h) (insert i S) + vac P ({i,j}::h) (insert j S) := by
  have he := transport P h {i,j} (clearSet (insert i (insert j S)))
    (fun C => clearSet (insert i S) C + clearSet (insert j S) C)
    (fun _ _ hm => clear_pair ne hd hm)
  simpa only [vac,RandomPolicy.avg,mul_add,sum_add_distrib] using he

theorem vac_discard (P : RandomPolicy V) (h : History) (ne : i ≠ j) :
    vac P h {i,j} ≤ vac P ({i,j}::h) {i} + vac P ({i,j}::h) {j} :=
  vac_survives P h ne (S:=∅) (by simp)

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

structure Board where
  h : History
  retired : Block
  cell : ℕ → ℕ

def Board.labels (x : Board) (S : Block) : Block := S.image x.cell

def Board.play (x : Board) (i a b : ℕ) : Board :=
  ⟨{a,b}::x.h,insert b x.retired,fun t => if t=i then a else x.cell t⟩

def Board.left (i j : ℕ) (x : Board) : Board := x.play i (x.cell i) (x.cell j)
def Board.right (i j : ℕ) (x : Board) : Board := x.play i (x.cell j) (x.cell i)

def raiseAt (d : ℕ → Tree) (i j : ℕ) : ℕ → Tree :=
  fun t => if t=i then Tree.fork (d i) (d j) else d t

structure Ready (k : ℕ) (V S : Block) (d : ℕ → Tree) (x : Board) : Prop where
  ok : Both k 2 V x.h
  taken : Matching x.h x.retired
  inside : x.retired ⊆ V
  time : x.h.length = x.retired.card
  count : x.retired.card + S.card = V.card
  belongs : ∀ i ∈ S, x.cell i ∈ V
  spare : ∀ i ∈ S, x.cell i ∉ x.retired
  depth : ∀ i ∈ S, visits x.h (x.cell i) ≤ (d i).height
  inj : ∀ i ∈ S, ∀ j ∈ S, x.cell i = x.cell j → i = j

variable {k i j a b : ℕ} {d : ℕ → Tree} {x : Board} {V T S : Block}

theorem Board.play_cell (x : Board) (i a b : ℕ) : (x.play i a b).cell i = a :=
  ite_eq_left rfl

theorem Board.labels_insert (x : Board) (i : ℕ) (S : Block) :
    x.labels (insert i S) = insert (x.cell i) (x.labels S) := image_insert ..

theorem Board.play_labels (x : Board) (a b : ℕ) (hi : i ∉ T) :
    (x.play i a b).labels T = x.labels T := by
  apply image_congr
  intro t ht
  exact ite_eq_right (fun he : t = i => hi (he ▸ ht))

theorem Ready.diff (r : Ready k V (insert i (insert j S)) d x) (ne : i ≠ j) :
    x.cell i ≠ x.cell j :=
  fun he => ne (r.inj _ (mem_insert_self ..) _ (mem_insert_of_mem (mem_insert_self ..)) he)

theorem Ready.clean (r : Ready k V (insert i (insert j S)) d x)
    (hi : i ∉ S) (hj : j ∉ S) (ht : T ⊆ S) :
    Disjoint (x.labels T) ({x.cell i,x.cell j} : Block) := by
  apply disjoint_left.mpr
  intro u hu hp
  obtain ⟨t,hT,rfl⟩ := mem_image.mp hu
  have hm : t ∈ insert i (insert j S) := mem_insert_of_mem (mem_insert_of_mem (ht hT))
  rcases mem_insert.mp hp with e|e
  · exact hi ((r.inj t hm i (mem_insert_self ..) e) ▸ ht hT)
  · exact hj ((r.inj t hm j (mem_insert_of_mem (mem_insert_self ..))
      (mem_singleton.mp e)) ▸ ht hT)

theorem Ready.move (r : Ready k V (insert i (insert j S)) d x)
    (hi : i ∉ S) (hj : j ∉ S) (ne : i ≠ j) (hk : (Tree.fork (d i) (d j)).height ≤ k)
    (hab : ({a,b} : Block) = {x.cell i,x.cell j}) (hne : a ≠ b) :
    Ready k V (insert i S) (raiseAt d i j) (x.play i a b) := by
  have hA : i ∈ insert i (insert j S) := mem_insert_self ..
  have hB : j ∈ insert i (insert j S) := mem_insert_of_mem (mem_insert_self ..)
  have attr (t : ℕ) (ht : t ∈ ({a,b} : Block)) :
      t ∈ V ∧ t ∉ x.retired ∧ visits x.h t ≤ max (d i).height (d j).height := by
    rw [hab,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact ⟨r.belongs i hA,r.spare i hA,(r.depth i hA).trans (le_max_left ..)⟩
    · exact ⟨r.belongs j hB,r.spare j hB,(r.depth j hB).trans (le_max_right ..)⟩
  have ha := attr _ (mem_insert_self ..)
  have hb := attr b (mem_insert_of_mem (mem_singleton_self b))
  have hsub : ({a,b} : Block) ⊆ V := fun t ht => (attr t ht).1
  have hOk : Both k 2 V ({a,b}::x.h) := by
    constructor
    · intro U hu
      rcases List.mem_cons.mp hu with rfl|hm
      · exact ⟨hsub,(card_eq_two.mpr ⟨a,b,hne,rfl⟩).le⟩
      · exact r.ok.1 U hm
    · intro t
      rw [visits]
      split
      · rename_i ht; exact (Nat.succ_le_succ (attr _ ht).2.2).trans hk
      · exact r.ok.2 t
  have other (t : ℕ) (ht : t ∈ S) :
      (x.play i a b).cell t = x.cell t ∧ x.cell t ∉ ({a,b} : Block) ∧
      t ∈ insert i (insert j S) ∧ t ≠ i := by
    have nt : t ≠ i := fun he => hi (he ▸ ht)
    exact ⟨ite_eq_right nt,hab.symm ▸ disjoint_left.mp (r.clean hi hj (Subset.refl S))
      (mem_image_of_mem x.cell ht),mem_insert_of_mem (mem_insert_of_mem ht),nt⟩
  refine ⟨hOk,.edge r.taken (mem_insert_of_mem (mem_singleton_self b)) hb.2.1,
    insert_subset hb.1 r.inside,?_,?_,?_,?_,?_,?_⟩
  · change (({a,b} : Block) :: x.h).length = (insert b x.retired).card
    rw [List.length_cons,card_insert_of_notMem hb.2.1,r.time]
  · have hh := r.count
    rw [card_insert_of_notMem (by simp [ne,hi]),card_insert_of_notMem hj] at hh
    change (insert b x.retired).card + _ = _
    rw [card_insert_of_notMem hb.2.1,card_insert_of_notMem hi]
    omega
  · intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · rw [Board.play_cell]; exact ha.1
    · rw [(other t ht).1]; exact r.belongs t (other t ht).2.2.1
  · intro t ht
    change (x.play i a b).cell t ∉ insert b x.retired
    rcases mem_insert.mp ht with rfl|ht
    · rw [Board.play_cell]; simp [hne,ha.2.1]
    rw [(other t ht).1]
    intro h
    rcases mem_insert.mp h with e|e
    · exact (other t ht).2.1 (mem_insert_of_mem (mem_singleton.mpr e))
    · exact r.spare t (other t ht).2.2.1 e
  · intro t ht
    change visits ({a,b}::x.h) ((x.play i a b).cell t) ≤ _
    rcases mem_insert.mp ht with rfl|ht
    · rw [Board.play_cell,visits,ite_eq_left (mem_insert_self ..),raiseAt,ite_eq_left rfl,
        Tree.height]
      exact Nat.succ_le_succ ha.2.2
    · obtain ⟨he,hn,hm,nt⟩ := other t ht
      rw [he,visits,ite_eq_right hn,raiseAt,ite_eq_right nt]
      exact r.depth t hm
  · intro u hu v hv he
    rcases mem_insert.mp hu with hu'|hu'
    · subst u
      rcases mem_insert.mp hv with hv'|hv'
      · exact hv'.symm
      rw [Board.play_cell,(other v hv').1] at he
      exact ((other v hv').2.1 (mem_insert.mpr (Or.inl he.symm))).elim
    rcases mem_insert.mp hv with hv'|hv'
    · subst v
      rw [(other u hu').1,Board.play_cell] at he
      exact ((other u hu').2.1 (mem_insert.mpr (Or.inl he))).elim
    rw [(other u hu').1,(other v hv').1] at he
    exact r.inj _ (other u hu').2.2.1 _ (other v hv').2.2.1 he

end
end DegreeGap.Duel

namespace DegreeGap.Duel
open Finset Caps
noncomputable section

variable {k i j : ℕ} {d : ℕ → Tree} {x : Board} {Z V T S : Block} {P : RandomPolicy Z}

def gap (P : RandomPolicy Z) (x : Board) : ℝ :=
  ∑ t ∈ x.retired, vac P x.h {t}

def tests (P : RandomPolicy Z) (S : Block) (x : Board) : ℝ := vac P x.h (x.labels S)

def due (d : ℕ → Tree) (S : Block) : ℝ := ∏ i ∈ S, (d i).prob

structure Forest (k : ℕ) (V : Block) (P : RandomPolicy Z) (S : Block) (d : ℕ → Tree) (e : Mix Board) :
    Prop where
  safe : ∀ x, e.onPath x → Ready k V S d x
  joint : ∀ T, T ⊆ S → due d T ≤ e.mean (tests P T)

def branchPair (e : Mix Board) (i j : ℕ) : Mix Board :=
  e.branch (Board.left i j) (Board.right i j)

theorem due_tail (d : ℕ → Tree) (hi : i ∉ T) : due (raiseAt d i j) T = due d T := by
  apply prod_congr rfl
  intro t ht
  rw [raiseAt,ite_eq_right (fun he : t = i => hi (he ▸ ht))]

theorem due_pair (hi : i ∉ T) (hj : j ∉ T) (ne : i ≠ j) :
    due (raiseAt d i j) (insert i T) = due d (insert i (insert j T))/2 := by
  have hu : raiseAt d i j i = Tree.fork (d i) (d j) := ite_eq_left rfl
  have ha : i ∉ insert j T := by simp [ne,hi]
  calc
    _ = (raiseAt d i j i).prob * due (raiseAt d i j) T := prod_insert hi
    _ = _ := by
      rw [hu,due_tail d hi,Tree.prob]
      unfold due
      rw [prod_insert ha,prod_insert hj]; ring

theorem tests_skip (P : RandomPolicy Z) (r : Ready k V (insert i (insert j S)) d x)
    (hi : i ∉ S) (hj : j ∉ S) (ht : T ⊆ S) :
    tests P T x ≤ (tests P T (Board.left i j x) + tests P T (Board.right i j x))/2 := by
  have ht' : i ∉ T := fun h => hi (ht h)
  have hs := r.clean hi hj ht
  simp only [tests,Board.left,Board.right,Board.play_labels _ _ _ ht']
  change _ ≤ (vac P ({x.cell i,x.cell j}::x.h) (x.labels T) +
    vac P ({x.cell j,x.cell i}::x.h) (x.labels T))/2
  rw [pair_comm (x.cell j),vac_miss P x.h hs]
  linarith

theorem tests_hit (P : RandomPolicy Z) (r : Ready k V (insert i (insert j S)) d x)
    (hi : i ∉ S) (hj : j ∉ S) (ne : i ≠ j) (ht : T ⊆ S) :
    tests P (insert i (insert j T)) x / 2 ≤
      (tests P (insert i T) (Board.left i j x) + tests P (insert i T) (Board.right i j x))/2 := by
  have ht' : i ∉ T := fun h => hi (ht h)
  simp only [tests,Board.left,Board.right,Board.labels_insert,
    Board.play_labels _ _ _ ht',Board.play_cell]
  change _ ≤ (vac P ({x.cell i,x.cell j}::x.h) (insert (x.cell i) (x.labels T)) +
    vac P ({x.cell j,x.cell i}::x.h) (insert (x.cell j) (x.labels T)))/2
  rw [pair_comm (x.cell j)]
  exact div_le_div_of_nonneg_right (vac_survives P x.h (r.diff ne) (r.clean hi hj ht))
    (by norm_num)

variable {e : Mix Board}

theorem Forest.merge (r : Forest k V P (insert i (insert j S)) d e)
    (hi : i ∉ S) (hj : j ∉ S) (ne : i ≠ j) (hk : (Tree.fork (d i) (d j)).height ≤ k) :
    Forest k V P (insert i S) (raiseAt d i j) (branchPair e i j) := by
  constructor
  · rintro y ⟨x,hx,rfl|rfl⟩
    · exact (r.safe x hx).move hi hj ne hk rfl ((r.safe x hx).diff ne)
    · exact (r.safe x hx).move hi hj ne hk (pair_comm ..) ((r.safe x hx).diff ne).symm
  intro T ht
  by_cases hm : i ∈ T
  · have hs : T.erase i ⊆ S := by
      intro t ht'
      obtain ⟨hn,hh⟩ := mem_erase.mp ht'
      exact (mem_insert.mp (ht hh)).resolve_left hn
    have hu := r.joint (insert i (insert j (T.erase i)))
      (insert_subset_insert i (insert_subset_insert j hs))
    conv_lhs => rw [← insert_erase hm]
    conv_rhs => rw [← insert_erase hm]
    rw [due_pair (T:=T.erase i) (by simp) (fun h => hj (hs h)) ne]
    refine (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← e.divide]
    exact e.transfer _ _ _ _ fun x hx => tests_hit P (r.safe x hx) hi hj ne hs
  have hs : T ⊆ S := by
    intro t hu
    exact (mem_insert.mp (ht hu)).resolve_left (fun he => hm (he ▸ hu))
  rw [due_tail d hm]
  exact (r.joint T (hs.trans ((subset_insert j S).trans (subset_insert i _)))).trans
    (e.transfer _ _ _ _ fun x hx => tests_skip P (r.safe x hx) hi hj hs)

end
end DegreeGap.Duel
