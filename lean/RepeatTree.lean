import SharedTrace

namespace OrderCover
open Finset
variable {α : Type*} [DecidableEq α]

/-- Emit any subsequence of a fixed list, followed by a common ending. -/
def tree (v : List α) : List α → List α → Finset (Edge α)
  | [], s => trace v s
  | a :: l, s => insert (v,a) (tree v l s ∪ tree (move v a) l s)

theorem tree_size (v l s : List α) :
    (tree v l s).card + 1 ≤ 2^l.length * (s.length + 1) := by
  induction l generalizing v with
  | nil => simpa [tree] using trace_bound v s
  | cons a l ih =>
    rw [tree,List.length_cons,pow_succ,mul_right_comm]
    have union := card_union_le (tree v l s) (tree (move v a) l s)
    have ins := card_insert_le (v,a) (tree v l s ∪ tree (move v a) l s)
    have lft := ih v
    have rgt := ih (move v a)
    omega

theorem trace_tree (v s : List α) {u l : List α} (h : u.Sublist l) :
    trace v (u ++ s) ⊆ tree v l s := by
  induction h generalizing v with
  | slnil => simp [tree]
  | cons a _ ih =>
    rw [tree]
    exact (ih v).trans (subset_union_left.trans (subset_insert _ _))
  | cons_cons a _ ih =>
    rw [List.cons_append,trace,tree]
    exact insert_subset_insert _ ((ih _).trans subset_union_right)

/-- Putting x last initially guarantees a non-loop first move on an order
of size at least two. -/
def source (v : List α) (x : α) := v.erase x ++ [x]

theorem source_move {v : List α} (h : v.Nodup) (x : α) :
    move (source v x) x = move v x := by
  simp [move,source,List.erase_append_right _ (h.not_mem_erase (a := x))]

/-- A second move of the marker forgets its first position. -/
theorem reset (v A : List α) (x : α) :
    move (finish (move v x) A) x = move (finish v A) x := by
  suffices aux : ∀ (u w : List α), u.erase x = w.erase x →
      (finish u A).erase x = (finish w A).erase x by
    exact congrArg (List.cons x) (aux _ _ (by simp [move]))
  induction A with
  | nil => exact fun _ _ e => e
  | cons a A ih =>
    intro u w h
    apply ih (move u a) (move w a)
    by_cases e : a = x
    · simp [e,move,h]
    simp only [move,List.erase_cons_tail (show ¬ (a == x) by simpa using e)]
    rw [List.erase_comm a x,h,List.erase_comm]

/-- Iterate over markers in descending order, branching on smaller
labels in the opposite order. -/
def extra (v : List α) : List α → Finset (Edge α)
  | [] => ∅
  | x :: l => insert (source v x,x)
      (tree (move v x) l.reverse [x] ∪ extra v l)

def network (v desc : List α) := tree v desc.reverse [] ∪ extra v desc

theorem extra_size (v desc : List α) :
    (extra v desc).card + 2 ≤ 2*2^desc.length := by
  induction desc with
  | nil => simp [extra]
  | cons a l ih =>
    have b := tree_size (move v a) l.reverse [a]
    simp only [List.length_reverse,List.length_cons,List.length_nil] at b
    have u := card_union_le (tree (move v a) l.reverse [a]) (extra v l)
    have i := card_insert_le (source v a,a) (tree (move v a) l.reverse [a] ∪ extra v l)
    rw [extra,List.length_cons,pow_succ]
    omega

theorem network_size (v desc : List α) :
    (network v desc).card + 3 ≤ 3*2^desc.length := by
  have h := tree_size v desc.reverse []
  simp only [List.length_reverse,List.length_nil] at h
  have e := extra_size v desc
  have u := card_union_le (tree v desc.reverse []) (extra v desc)
  unfold network
  omega

end OrderCover

#print axioms OrderCover.tree
#print axioms OrderCover.tree_size
#print axioms OrderCover.trace_tree
#print axioms OrderCover.source
#print axioms OrderCover.source_move
#print axioms OrderCover.reset
#print axioms OrderCover.extra
#print axioms OrderCover.network
#print axioms OrderCover.extra_size
#print axioms OrderCover.network_size
