import SharedModel
import SharedPath

set_option autoImplicit false
set_option warningAsError true

namespace OrderCover

variable {α : Type} [DecidableEq α]

/-- At the unique occurrence of the starting front, the preceding move
must differ from the second entry of the starting order. -/
private theorem simple_start_split {a b : α} {tail l r : List α}
    (nw : (l ++ a :: r).Nodup) (ne : l ≠ []) (last : l.getLast? ≠ some b) :
    (List.scanl move (a :: b :: tail) (l ++ a :: r)).Nodup := by
  have unique : ∀ u z, l ++ a :: r = u ++ a :: z → l = u := by
    intro u z e
    have nu : (u ++ a :: z).Nodup := e ▸ nw
    have hl : a ∉ l := fun h => nw.disjoint h (by simp)
    have hu : a ∉ u := fun h => nu.disjoint h (by simp)
    apply List.append_inj_left e
    simpa [List.idxOf_append, hl, hu] using congrArg (List.idxOf a) e
  apply simple_pair nw
  · exact fun z e => ne (unique [] z e)
  · intro u z e
    apply last
    exact List.getLast?_eq_some_iff.mpr ⟨u, unique (u ++ [b]) z (by
      rw [List.append_assoc]
      exact e)⟩

private theorem simple_start_final {a b x : α} {tail w : List α}
    (nw : (w ++ [x]).Nodup) (ne : w ≠ []) (fresh : a ∉ w)
    (last : w.getLast? ≠ some b) :
    (List.scanl move (a :: b :: tail) (w ++ [x])).Nodup := by
  by_cases h : a = x
  · subst x
    exact simple_start_split nw ne last
  · exact path_nodup (List.nodup_cons.mpr ⟨by simp [fresh, h], nw⟩)

theorem simple_start (pre rest t R : List α) (x : α)
    (hc : 3 ≤ (pre ++ rest).length) (nd : (pre ++ rest ++ R).Nodup)
    (out : x ∉ pre ++ R) (ne : pre ++ R ≠ []) :
    (List.scanl move (finish (seedOrder (pre ++ rest) t) rest.reverse)
      (pre.reverse ++ R ++ [x])).Nodup := by
  have nw : (pre.reverse ++ R ++ [x]).Nodup := by
    have base : (pre.reverse ++ R).Nodup :=
      (List.nodup_reverse.mpr nd.of_append_left.of_append_left).append nd.of_append_right
        (fun _ h => nd.disjoint (List.mem_append.mpr (.inl (List.mem_reverse.mp h))))
    rw [List.nodup_middle, List.append_nil, List.nodup_cons]
    exact ⟨by simpa using out, base⟩
  have nonempty : pre.reverse ++ R ≠ [] := by simpa using ne
  have away : ∀ y ∈ rest, y ∉ pre.reverse ++ R := by
    intro y hy h
    rcases List.mem_append.mp h with hp | hr
    · exact nd.of_append_left.disjoint (List.mem_reverse.mp hp) hy
    · exact nd.disjoint (List.mem_append.mpr (.inr hy)) hr
  match rest with
  | [] =>
    match pre with
    | [] | [_] | [_, _] => simp at hc
    | p :: q :: c :: cs =>
      have rev : (p :: q :: c :: cs).reverse ++ R ++ [x] =
          (c :: cs).reverse ++ q :: p :: (R ++ [x]) := by simp
      rw [rev] at nw ⊢
      rw [List.append_nil, seedOrder]
      have cp : c ≠ p := by
        intro h
        exact (List.nodup_cons.mp (show (p :: q :: c :: cs).Nodup by
          simpa using nd.of_append_left)).1 (by simp [h])
      exact simple_start_split nw (by simp) (by simpa using cp)
  | [a] =>
    match pre with
    | [] | [_] => simp at hc
    | p :: q :: ps =>
      have qa : q ≠ a := fun h => away q (by simp [h]) (by simp)
      change (List.scanl move (a :: (q :: p :: ((ps ++ [a]) ++ t)).erase a) _).Nodup
      rw [List.erase_cons_tail (by simpa using qa)]
      apply simple_start_final nw nonempty (away a (by simp))
      have qp : q ≠ p := fun h => (List.nodup_cons.mp
        nd.of_append_left.of_append_left).1 (by simp [h])
      have qr : q ∉ R := nd.disjoint (by simp)
      rw [List.reverse_cons, List.append_assoc, List.singleton_append,
        List.getLast?_append_cons]
      exact fun h => (show q ∉ p :: R by simp [qp, qr]) (List.mem_of_getLast? h)
  | a :: b :: s =>
    have ab : b ≠ a := fun h =>
      (List.nodup_cons.mp nd.of_append_left.of_append_right).1 (by simp [h])
    simp only [finish, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, move]
    rw [List.erase_cons_tail (by simpa using ab)]
    exact simple_start_final nw nonempty (away a (by simp))
      (fun h => away b (by simp) (List.mem_of_getLast? h))

end OrderCover
