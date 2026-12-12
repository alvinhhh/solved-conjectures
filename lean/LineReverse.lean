import LineCross

namespace KuhnLine.Box
open Node
variable {p d n : ℕ} (f : Paint n p) (hp : 0 < p)

theorem reverse_up (b : Box p d) {s : ℤ} (e : edge f b.node s none) :
    reverseEdge f hp b.node (b.cross hp none) s := by
  change d < n ∧ ∃ P : Order (d+1), (∀ i, P i = b.labels f i) ∧
      -direction b.steps P = s at e
  obtain ⟨hd,P,a,rfl⟩ := e
  obtain ⟨p',sg⟩ := b.rise_port hp f a
  rw [cross]
  refine ⟨hd,some 0,⟨Nat.succ_pos d,prepend P,p',?_⟩,?_⟩
  · rw [neg_neg]
    exact sg
  · change (b.rise hp).cross hp (some 0) = _
    rw [cross_blocked _ _ (b.rise_blocked hp),rise_drop]

theorem reverse_lower (b : Box p d) (hd : d+1 ≤ n)
    {P : Order (d+2)} (p' : Port ((b.rise hp).labels f) 0 P) :
    reverseEdge f hp (b.rise hp).node b.node (direction (b.rise hp).steps P) := by
  obtain ⟨Q,a,sg⟩ := b.drop_port hp f p'
  refine ⟨Nat.le_of_succ_le hd,none,⟨hd,Q,a,?_⟩,rfl⟩
  exact congrArg Neg.neg sg

variable (b : Box p (d+1)) (hd : d+1 ≤ n) {P : Order (d+2)}

include hd in
theorem reverse_first (u : Port (b.labels f) 0 P) :
    reverseEdge f hp b.node (b.cross hp (some 0)) (direction b.steps P) := by
  by_cases r : b.room
  · rw [b.cross_first hp r]
    obtain ⟨q,eq⟩ := b.ahead_port f r u
    refine ⟨hd,some (Fin.last (d+1)),⟨Nat.succ_pos d,_,q,eq⟩,?_⟩
    exact (b.ahead.cross_end hp).trans (congrArg node (b.ahead_back r))
  · rw [b.cross_blocked hp r]
    have e := b.drop_rise hp (b.room_or_last f hd u r) r
    have v := reverse_lower f hp b.drop hd (P:=P) (by rw [e]; exact u)
    rwa [e] at v

include hd in
theorem reverse_end (u : Port (b.labels f) (Fin.last (d+1)) P) :
    reverseEdge f hp b.node (b.cross hp (some (Fin.last (d+1)))) (direction b.steps P) := by
  have r := b.last_space f hd u
  rw [b.cross_end hp]
  obtain ⟨Q,q,sg⟩ := b.back_port f r u
  refine ⟨hd,some 0,⟨Nat.succ_pos d,Q,q,sg⟩,?_⟩
  change b.back.cross hp (some 0) = _
  rw [cross_first _ _ (b.back_room r),back_ahead _ r]

include hd in
theorem reverse_side {i : Fin (d+2)} (u : Port (b.labels f) i P) :
    reverseEdge f hp b.node (b.cross hp (some i)) (direction b.steps P) := by
  by_cases a : i = 0
  · subst i
    exact reverse_first f hp b hd u
  by_cases z : i = Fin.last (d+1)
  · subst i
    exact reverse_end f hp b hd u
  have zi : i.val ≠ d+1 := fun e => z (Fin.ext e)
  have ai : i.val ≠ 0 := fun e => a (Fin.ext e)
  let x : Fin (d+1) := ⟨i.val-1,by omega⟩
  let y : Fin (d+1) := ⟨i.val,by omega⟩
  have hx : x.val+1 = i.val := Nat.sub_add_cancel (by omega : 1 ≤ i.val)
  have hy : y.val = i.val := rfl
  rw [b.cross_inside hp a hx hy]
  obtain ⟨q,sg⟩ := b.exchange_port f hx hy u
  refine ⟨hd,some i,⟨Nat.succ_pos d,P,q,sg⟩,?_⟩
  change (b.exchange x y).cross hp (some i) = _
  rw [cross_inside _ _ a hx hy,exchange_twice]

theorem reverse_all (v : Node p) (h : v.1 ≤ n) {s : ℤ} {i}
    (e : edge f v s i) : reverseEdge f hp v (v.2.cross hp i) s := by
  obtain ⟨k,c⟩ := v
  cases i with
  | none => exact reverse_up f hp c e
  | some j =>
    change 0 < k ∧ ∃ Q, Port (c.labels f) j Q ∧ direction c.steps Q = s at e
    obtain ⟨hk,Q,u,rfl⟩ := e
    cases k with
    | zero => exact False.elim ((Nat.lt_irrefl 0) hk)
    | succ m => exact reverse_side f hp c h u

end KuhnLine.Box

#print axioms KuhnLine.Box.reverse_up
#print axioms KuhnLine.Box.reverse_lower
#print axioms KuhnLine.Box.reverse_first
#print axioms KuhnLine.Box.reverse_end
#print axioms KuhnLine.Box.reverse_side
#print axioms KuhnLine.Box.reverse_all
