import BoardModel

/-! Alternation gives a bound even when either component may start
and all positive block lengths up to the limit are allowed. -/
namespace Blackboard

def work (i : Bool) : Term Unit → ℕ
  | .state _ => 0
  | .tip c => if i = c then 1 else 0
  | .unary c s => (if i = c then 1 else 0) + work i s
  | .fork l r => (if i = true then 1 else 0) + work i l + work i r

def count (i : Bool) : List Bool → ℕ
  | [] => 0
  | c :: w => (if i = c then 1 else 0) + count i w

theorem one_step {c s t} (h : Step exampleSystem c s t) (i : Bool) :
    work i s = (if i = c then 1 else 0) + work i t := by
  induction h with
  | tip h => simp [exampleSystem] at h; simp [work,h]
  | unary h => simp [exampleSystem] at h; simp [work,h]
  | fork h => simp [exampleSystem] at h; simp [work,h]
  | under _ ih => simp only [work]; omega
  | left _ ih => simp only [work]; omega
  | right _ ih => simp only [work]; omega

theorem trace_count {w s t} (h : Steps exampleSystem w s t) (i : Bool) :
    work i s = count i w + work i t := by
  induction h with
  | done => simp [count]
  | more h _ ih => rw [one_step h, ih, count, Nat.add_assoc]

private theorem run_count (i j : Bool) (n : ℕ) (w : List Bool) :
    count i (List.replicate n j ++ w) = (if i = j then n else 0) + count i w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, count, ih]
    split <;> omega

theorem block_count {m k i w} (h : Blocks m k i w) :
    count true w ≤ k * (count false w + if i then 1 else 0) := by
  induction h with
  | stop => simp [count]
  | @run j n w len _ ih =>
    rw [run_count,run_count]
    cases j with
    | false =>
      simp at ih ⊢
      exact ih.trans (Nat.mul_le_mul_left k (by have := len.1; omega))
    | true =>
      simp at ih ⊢
      rw [Nat.mul_add,Nat.mul_one]
      have := len.2.1
      omega

private theorem chain_work (i j : Bool) (n : ℕ) :
    work i (start (chain j n)) = if i = j then n+1 else 0 := by
  induction n with
  | zero => simp [chain, start, work]
  | succ n ih =>
    simp only [chain,start,work,ih]
    split <;> omega

theorem necessary {m k a b} (h : Accept m k exampleSystem
    (.fork (chain true a) (chain false b))) : a + 2 ≤ k * (b + 2) := by
  obtain ⟨i,w,_,hw,t,_⟩ := h
  have l := trace_count t true
  have r := trace_count t false
  change work true (.fork (start (chain true a)) (start (chain false b))) = _ at l
  change work false (.fork (start (chain true a)) (start (chain false b))) = _ at r
  simp only [work, chain_work, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    Nat.add_zero, Nat.zero_add] at l r
  have bound := (block_count hw).trans
    (Nat.mul_le_mul_left k (show count false w + (if i then 1 else 0) ≤ b+2 by split <;> omega))
  omega

end Blackboard

#print axioms Blackboard.work
#print axioms Blackboard.count
#print axioms Blackboard.one_step
#print axioms Blackboard.trace_count
#print axioms Blackboard.block_count
#print axioms Blackboard.necessary
