import BoardModel

/-! Executing a complete alternating sequence of blocks. -/
namespace Blackboard

private inductive Arm (c : Bool) : ℕ → Term Unit → Prop where
  | done : Arm c 0 (.state ())
  | tip : Arm c 1 (.tip c)
  | next {n t} : Arm c n t → Arm c (n+1) (.unary c t)

private theorem untouched (c : Bool) (a : ℕ) : Arm c (a+1) (start (chain c a)) := by
  induction a with
  | zero => exact .tip
  | succ a ih => exact .next ih

private theorem peel (c : Bool) (n : ℕ) {s} (h : Arm c (n+1) s) :
    ∃ t, Step exampleSystem c s t ∧ Arm c n t := by
  induction n generalizing s with
  | zero =>
    cases h with
    | tip => exact ⟨_,.tip rfl,.done⟩
    | next h => cases h; exact ⟨_,.unary rfl,.done⟩
  | succ n ih =>
    cases h with
    | next h =>
      obtain ⟨u,e,hu⟩ := ih h
      exact ⟨_,.under e,.next hu⟩

def pattern (k : ℕ) : ℕ → List Bool
  | 0 => List.replicate k true
  | n+1 => List.replicate k true ++ (List.replicate k false ++ pattern k n)

theorem valid (m : Mode) (n k : ℕ) (hk : 0 < k) :
    Blocks m k true (pattern k n) := by
  have good : allowed m k k := ⟨hk,le_rfl,fun _ => rfl⟩
  induction n with
  | zero =>
    simpa [pattern] using (Blocks.run (i := true) good (Blocks.stop _))
  | succ n ih =>
    rw [pattern]
    exact .run good (.run good ih)

private def Finish (a b : ℕ) (w : List Bool) : Prop :=
  ∀ l r, Arm true a l → Arm false b r → Steps exampleSystem w (.fork l r) (.state ())

private theorem left_steps {a b w} (k : ℕ) (h : Finish a b w) :
    Finish (a+k) b (List.replicate k true ++ w) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro l r hl hr
    obtain ⟨t,e,ht⟩ := peel true (a+k) hl
    rw [List.replicate_succ, List.cons_append]
    exact .more (.left e) (ih t r ht hr)

private theorem right_steps {a b w} (k : ℕ) (h : Finish a b w) :
    Finish a (b+k) (List.replicate k false ++ w) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro l r hl hr
    obtain ⟨t,e,ht⟩ := peel false (b+k) hr
    rw [List.replicate_succ, List.cons_append]
    exact .more (.right e) (ih l t hl ht)

private theorem perform (n k : ℕ) (hk : 0 < k) :
    Finish (n*k+(k-1)) (n*k) (pattern k n) := by
  induction n with
  | zero =>
    have last : Finish 0 0 [true] := by
      intro l r hl hr
      cases hl
      cases hr
      exact .more (.fork rfl) (.done _)
    have h := left_steps (k-1) last
    have he : List.replicate (k-1) true ++ [true] = List.replicate k true := by
      calc
        _ = List.replicate ((k-1)+1) true := by rw [List.replicate_add]; rfl
        _ = _ := by rw [Nat.sub_add_cancel hk]
    rw [he, Nat.zero_add] at h
    simpa [pattern] using h
  | succ n ih =>
    rw [pattern, Nat.succ_mul]
    rw [show n*k+k+(k-1) = n*k+(k-1)+k by omega]
    exact left_steps k (right_steps k ih)

theorem diagonal (m : Mode) (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    Accept m k exampleSystem (input k n) := by
  have p := Nat.mul_pos hn hk
  have hl : (n+1)*k-2+1 = n*k+(k-1) := by rw [Nat.succ_mul]; omega
  have hr : n*k-1+1 = n*k := by omega
  have left := untouched true ((n+1)*k-2)
  have right := untouched false (n*k-1)
  rw [hl] at left
  rw [hr] at right
  exact ⟨true,_,(),valid m n k hk,perform n k hk _ _ left right,trivial⟩

end Blackboard

#print axioms Blackboard.pattern
#print axioms Blackboard.valid
#print axioms Blackboard.diagonal
