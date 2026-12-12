import LineMatrix
import LineTotal

/-! Total predecessor and successor on bit strings. Re-encoding must
return the entire input before a move is allowed. -/
namespace KuhnLine.Code
variable {n p : ℕ} (f : Paint n p) (hp : 0 < p)

def valid (hp : 0 < p) (w : Word n p) : Bool :=
  decide (∀ i, emit n (parse hp w) i = w i)

theorem valid_iff (w : Word n p) : valid hp w = true ↔ emit n (parse hp w) = w := by
  rw [valid,decide_eq_true_eq,funext_iff]

theorem valid_range (w : Word n p) :
    valid hp w = true ↔ ∃ v : Node p, v.1 ≤ n ∧ emit n v = w := by
  rw [valid_iff]
  constructor
  · exact fun e => ⟨_,parse_bound hp w,e⟩
  · rintro ⟨v,h,rfl⟩
    rw [parse_emit hp v h]

def neighbor (s : ℤ) (w : Word n p) : Word n p :=
  if valid hp w then emit n (f.step hp s (parse hp w)) else w

theorem bad_fixed {w : Word n p} (h : valid hp w ≠ true) (s : ℤ) :
    neighbor f hp s w = w := by
  rw [neighbor,ite_eq_right h]

theorem move (s : ℤ) {v : Node p} (h : v.1 ≤ n) :
    neighbor f hp s (emit n v) = emit n ((f.path hp).follow s v) := by
  have hv := (valid_range hp (emit n v)).mpr ⟨_,h,rfl⟩
  rw [neighbor,ite_eq_left hv,parse_emit hp v h,f.step_eq hp]

theorem move_twice (s t : ℤ) {v : Node p} (h : v.1 ≤ n) :
    neighbor f hp t (neighbor f hp s (emit n v)) =
      emit n ((f.path hp).follow t ((f.path hp).follow s v)) := by
  have ht := f.step_bound hp s h
  rw [f.step_eq hp] at ht
  rw [move f hp _ h,move f hp _ ht]

theorem start (hn : 0 < n) :
    let z : Word n p := fun _ => false
    neighbor f hp 1 z = z ∧ neighbor f hp (-1) z ≠ z ∧
    neighbor f hp 1 (neighbor f hp (-1) z) = z := by
  let G := f.path hp
  have h : G.origin.1 ≤ n := Nat.zero_le n
  have zero : emit n G.origin = (fun _ => false) := emit_start n p
  obtain ⟨l,m,r⟩ := G.start hn
  dsimp only
  rw [← zero,move_twice f hp _ _ h,move f hp _ h,move f hp _ h,l,r]
  refine ⟨rfl,fun e => m ?_,rfl⟩
  have b := f.step_bound hp (-1) h
  rw [f.step_eq hp] at b
  exact (parse_emit hp _ b).symm.trans ((congrArg (parse hp) e).trans (parse_emit hp _ h))

theorem answer {w : Word n p}
    (a : Answer (neighbor f hp 1) (neighbor f hp (-1)) (fun _ => false) w) :
    let G := f.path hp
    Answer (G.follow 1) (G.follow (-1)) G.origin (parse hp w) := by
  have hv : valid hp w = true := by
    by_contra bad
    simp only [Answer,bad_fixed f hp bad,ne_eq,not_true_eq_false,and_false,or_self] at a
  obtain ⟨v,h,rfl⟩ := (valid_range hp w).mp hv
  rw [parse_emit hp v h]
  unfold Answer at a
  rw [move_twice f hp _ _ h,move_twice f hp _ _ h] at a
  rcases a with l|⟨ne,r⟩
  · exact Or.inl (fun e => l (congrArg (emit n) e))
  exact Or.inr ⟨fun e => ne ((congrArg (emit n) e).trans (emit_start n p)),
    fun e => r (congrArg (emit n) e)⟩

theorem total (hn : 0 < n) :
    ∃ w, Answer (neighbor f hp 1) (neighbor f hp (-1)) (fun _ => false) w := by
  obtain ⟨a,b,c⟩ := start f hp hn
  obtain ⟨w,_,e⟩ := finite_line _ _ _ a b c
  exact ⟨w,Or.inl e⟩

end KuhnLine.Code

#print axioms KuhnLine.Code.valid
#print axioms KuhnLine.Code.valid_iff
#print axioms KuhnLine.Code.valid_range
#print axioms KuhnLine.Code.neighbor
#print axioms KuhnLine.Code.bad_fixed
#print axioms KuhnLine.Code.move
#print axioms KuhnLine.Code.move_twice
#print axioms KuhnLine.Code.start
#print axioms KuhnLine.Code.answer
#print axioms KuhnLine.Code.total
