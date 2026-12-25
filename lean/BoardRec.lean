import BoardModel

namespace Blackboard

variable {Q : Type}

/-- Either component can perform every transition of the machine. -/
def duplicate (M : Machine Q) : System Q where
  tip _ := M.tip
  unary _ := M.unary
  fork _ := M.fork
  final := M.final

/-- Possible root states with the processed subtrees fixed to their chosen states. -/
private def residual (M : Machine Q) : Term Q → Set Q
  | .state x => {q | q = x}
  | .tip c => {q | M.tip c q}
  | .unary c t => {q | ∃ x ∈ residual M t, M.unary c x q}
  | .fork l r => {q | ∃ x ∈ residual M l, ∃ y ∈ residual M r, M.fork x y q}

private theorem residual_start (M : Machine Q) (t : Tree) :
    residual M (start t) = possible M t := by
  induction t with
  | tip => rfl
  | unary c t ih => simp only [start, residual, possible, ih]
  | fork l r hl hr => simp only [start, residual, possible, hl, hr]

private theorem residual_step (M : Machine Q) {i : Bool} {s t : Term Q}
    (h : Step (duplicate M) i s t) : residual M t ⊆ residual M s := by
  induction h with
  | tip h =>
    intro q hq
    change q = _ at hq
    subst q
    exact h
  | unary h =>
    intro q hq
    change q = _ at hq
    subst q
    exact ⟨_, rfl, h⟩
  | fork h =>
    intro q hq
    change q = _ at hq
    subst q
    exact ⟨_, rfl, _, rfl, h⟩
  | under _ ih =>
    intro q hq
    obtain ⟨x, hx, h⟩ := hq
    exact ⟨x, ih hx, h⟩
  | left _ ih =>
    intro q hq
    obtain ⟨x, hx, h⟩ := hq
    exact ⟨x, ih hx, h⟩
  | right _ ih =>
    intro q hq
    obtain ⟨x, hx, y, hy, h⟩ := hq
    exact ⟨x, hx, y, ih hy, h⟩

private theorem residual_steps (M : Machine Q) {w : List Bool} {s t : Term Q}
    (h : Steps (duplicate M) w s t) : residual M t ⊆ residual M s := by
  induction h with
  | done => exact Set.Subset.rfl
  | more h _ ih =>
    intro q hq
    exact residual_step M h (ih hq)

variable {m : Mode} {k : ℕ}

/-- A suffix of the computation can begin in either component. -/
private def Suffix (m : Mode) (k : ℕ) (D : System Q) (s u : Term Q) : Prop :=
  ∀ i, ∃ w, Blocks m k i w ∧ Steps D w s u

private theorem prepend {D : System Q} {s t u : Term Q} (small : allowed m k 1)
    (step : ∀ i, Step D i s t) (tail : Suffix m k D t u) : Suffix m k D s u := by
  intro i
  obtain ⟨w, hw, steps⟩ := tail (!i)
  exact ⟨i :: w, Blocks.run (i := i) small hw, .more (step i) steps⟩

/-- Work backwards from the suffix. At a fork, prepend the root step,
then the right computation, then the left computation. -/
private theorem prepend_tree (M : Machine Q) (small : allowed m k 1) (t : Tree)
    {q : Q} (hq : q ∈ possible M t) (C : Term Q → Term Q)
    (lift : ∀ {i s t}, Step (duplicate M) i s t → Step (duplicate M) i (C s) (C t))
    (u : Term Q) (tail : Suffix m k (duplicate M) (C (.state q)) u) :
    Suffix m k (duplicate M) (C (start t)) u := by
  induction t generalizing q C with
  | tip c =>
    exact prepend small (fun _ => lift (.tip hq)) tail
  | unary c t ih =>
    obtain ⟨x, hx, h⟩ := hq
    apply ih hx (fun s => C (.unary c s)) (fun step => lift (.under step))
    exact prepend small (fun _ => lift (.unary h)) tail
  | fork l r hl hr =>
    obtain ⟨x, hx, y, hy, h⟩ := hq
    apply hl hx (fun s => C (.fork s (start r))) (fun step => lift (.left step))
    apply hr hy (fun s => C (.fork (.state x) s)) (fun step => lift (.right step))
    exact prepend small (fun _ => lift (.fork h)) tail

theorem regular_iff (M : Machine Q) (m : Mode) (k : ℕ) (small : allowed m k 1)
    (t : Tree) : Accept m k (duplicate M) t ↔ ∃ q ∈ possible M t, M.final q := by
  constructor
  · rintro ⟨_, _, q, _, steps, final⟩
    refine ⟨q, ?_, final⟩
    rw [← residual_start]
    exact residual_steps M steps (show q ∈ residual M (.state q) from rfl)
  · rintro ⟨q, hq, final⟩
    obtain ⟨w, hw, steps⟩ := prepend_tree M small t hq id (fun step => step)
      (.state q) (fun i => ⟨[], .stop i, .done _⟩) true
    exact ⟨true, w, q, hw, steps, final⟩

end Blackboard

#print axioms Blackboard.duplicate
#print axioms Blackboard.regular_iff
