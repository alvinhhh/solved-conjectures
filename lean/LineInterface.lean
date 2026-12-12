import LineInput
import LineLocal

namespace SplcMarket.Binary
open KuhnLine

/-- A directed search instance together with its answer decoder. -/
structure Task where
  size : ℕ
  neighbors : Bits size → Bits size × Bits size
  extract : Bits size → Tape

def Task.graph (a : Task) : Instance a.size :=
  ⟨fun w => (a.neighbors w).1,fun w => (a.neighbors w).2⟩

/-- Malformed inputs use a single directed edge and the empty report. -/
def fallback : Task :=
  ⟨1,fun _ => (fun _ => false,fun _ => true),fun _ => []⟩

theorem fallback_start : fallback.graph.Begins := by
  refine ⟨rfl,?_,rfl⟩
  intro e
  exact Bool.noConfusion (congrFun e (0 : Fin 1))

namespace Input
variable (q : Input)

abbrev posN : NeZero q.val.buyers := ⟨q.property.1.ne'⟩
abbrev posM : NeZero q.val.goods := ⟨q.property.2.1.ne'⟩

def decision (x : Report q.val.buyers q.val.goods) : Bool :=
  letI := posN q
  letI := posM q
  q.val.market.pieces.verify q.val.error x.1 x.2

def correct (x : Report q.val.buyers q.val.goods) : Prop :=
  letI := posN q
  letI := posM q
  q.val.market.Equilibrium q.val.error (fun j => x.1 j) (fun i j => x.2 i j) ∧
    q.val.market.pieces.Size q.val.error x.1 x.2

theorem decision_iff (x : Report q.val.buyers q.val.goods) :
    decision q x = true ↔ correct q x := by
  let := posN q
  let := posM q
  have h := q.property.2.2.2
  exact (h.search q.property.2.2.1).2 x.1 x.2

def accepts (y : Tape) : Bool :=
  match (report q.val.buyers q.val.goods).decode y with
  | some x => decision q x
  | none => false

theorem accepts_iff (y : Tape) :
    accepts q y = true ↔ ∃ x, (report q.val.buyers q.val.goods).put x = y ∧ correct q x := by
  constructor
  · unfold accepts
    split
    · next x e => exact fun a => ⟨x,(Codec.decode_iff _ _ _).mp e,(decision_iff q x).mp a⟩
    · simp
  · rintro ⟨x,rfl,hx⟩
    rw [accepts,Codec.decode_put]
    exact (decision_iff q x).mpr hx

def task : Task :=
  letI := posN q
  letI := posM q
  let e := Schedule.coordinateOrder q.val.buyers q.val.goods q.val.market.pieces.width
  let h := q.property.2.2.2
  let he := q.property.2.2.1
  ⟨_,h.neighbors he e,fun w =>
    (report q.val.buyers q.val.goods).put (h.recover he e 0 w)⟩

theorem reduces :
    (task q).graph.Begins ∧ ∀ w, (task q).graph.Solves w → accepts q ((task q).extract w) = true := by
  let := posN q
  let := posM q
  let e := Schedule.coordinateOrder q.val.buyers q.val.goods q.val.market.pieces.width
  have h := q.property.2.2.2
  have he := q.property.2.2.1
  have hr := h.directed he e 0
  rw [← h.walk_eq,← h.cached_eq] at hr
  obtain ⟨a,_,b⟩ := hr
  refine ⟨a,?_⟩
  intro w hw
  exact (accepts_iff q _).mpr ⟨h.recover he e 0 w,rfl,(b w hw).2⟩

end Input

def compile (t : Tape) : Task :=
  match parse t with
  | some q => Input.task q
  | none => fallback

def verify (t y : Tape) : Bool :=
  match parse t with
  | some q => Input.accepts q y
  | none => decide (y = [])

theorem directed (t : Tape) :
    let a := compile t
    a.graph.Begins ∧ (∃ w, a.graph.Solves w) ∧
      ∀ w, a.graph.Solves w → verify t (a.extract w) = true := by
  unfold compile verify
  cases parse t with
  | none => exact ⟨fallback_start,Instance.exists_solution _ fallback_start,fun _ _ => rfl⟩
  | some q =>
    obtain ⟨h,a⟩ := Input.reduces q
    exact ⟨h,Instance.exists_solution _ h,a⟩

end SplcMarket.Binary

#print axioms SplcMarket.Binary.Task
#print axioms SplcMarket.Binary.Task.graph
#print axioms SplcMarket.Binary.fallback
#print axioms SplcMarket.Binary.fallback_start
#print axioms SplcMarket.Binary.Input.posN
#print axioms SplcMarket.Binary.Input.posM
#print axioms SplcMarket.Binary.Input.decision
#print axioms SplcMarket.Binary.Input.correct
#print axioms SplcMarket.Binary.Input.decision_iff
#print axioms SplcMarket.Binary.Input.accepts
#print axioms SplcMarket.Binary.Input.accepts_iff
#print axioms SplcMarket.Binary.Input.task
#print axioms SplcMarket.Binary.Input.reduces
#print axioms SplcMarket.Binary.compile
#print axioms SplcMarket.Binary.verify
#print axioms SplcMarket.Binary.directed
