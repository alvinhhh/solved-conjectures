import LineDigits

/-! Each map is total on strings. A malformed source stands for the
empty game. Even its target is a legal market of the requested kind. -/
namespace ThresholdMarket.Wire
open KuhnLine
open SplcMarket.Binary (verify)

def emptyGame : Game (Fin 0) :=
  ⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

def source (t : Tape) : Source := (parse t).getD ⟨0,emptyGame⟩

theorem source_write {n : ℕ} (g : Game (Fin n)) :
    source (write g) = ⟨n,g⟩ := by rw [source,parse_write]; rfl

def accepts (t z : Tape) : Prop := valid (source t).2 z

theorem accepts_write {n : ℕ} (g : Game (Fin n)) (z : Tape) :
    accepts (write g) z ↔ valid g z := by rw [accepts,source_write]

theorem accepts_bad {t : Tape} (h : parse t = none) (z : Tape) :
    accepts t z ↔ z = [] := by
  rw [accepts,source,h]
  change valid emptyGame z ↔ _
  constructor
  · intro hz
    exact List.length_eq_zero_iff.mp (valid_length hz)
  · rintro rfl
    exact ⟨Fin.elim0,rfl,fun i => Fin.elim0 i⟩

def reduce (r : Source → Reduction) (t : Tape) : Reduction :=
  let s := source t
  ⟨(r s).market,fun y => shorten s.1 ((r s).recover y)⟩

def reduces (t : Tape) (r : Reduction) : Prop :=
  (SplcMarket.Binary.parse r.market).isSome = true ∧
  (∃ y, verify r.market y = true) ∧
  ∀ y, verify r.market y = true →
    accepts t (r.recover y) ∧ (r.recover y).length = 4*(source t).1

theorem reduce_correct (r : Source → Reduction) (h : ∀ s, correct s.2 (r s)) (t : Tape) :
    reduces t (reduce r t) := by
  obtain ⟨a,b,c⟩ := h (source t)
  refine ⟨a,b,?_⟩
  intro y hy
  have e := shorten_correct (source t).2 (c y hy)
  exact ⟨e,valid_length e⟩

def sparseMap := reduce fun s => sparse s.2
def fixedMap (e : ℚ) := reduce fun s => fixed s.2 e

theorem sparse_reduces (t : Tape) : reduces t (sparseMap t) :=
  reduce_correct _ (fun s => sparse_correct s.2) t

theorem fixed_reduces {e : ℚ} (he : 0 < e) (t : Tape) :
    reduces t (fixedMap e t) ∧
    ∃ q, SplcMarket.Binary.parse (fixedMap e t).market = some q ∧ q.val.error = e := by
  have h : reduces t (fixedMap e t) := reduce_correct _ (fun s => fixed_correct s.2 he) t
  refine ⟨h,?_⟩
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp h.1
  refine ⟨q,hq,?_⟩
  have eq := (SplcMarket.Binary.parse_iff _ q).mp hq
  have decoded := (SplcMarket.Binary.request.decode_iff _ _).mpr eq
  unfold fixedMap reduce fixed SplcMarket.Binary.instanceTape at decoded
  rw [Codec.decode_put] at decoded
  exact congrArg SplcMarket.Binary.Request.error (Option.some.inj decoded).symm

end ThresholdMarket.Wire

#print axioms ThresholdMarket.Wire.emptyGame
#print axioms ThresholdMarket.Wire.source
#print axioms ThresholdMarket.Wire.source_write
#print axioms ThresholdMarket.Wire.accepts
#print axioms ThresholdMarket.Wire.accepts_write
#print axioms ThresholdMarket.Wire.accepts_bad
#print axioms ThresholdMarket.Wire.reduce
#print axioms ThresholdMarket.Wire.reduces
#print axioms ThresholdMarket.Wire.reduce_correct
#print axioms ThresholdMarket.Wire.sparseMap
#print axioms ThresholdMarket.Wire.fixedMap
#print axioms ThresholdMarket.Wire.sparse_reduces
#print axioms ThresholdMarket.Wire.fixed_reduces
