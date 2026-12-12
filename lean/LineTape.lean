import LineWord
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Rat.Defs

/-! Binary strings and compositional readers. Intermediate readers
are total, with arbitrary defaults on malformed strings. A final
comparison with the canonical output rejects every other string. -/
namespace KuhnLine
abbrev Tape := List Bool

structure Codec (A : Type) where
  put : A → Tape
  get : Tape → A × Tape
  left : ∀ a t, get (put a ++ t) = (a,t)

namespace Codec
variable {A B : Type}

def decode (c : Codec A) (w : Tape) : Option A :=
  let a := (c.get w).1
  if c.put a = w then some a else none

theorem decode_put (c : Codec A) (a : A) : c.decode (c.put a) = some a := by
  have e : c.get (c.put a) = (a,[]) := by simpa only [List.append_nil] using c.left a []
  simp [decode,e]

theorem decode_iff (c : Codec A) (a : A) (w : Tape) :
    c.decode w = some a ↔ c.put a = w := by
  constructor
  · simp only [decode]
    split
    · next e => exact fun u => (Option.some.inj u) ▸ e
    · simp
  · rintro rfl
    exact c.decode_put a

def map (c : Codec A) (f : A → B) (g : B → A) (h : ∀ b, f (g b) = b) : Codec B where
  put b := c.put (g b)
  get w :=
    let r := c.get w
    (f r.1,r.2)
  left b t := by rw [c.left]; exact Prod.ext (h b) rfl

def pair (c : Codec A) (d : Codec B) : Codec (A × B) where
  put v := c.put v.1 ++ d.put v.2
  get w :=
    let (x,r) := c.get w
    let (y,t) := d.get r
    ((x,y),t)
  left := by
    rintro ⟨a,b⟩ t
    simp only [List.append_assoc,c.left,d.left]

def empty (A : Type) : Codec (Fin 0 → A) where
  put _ := []
  get w := (Fin.elim0,w)
  left _ _ := Prod.ext (funext fun i => Fin.elim0 i) rfl

/-- Inspect the numeral directly. In particular a lookup does not
evaluate the tail on every smaller index. -/
def prepend {k : ℕ} (a : A) (f : Fin k → A) : Fin (k+1) → A
  | ⟨0,_⟩ => a
  | ⟨j+1,h⟩ => f ⟨j,Nat.lt_of_succ_lt_succ h⟩

theorem prepend_tail {k : ℕ} (f : Fin (k+1) → A) : prepend (f 0) (Fin.tail f) = f := by
  funext i
  cases i using Fin.cases <;> rfl

def vec (c : Codec A) : (k : ℕ) → Codec (Fin k → A)
  | 0 => empty A
  | k+1 => (c.pair (vec c k)).map (fun x => prepend x.1 x.2)
      (fun v => (v 0,Fin.tail v)) prepend_tail

def dep (c : Codec A) {F : A → Type} (d : ∀ a, Codec (F a)) : Codec (Σ a, F a) where
  put v := c.put v.1 ++ (d v.1).put v.2
  get w :=
    let (a,r) := c.get w
    let (b,t) := (d a).get r
    (⟨a,b⟩,t)
  left := by
    rintro ⟨a,b⟩ t
    rw [List.append_assoc,c.left]
    exact congrArg (fun z : F a × Tape => (Sigma.mk a z.1,z.2)) ((d a).left b t)

theorem vec_length (c : Codec A) {k : ℕ} (v : Fin k → A)
    {m : ℕ} (h : ∀ i, (c.put (v i)).length ≤ m) :
    ((c.vec k).put v).length ≤ k*m := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    change (c.put (v 0) ++ (c.vec k).put (Fin.tail v)).length ≤ _
    rw [List.length_append,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih _ (fun i => h i.succ)) (h 0)

theorem length_le_vec (c : Codec A) {k : ℕ} (v : Fin k → A) (i : Fin k) :
    (c.put (v i)).length ≤ ((c.vec k).put v).length := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    change _ ≤ (c.put (v 0) ++ (c.vec k).put (Fin.tail v)).length
    rw [List.length_append]
    cases i using Fin.cases with
    | zero => exact Nat.le_add_right _ _
    | succ j => exact (ih (Fin.tail v) j).trans (Nat.le_add_left _ _)

def flag : Codec Bool where
  put x := [x]
  get w := (w.headD false,w.tail)
  left _ _ := rfl

def countPut : ℕ → Tape
  | 0 => [false]
  | k+1 => true :: countPut k

def countGet : Tape → ℕ × Tape
  | [] => (0,[])
  | false :: t => (0,t)
  | true :: t => let (k,w) := countGet t; (k+1,w)

def count : Codec ℕ where
  put := countPut
  get := countGet
  left k t := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [countPut,List.cons_append,countGet,ih]

theorem count_length (k : ℕ) : (count.put k).length = k+1 := by
  change (countPut k).length = _
  induction k with
  | zero => rfl
  | succ k ih => simp only [countPut,List.length_cons,ih]

end Codec
end KuhnLine

#print axioms KuhnLine.Tape
#print axioms KuhnLine.Codec
#print axioms KuhnLine.Codec.decode
#print axioms KuhnLine.Codec.decode_put
#print axioms KuhnLine.Codec.decode_iff
#print axioms KuhnLine.Codec.map
#print axioms KuhnLine.Codec.pair
#print axioms KuhnLine.Codec.empty
#print axioms KuhnLine.Codec.prepend
#print axioms KuhnLine.Codec.prepend_tail
#print axioms KuhnLine.Codec.vec
#print axioms KuhnLine.Codec.dep
#print axioms KuhnLine.Codec.vec_length
#print axioms KuhnLine.Codec.length_le_vec
#print axioms KuhnLine.Codec.flag
#print axioms KuhnLine.Codec.countPut
#print axioms KuhnLine.Codec.countGet
#print axioms KuhnLine.Codec.count
#print axioms KuhnLine.Codec.count_length
