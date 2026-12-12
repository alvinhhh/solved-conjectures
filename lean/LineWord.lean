import LineStep
import Mathlib.Logic.Equiv.Fin.Basic

/-! Face bases have fixed-width little-endian fields. The following
square bit matrix is the step permutation on the active prefix, padded
with zero rows and columns. -/
namespace KuhnLine.Code

def bits (p : ℕ) := p.log2 + 1
def width (n p : ℕ) := n * bits p + n*n
abbrev Word (n p : ℕ) := Fin (width n p) → Bool
abbrev Wire (n p : ℕ) := (Fin n × Fin (bits p)) ⊕ (Fin n × Fin n)

def index (n p : ℕ) : Wire n p ≃ Fin (width n p) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

def pack : {b : ℕ} → (Fin b → Bool) → ℕ
  | 0, _ => 0
  | b+1, f => (f 0).toNat + 2 * pack (b:=b) (fun i => f i.succ)

theorem pack_digits {x b : ℕ} (h : x < 2^b) :
    pack (fun i : Fin b => x.testBit i.val) = x := by
  induction b generalizing x with
  | zero =>
    rw [pack]
    simp only [pow_zero] at h
    omega
  | succ b ih =>
    rw [pack]
    simp only [Fin.val_succ,Nat.testBit_succ,Fin.val_zero,Nat.testBit_zero]
    rw [pow_succ] at h
    rw [ih (x:=x/2) (by omega)]
    rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [e] <;> omega

variable {n p d : ℕ}

def data (b : Box p d) : Wire n p → Bool
  | .inl (j,i) => if h : j.val < d then (b.base ⟨j.val,h⟩).val.testBit i.val else false
  | .inr (i,j) => if h : i.val < d then decide ((b.steps ⟨i.val,h⟩).val = j.val) else false

def emit (n : ℕ) (v : Node p) : Word n p :=
  fun k => data v.2 ((index n p).symm k)

theorem emit_wire (b : Box p d) (k : Wire n p) :
    emit n b.node (index n p k) = data b k := by
  rw [emit,Equiv.symm_apply_apply]
  rfl

theorem emit_start (n p : ℕ) : emit n (Box.start p).node = fun _ => false := by
  funext i
  obtain ⟨k,rfl⟩ := (index n p).surjective i
  rw [emit_wire]
  rcases k with ⟨_,_⟩|⟨_,_⟩ <;> simp [data]

def field (hp : 0 < p) (w : Word n p) (j : Fin n) : Fin p :=
  let a := pack (fun i => w (index n p (.inl (j,i))))
  if h : a < p then ⟨a,h⟩ else ⟨0,hp⟩

theorem field_emit (hp : 0 < p) (b : Box p d) (h : d ≤ n) (j : Fin d) :
    field hp (emit n b.node) (j.castLE h) = b.base j := by
  have lt : (b.base j).val < 2^(bits p) := lt_trans (b.base j).isLt Nat.lt_log2_self
  have eq : pack (fun i => emit n b.node (index n p (.inl (j.castLE h,i)))) = (b.base j).val := by
    simp only [emit_wire,data,Fin.val_castLE,dite_eq_left j.isLt]
    exact pack_digits lt
  unfold field
  dsimp only
  split
  · exact Fin.ext eq
  · next a => exact (a (eq.trans_lt (b.base j).isLt)).elim

end KuhnLine.Code

#print axioms KuhnLine.Code.bits
#print axioms KuhnLine.Code.width
#print axioms KuhnLine.Code.Word
#print axioms KuhnLine.Code.Wire
#print axioms KuhnLine.Code.index
#print axioms KuhnLine.Code.pack
#print axioms KuhnLine.Code.pack_digits
#print axioms KuhnLine.Code.data
#print axioms KuhnLine.Code.emit
#print axioms KuhnLine.Code.emit_wire
#print axioms KuhnLine.Code.emit_start
#print axioms KuhnLine.Code.field
#print axioms KuhnLine.Code.field_emit
