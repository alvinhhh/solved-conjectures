import LineEncode
import LineTenths

namespace ThresholdMarket.Wire
open KuhnLine Codec
variable {n : ℕ}

theorem round_game (g : Game (Fin n)) {x : Fin n → ℚ}
    (h : g.Solves fun i => x i) :
    (∀ i, digit (x i) ≤ 10) ∧ g.Solves (fun i => (digit (x i) : ℝ)/10) := by
  simp only [Game.Solves] at h
  have hc (i : Fin n) : 0 ≤ x i ∧ x i ≤ 1 := by
    constructor
    · exact_mod_cast (h i).1.1
    · exact_mod_cast (h i).1.2
  have hd := fun i => digit_bounds (hc i).1 (hc i).2
  refine ⟨fun i => (hd i).1,?_⟩
  simp only [Game.Solves]
  intro i
  obtain ⟨a,b⟩ := compare_sum (g.incoming i) (g.indegree i) x (fun j => (hc j).1)
  refine ⟨⟨by positivity,?_⟩,?_,?_⟩
  · have z : (digit (x i) : ℝ) ≤ 10 := by exact_mod_cast (hd i).1
    linarith
  · intro low
    have t := a (by apply (Rat.cast_lt (K := ℝ)).mp; push_cast; exact low)
    have ty := (Rat.cast_lt (K := ℝ)).mpr t
    push_cast at ty
    have y := (h i).2.1 ty
    have r : (9:ℝ) ≤ digit (x i) := by
      exact_mod_cast (hd i).2.1 (by apply (Rat.cast_le (K := ℝ)).mp; push_cast; exact y)
    linarith
  · intro high
    have t := b (by apply (Rat.cast_lt (K := ℝ)).mp; push_cast; exact high)
    have ty := (Rat.cast_lt (K := ℝ)).mpr t
    push_cast at ty
    have y := (h i).2.2 ty
    have r : (digit (x i):ℝ) ≤ 1 := by
      exact_mod_cast (hd i).2.2 (by apply (Rat.cast_le (K := ℝ)).mp; push_cast; exact y)
    linarith

def fields (n : ℕ) := (flag.vec 4).vec n

def encode (x : Fin n → ℚ) : Tape :=
  (fields n).put (fun i b => (digit (x i)).testBit b.val)

def valid (g : Game (Fin n)) (z : Tape) : Prop :=
  ∃ b, (fields n).put b = z ∧ g.Solves (fun i => (Code.pack (b i) : ℝ)/10)

theorem valid_length {g : Game (Fin n)} {z : Tape} (h : valid g z) : z.length = 4*n := by
  obtain ⟨b,rfl,_⟩ := h
  suffices ∀ k (a : Fin k → Fin 4 → Bool), ((fields k).put a).length = 4*k from this _ b
  intro k a
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((flag.vec 4).put (a 0) ++ (fields k).put (Fin.tail a)).length = _
    rw [List.length_append,flags_length,ih,Nat.mul_succ,add_comm]

theorem valid_encode (g : Game (Fin n)) {x : Fin n → ℚ}
    (h : g.Solves fun i => x i) : valid g (encode x) := by
  obtain ⟨le,ok⟩ := round_game g h
  refine ⟨fun i b => (digit (x i)).testBit b.val,rfl,?_⟩
  have eq (i : Fin n) :
      Code.pack (fun b : Fin 4 => (digit (x i)).testBit b.val) = digit (x i) :=
    Code.pack_digits ((le i).trans_lt (by decide))
  simp only [eq]
  exact ok

def shorten (n : ℕ) (z : Tape) : Tape := encode ((fraction.vec n).get z).1

theorem shorten_correct (g : Game (Fin n)) {z : Tape} (h : solution g z) :
    valid g (shorten n z) := by
  obtain ⟨x,rfl,hx⟩ := h
  have e : (fraction.vec n).get ((fraction.vec n).put x) = (x,[]) := by
    simpa only [List.append_nil] using (fraction.vec n).left x []
  rw [shorten,e]
  exact valid_encode g hx

end ThresholdMarket.Wire

#print axioms ThresholdMarket.Wire.round_game
#print axioms ThresholdMarket.Wire.fields
#print axioms ThresholdMarket.Wire.encode
#print axioms ThresholdMarket.Wire.valid
#print axioms ThresholdMarket.Wire.valid_length
#print axioms ThresholdMarket.Wire.valid_encode
#print axioms ThresholdMarket.Wire.shorten
#print axioms ThresholdMarket.Wire.shorten_correct
