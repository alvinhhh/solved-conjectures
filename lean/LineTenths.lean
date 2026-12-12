import LineGame

/-! Round to tenths by fixing each multiple of one fifth and sending
the open gaps to their midpoints. For at most two summands a strict
threshold test after rounding implies the same strict test before it. -/
namespace ThresholdMarket.Wire

def lower (x : ℚ) := ⌊5*x⌋₊
def upper (x : ℚ) := ⌈5*x⌉₊
def digit (x : ℚ) := lower x + upper x

theorem bracket {x : ℚ} (hx : 0 ≤ x) :
    (lower x : ℚ) ≤ 5*x ∧ 5*x ≤ (upper x : ℚ) ∧
    upper x ≤ lower x + 1 ∧
    (lower x ≠ upper x → (lower x : ℚ) < 5*x ∧ 5*x < (upper x : ℚ)) := by
  have h : 0 ≤ 5*x := by positivity
  have a : (lower x : ℚ) ≤ 5*x := Nat.floor_le h
  have b : 5*x ≤ (upper x : ℚ) := Nat.le_ceil _
  refine ⟨a,b,Nat.ceil_le_floor_add_one _,fun ne => ⟨a.lt_of_ne ?_,b.lt_of_ne ?_⟩⟩
  · intro e
    apply ne
    unfold upper
    rw [← e,Nat.ceil_natCast]
  · intro e
    apply ne
    unfold lower
    rw [e,Nat.floor_natCast]

theorem digit_bounds {x : ℚ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    digit x ≤ 10 ∧ (9/10 ≤ x → 9 ≤ digit x) ∧ (x ≤ 1/10 → digit x ≤ 1) := by
  obtain ⟨a,b,c,_⟩ := bracket hx
  have z : upper x ≤ 5 := Nat.ceil_le.mpr (by norm_num; linarith)
  have l : lower x ≤ 5 := by exact_mod_cast (show (lower x : ℚ) ≤ 5 by linarith)
  unfold digit
  refine ⟨by omega,?_,?_⟩
  · intro h
    have e : 5 ≤ upper x := by
      by_contra! h'
      have : (upper x : ℚ) ≤ 4 := by exact_mod_cast (show upper x ≤ 4 by omega)
      linarith
    omega
  · intro h
    have e : lower x = 0 := by
      by_contra! h'
      have : (1:ℚ) ≤ lower x := by exact_mod_cast (show 1 ≤ lower x by omega)
      linarith
    omega

theorem compare_sum {V : Type} (s : Finset V) (hs : s.card ≤ 2) (x : V → ℚ)
    (hx : ∀ i, 0 ≤ x i) :
    let r := ∑ i ∈ s, (digit (x i) : ℚ)/10
    (r < 2/5 → (∑ i ∈ s, x i) < 2/5) ∧ (3/5 < r → 3/5 < ∑ i ∈ s, x i) := by
  let a := ∑ i ∈ s, lower (x i)
  let b := ∑ i ∈ s, upper (x i)
  have aa : (a:ℚ) ≤ 5 * ∑ i ∈ s, x i := by
    rw [Finset.mul_sum]
    simp only [a,Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => (bracket (hx i)).1
  have bb : 5 * ∑ i ∈ s, x i ≤ (b:ℚ) := by
    rw [Finset.mul_sum]
    simp only [b,Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => (bracket (hx i)).2.1
  have le : b ≤ a + 2 := calc
    b ≤ ∑ i ∈ s, (lower (x i) + 1) := Finset.sum_le_sum fun i _ => (bracket (hx i)).2.2.1
    _ = a + s.card := by simp [a,Finset.sum_add_distrib]
    _ ≤ a + 2 := Nat.add_le_add_left hs _
  have eq : (∑ i ∈ s, (digit (x i) : ℚ)/10) = ((a+b:ℕ):ℚ)/10 := by
    rw [← Finset.sum_div]
    simp only [a,b,digit,Nat.cast_add,Nat.cast_sum,Finset.sum_add_distrib]
  dsimp only
  rw [eq]
  by_cases e : ∀ i ∈ s, lower (x i) = upper (x i)
  · have : a = b := Finset.sum_congr rfl e
    rw [this] at aa ⊢
    push_cast
    constructor <;> intro h <;> linarith
  push Not at e
  obtain ⟨j,hj,hne⟩ := e
  have lt : (a:ℚ) < 5 * ∑ i ∈ s, x i := by
    simp only [a,Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_lt_sum (fun i _ => (bracket (hx i)).1)
      ⟨j,hj,((bracket (hx j)).2.2.2 hne).1⟩
  have gt : 5 * ∑ i ∈ s, x i < (b:ℚ) := by
    simp only [b,Nat.cast_sum,Finset.mul_sum]
    exact Finset.sum_lt_sum (fun i _ => (bracket (hx i)).2.1)
      ⟨j,hj,((bracket (hx j)).2.2.2 hne).2⟩
  constructor
  · intro h
    have r : a+b < 4 := by exact_mod_cast (show ((a+b:ℕ):ℚ) < 4 by linarith)
    have : (b:ℚ) ≤ 2 := by exact_mod_cast (show b ≤ 2 by omega)
    linarith
  · intro h
    have r : 6 < a+b := by exact_mod_cast (show (6:ℚ) < (a+b:ℕ) by linarith)
    have : (3:ℚ) ≤ a := by exact_mod_cast (show 3 ≤ a by omega)
    linarith

end ThresholdMarket.Wire

#print axioms ThresholdMarket.Wire.lower
#print axioms ThresholdMarket.Wire.upper
#print axioms ThresholdMarket.Wire.digit
#print axioms ThresholdMarket.Wire.bracket
#print axioms ThresholdMarket.Wire.digit_bounds
#print axioms ThresholdMarket.Wire.compare_sum
