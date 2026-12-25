import KeyIsotopy
import KeyZero

namespace VanReesKey

def ld (p q : Point) := mul p (mul p q)
def rd (p q : Point) := mul (mul p q) q

theorem ld_mul (p q : Point) : ld p (mul p q) = q := left_three p q
theorem mul_ld (p q : Point) : mul p (ld p q) = q := left_three p q
theorem rd_mul (p q : Point) : rd (mul p q) q = p := right_three q p
theorem mul_rd (p q : Point) : mul (rd p q) q = p := right_three q p

theorem loop_law : LoopLaw mul 0 := by
  refine ⟨?_, unit⟩
  intro p
  constructor
  · exact ⟨(show Function.LeftInverse (ld p) (mul p) from ld_mul p).injective,
        fun y => ⟨ld p y, mul_ld p y⟩⟩
  · exact ⟨(show Function.LeftInverse (fun z => rd z p) (fun z => mul z p)
        from fun z => rd_mul z p).injective, fun y => ⟨rd y p, mul_rd y p⟩⟩

theorem van_rees : VanRees mul := by
  refine van_rees_of_rows loop_law.1 ?_ ?_
  · intro x y z a b ha hb
    have e : mul x (ld y (mul x z)) = mul y (ld x (mul y z)) := left_braid x y z
    rw [← ha, ← hb, ld_mul, ld_mul] at e
    exact e
  · intro x y z a b ha hb
    have e : mul (rd (mul z x) y) x = mul (rd (mul z y) x) y := right_braid x y z
    change mul a y = mul z x at ha
    change mul b x = mul z y at hb
    rw [← ha, ← hb, rd_mul, rd_mul] at e
    exact e

/-- The column construction of Kinyon and Wanless, Theorem 11. -/
def key (c a b : Point) := mul (rd a c) (ld (rd b c) a)

theorem in_rows (p q c : Point) :
    key c (mul p c) (mul q c) = mul p (ld q (mul p c)) := by
  rw [key, rd_mul, rd_mul]

theorem key_comm (c a b : Point) : key c a b = key c b a := by
  obtain ⟨p, rfl⟩ := (loop_law.1 c).2.surjective a
  obtain ⟨q, rfl⟩ := (loop_law.1 c).2.surjective b
  rw [in_rows, in_rows]
  exact left_braid p q c

theorem key_stein (c : Point) : Steiner (key c) := by
  refine steiner_of_laws ?_ (key_comm c) ?_
  · intro a
    exact mul_ld (rd a c) a
  · intro a b
    obtain ⟨p, rfl⟩ := (loop_law.1 c).2.surjective a
    obtain ⟨q, rfl⟩ := (loop_law.1 c).2.surjective b
    rw [key_comm c (mul p c) (key _ _ _), in_rows, key, rd_mul, ld_mul]
    let d := ld q (mul p c)
    have e : rd (mul p c) d = q := by
      calc
        rd (mul p c) d = rd (mul q d) d := congrArg (fun z => rd z d) (mul_ld q (mul p c)).symm
        _ = q := rd_mul q d
    have r : mul (rd (mul p d) c) d = mul (rd (mul p c) d) c := right_braid d c p
    rw [e] at r
    exact r

theorem zero_formula (p q : Point) : key 0 p q = first p q := by
  have e (x : Point) : rd x 0 = x := by rw [rd, (unit x).2, (unit x).2]
  rw [key, e, e]
  exact first_formula p q

theorem zero_row : Row (key 0) := by
  apply (row_iff (key_stein 0)).2
  intro p q r
  simp only [zero_formula]
  exact first_braid p q r

theorem zero_van_rees : VanRees (key 0) := steiner_van_rees (key_stein 0) zero_row

end VanReesKey

#print axioms VanReesKey.ld
#print axioms VanReesKey.rd
#print axioms VanReesKey.ld_mul
#print axioms VanReesKey.mul_ld
#print axioms VanReesKey.rd_mul
#print axioms VanReesKey.mul_rd
#print axioms VanReesKey.loop_law
#print axioms VanReesKey.van_rees
#print axioms VanReesKey.key
#print axioms VanReesKey.in_rows
#print axioms VanReesKey.key_comm
#print axioms VanReesKey.key_stein
#print axioms VanReesKey.zero_formula
#print axioms VanReesKey.zero_row
#print axioms VanReesKey.zero_van_rees
