import ParikhBasic

/-! Split a scattered occurrence at the join of two words. -/
namespace ParikhDistance

theorem app1 (x : Letter) (l r : Word) :
    occ [x] (l ++ r) = occ [x] l + occ [x] r := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.cons_append, occ_cons, occ_nil, ih]
    by_cases h : q = x <;> simp only [h, ↓reduceIte] <;> ring

theorem app2 (x y : Letter) (l r : Word) :
    occ [x,y] (l ++ r) = occ [x,y] l + occ [x,y] r +
      occ [x] l * occ [y] r := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.cons_append, occ_cons, occ_nil, ih, app1]
    by_cases h : q = x <;> simp only [h, ↓reduceIte] <;> ring

theorem app3 (x y z : Letter) (l r : Word) :
    occ [x,y,z] (l ++ r) = occ [x,y,z] l + occ [x,y,z] r +
      occ [x] l * occ [y,z] r +
      occ [x,y] l * occ [z] r := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.cons_append, occ_cons, occ_nil, ih, app2]
    by_cases h : q = x <;> simp only [h, ↓reduceIte] <;> ring

theorem app4 (x y z k : Letter) (l r : Word) :
    occ [x,y,z,k] (l ++ r) = occ [x,y,z,k] l + occ [x,y,z,k] r +
      occ [x] l * occ [y,z,k] r +
      occ [x,y] l * occ [z,k] r +
      occ [x,y,z] l * occ [k] r := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.cons_append, occ_cons, occ_nil, ih, app3]
    by_cases h : q = x <;> simp only [h, ↓reduceIte] <;> ring

end ParikhDistance
