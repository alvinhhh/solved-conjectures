/-!
# The exceptional two by two rectangle

Write the cyclic order as 2*(k+1). The two distinguished indices are
false and true. Only the upper right position has nonzero label.
The equalities hold on natural representatives before reducing modulo
the order. All multiplicities are retained.
-/

namespace MatrixMapping

abbrev Corner := Bool × Nat
abbrev Pairing := Corner × Corner

def takeOut (k : Nat) : List Pairing :=
  ((true,0),(true,0)) :: (List.range (k+1)).map (fun a => ((false,a),(false,a)))

def putIn (k : Nat) : List Pairing :=
  ((true,0),(false,0)) :: ((List.range k).map (fun a => ((false,a),(false,a+1))) ++
    [((false,k),(true,0))])

def symbol (k : Nat) (x : Pairing) : Nat :=
  x.1.2 + (if !x.1.1 && x.2.1 then k+1 else 0) + x.2.2

theorem rectangle_rows (k : Nat) :
    (putIn k).map Prod.fst = (takeOut k).map Prod.fst := by
  simp [putIn, takeOut, List.range_succ, Function.comp_def]

theorem rectangle_columns (k : Nat) :
    ((putIn k).map Prod.snd).Perm ((takeOut k).map Prod.snd) := by
  simp only [putIn, takeOut, List.range_succ_eq_map, List.map_cons,
    List.map_append, List.map_nil, List.map_map, Function.comp_def]
  exact List.perm_append_singleton (true, 0)
    ((false, 0) :: (List.range k).map (fun a => (false, a+1)))

theorem rectangle_removed (k : Nat) :
    (takeOut k).map (symbol k) = 0 :: (List.range (k+1)).map (fun a => 2*a) := by
  simp [takeOut, Function.comp_def, symbol, Nat.two_mul]

theorem rectangle_inserted (k : Nat) :
    (putIn k).map (symbol k) = 0 :: (List.range (k+1)).map (fun a => 2*a+1) := by
  simp [putIn, Function.comp_def, symbol, Nat.two_mul, List.range_succ, Nat.add_assoc]

theorem rectangle_bounds (k : Nat) (z : Pairing) (hz : z ∈ putIn k ∨ z ∈ takeOut k) :
    z.1.2 ≤ k ∧ z.2.2 ≤ k ∧ symbol k z < 2*(k+1) := by
  simp only [putIn, takeOut, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hz
  rcases hz with (rfl | ⟨a, ha, rfl⟩ | rfl) | (rfl | ⟨a, ha, rfl⟩) <;>
    simp [symbol] <;> omega

end MatrixMapping

#print axioms MatrixMapping.rectangle_rows
#print axioms MatrixMapping.rectangle_columns
#print axioms MatrixMapping.rectangle_removed
#print axioms MatrixMapping.rectangle_inserted
#print axioms MatrixMapping.rectangle_bounds

#print axioms MatrixMapping.Corner
#print axioms MatrixMapping.Pairing
#print axioms MatrixMapping.takeOut
#print axioms MatrixMapping.putIn
#print axioms MatrixMapping.symbol
