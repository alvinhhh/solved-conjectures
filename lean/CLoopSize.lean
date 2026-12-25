import CLoopExtension

namespace CLoopBound

variable {X : Type} {m : ℕ}

def assoc (op : X → X → X) (inv : X → X) (x y z : X) : X :=
  op (inv (op (op x y) z)) (op x (op y z))

def power (e : X) (op : X → X → X) (x : X) : ℕ → X
  | 0 => e
  | k+1 => op (power e op x k) x

def ExactOrder (e : X) (op : X → X → X) (x : X) (n : ℕ) : Prop :=
  0 < n ∧ power e op x n = e ∧ ∀ k, 0 < k → power e op x k = e → n ≤ k

def Flexible (op : X → X → X) : Prop :=
  ∀ x y, op (op x y) x = op x (op y x)

private theorem direct (i j k : Base) (hs : star i j = k) (hf : shift i j = 0) :
    mul ((0,i) : Carrier m) (0,j) = (0,k) := by
  simp only [mul, hs, hf, Int.cast_zero, add_zero]

theorem value (m : ℕ) :
    assoc mul rev ((0,1) : Carrier m) (0,4) (0,2) = (0,4) := by
  have h : rev ((0,6) : Carrier m) = (0,6) := by
    simp only [rev, show shift 6 6 = 0 from rfl, Int.cast_zero, neg_zero, sub_zero]
  rw [assoc, direct 1 4 7 rfl rfl, direct 7 2 6 rfl rfl, direct 4 2 9 rfl rfl,
    direct 1 9 5 rfl rfl, h, direct 6 5 4 rfl rfl]

theorem powers (m k : ℕ) :
    power (unit m) mul (0,4) (2*k) = ((k : ZMod m),0) ∧
    power (unit m) mul (0,4) (2*k+1) = ((k : ZMod m),4) := by
  have step (k : ℕ) (h : power (unit m) mul (0,4) (2*k) = ((k : ZMod m),0)) :
      power (unit m) mul (0,4) (2*k+1) = ((k : ZMod m),4) := by
    rw [power,h]
    simp only [mul, show star 0 4 = 4 from rfl, show shift 0 4 = 0 from rfl,
      Int.cast_zero, add_zero]
  induction k with
  | zero =>
    have h : power (unit m) mul (0,4) (2*0) = (((0:ℕ) : ZMod m),0) := by
      simp only [power, unit, Nat.cast_zero]
    exact ⟨h,step 0 h⟩
  | succ k ih =>
    suffices h : power (unit m) mul (0,4) (2*(k+1)) = (((k+1 : ℕ) : ZMod m),0) from ⟨h,step _ h⟩
    rw [show 2*(k+1) = 2*k+1+1 by omega, power, ih.2]
    simp only [mul, show star 4 4 = 0 from rfl, show shift 4 4 = 1 from rfl,
      Int.cast_one, add_zero, Nat.cast_add, Nat.cast_one]

theorem exact_order (hm : 0 < m) :
    ExactOrder (unit m) mul (assoc mul rev (0,1) (0,4) (0,2)) (2*m) := by
  rw [value]
  refine ⟨by omega, ?_, ?_⟩
  · rw [(powers m m).1, (ZMod.natCast_eq_zero_iff m m).mpr (dvd_refl _)]
    rfl
  · intro k hk e
    by_cases h : k = 2*(k/2)
    · have c : ((k/2 : ℕ) : ZMod m) = 0 :=
        congrArg Prod.fst ((powers m (k/2)).1.symm.trans (by rw [← h,e]))
      have := Nat.le_of_dvd (show 0 < k/2 by omega) ((ZMod.natCast_eq_zero_iff _ _).mp c)
      omega
    · have h' : k = 2*(k/2)+1 := by omega
      have e' : power (unit m) mul (0,4) (2*(k/2)+1) = unit m := by rw [← h',e]
      have c : (4 : Base) = 0 := congrArg Prod.snd ((powers m (k/2)).2.symm.trans e')
      exact False.elim (by revert c; decide)

theorem nonflexible (hm : 2 < m) : ¬ Flexible (mul (m := m)) := by
  intro h
  have eq := congrArg Prod.fst (h (0,4) (0,1))
  change (0:ZMod m) + 0 + ((1:ℤ) : ZMod m) + 0 + ((1:ℤ) : ZMod m) =
    0 + (0 + 0 + ((0:ℤ) : ZMod m)) + ((0:ℤ) : ZMod m) at eq
  simp only [Int.cast_one, Int.cast_zero, add_zero, zero_add, one_add_one_eq_two] at eq
  have d : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp (by simpa only [Nat.cast_ofNat] using eq)
  exact (not_le_of_gt hm) (Nat.le_of_dvd (by decide) d)

/-- For every positive m the associator order is 2m in a C-loop of size 10m. -/
theorem family (m : ℕ) [NeZero m] :
    Laws (unit m) mul rev ∧ Fintype.card (Carrier m) = 5*(2*m) ∧
    (∃ x y z, ExactOrder (unit m) mul (assoc mul rev x y z) (2*m)) ∧
    (2 < m → ¬ Flexible (mul (m := m))) := by
  refine ⟨laws m, ?_, ⟨(0,1),(0,4),(0,2),exact_order (NeZero.pos m)⟩, nonflexible⟩
  change Fintype.card (ZMod m × Fin 10) = _
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  omega

/-- Conjecture 5.13 fails even with nonflexibility and associator order above two. -/
theorem counterexample :
    ∃ (Y : Type) (_ : Fintype Y) (e : Y) (op : Y → Y → Y) (inv : Y → Y) (a b c : Y),
      Laws e op inv ∧ ¬ Flexible op ∧ ExactOrder e op (assoc op inv a b c) 6 ∧
      Fintype.card Y = 30 ∧ Fintype.card Y < 8*6 := by
  obtain ⟨h,s,⟨x,y,z,ho⟩,nf⟩ := family 3
  exact ⟨Carrier 3,inferInstance,unit 3,mul,rev,x,y,z,h,nf (by decide),ho,s,by rw [s]; decide⟩

end CLoopBound

#print axioms CLoopBound.assoc
#print axioms CLoopBound.power
#print axioms CLoopBound.ExactOrder
#print axioms CLoopBound.Flexible
#print axioms CLoopBound.value
#print axioms CLoopBound.powers
#print axioms CLoopBound.exact_order
#print axioms CLoopBound.nonflexible
#print axioms CLoopBound.family
#print axioms CLoopBound.counterexample
