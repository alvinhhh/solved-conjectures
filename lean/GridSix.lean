import GridTests
namespace Grid

/-- Two triples have identical relative order. -/
def Align (a b c d e f : ℕ) :=
  (a < b ↔ d < e) ∧ (a < c ↔ d < f) ∧ (b < c ↔ e < f)

def SixUp (a b c d e f : ℕ) :=
  a < c ∧ a < d ∧ a < e ∧ a < f ∧ b < d ∧ b < e ∧ b < f ∧ c < e ∧ c < f ∧ d < f

/-- The three arrays 135|246, 125|346 and 134|256 suffice. -/
lemma six {a b c d e f : ℕ}
    (ac : a ≠ c) (ce : c ≠ e) (bd : b ≠ d) (bf : b ≠ f) (df : d ≠ f)
    (ad : a ≠ d) (be : b ≠ e) (cf : c ≠ f)
    (s : Align a c e b d f)
    (u : Align a b e c d f ∨ Align a b e d c f)
    (v : Align a c d b e f ∨ Align a c d b f e) :
    SixUp a b c d e f ∨ SixUp f e d c b a := by
  -- Track the order of the three pairs and the comparison across the middle.
  have U : ((a < e ↔ c < f) ∧ (b < e ↔ d < f)) ∨
      ((a < e ↔ d < f) ∧ (b < e ↔ c < f)) :=
    u.imp (fun h => h.2) (fun h => h.2)
  have V : ((a < c ↔ b < e) ∧ (a < d ↔ b < f)) ∨
      ((a < c ↔ b < f) ∧ (a < d ↔ b < e)) :=
    v.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
  clear u v
  unfold Align at s
  have agree : (a < c ↔ c < e) ∧ (a < c ↔ b < e) := by
    rcases U with U|U <;> rcases V with V|V <;> grind (splits := 16)
  unfold SixUp
  by_cases h : a < c
  · left
    have h' := agree.1.mp h
    have h'' := agree.2.mp h
    have ha := lt_trans h h'
    grind (splits := 16)
  · right
    have h' := agree.1.not.mp h
    have h'' := agree.2.not.mp h
    have ha : e < a := by omega
    grind (splits := 16)

def IncreasingOn (f : ℕ → ℕ) (a b : ℕ) :=
  ∀ i j, a ≤ i → i+2 ≤ j → j < b → f i < f j
def DecreasingOn (f : ℕ → ℕ) (a b : ℕ) :=
  ∀ i j, a ≤ i → i+2 ≤ j → j < b → f j < f i
def Good (f : ℕ → ℕ) (a b : ℕ) := IncreasingOn f a b ∨ DecreasingOn f a b

lemma good_six (f : ℕ → ℕ) (a : ℕ)
    (hs : SixUp (f a) (f (a+1)) (f (a+2)) (f (a+3)) (f (a+4)) (f (a+5)) ∨
          SixUp (f (a+5)) (f (a+4)) (f (a+3)) (f (a+2)) (f (a+1)) (f a)) :
    Good f a (a+6) := by
  have cases (i j : ℕ) (hi : a ≤ i) (ij : i+2 ≤ j) (hj : j < a+6) :
      (i = a ∧ j = a+2) ∨ (i = a ∧ j = a+3) ∨ (i = a ∧ j = a+4) ∨
      (i = a ∧ j = a+5) ∨ (i = a+1 ∧ j = a+3) ∨ (i = a+1 ∧ j = a+4) ∨
      (i = a+1 ∧ j = a+5) ∨ (i = a+2 ∧ j = a+4) ∨ (i = a+2 ∧ j = a+5) ∨
      (i = a+3 ∧ j = a+5) := by omega
  unfold SixUp at hs
  rcases hs with hs|hs
  · left
    intro i j hi ij hj
    have := cases i j hi ij hj
    grind
  · right
    intro i j hi ij hj
    have := cases i j hi ij hj
    grind

variable {w h n : ℕ}

lemma window {p : Points n} (m : Maximal w h p) (size : n = w*h)
    {c r : ℕ} (hc : c+1 < w) (hr : r+3 ≤ h) :
    Good (rank p) (c*h+2*r) (c*h+2*r+6) := by
  let a := c*h+2*r
  have hn : a+6 ≤ n := by
    have he := Nat.mul_le_mul_right h (show c+2 ≤ w by omega)
    rw [Nat.add_mul, Nat.two_mul] at he
    unfold a
    omega
  let x : Fin h := ⟨r,by omega⟩
  let y : Fin h := ⟨r+1,by omega⟩
  let z : Fin h := ⟨r+2,by omega⟩
  have hx : x.val = r := rfl
  have hy : y.val = r+1 := rfl
  have hz : z.val = r+2 := rfl
  have nxy : x ≠ y := by omega
  have nyz : y ≠ z := by omega
  apply good_six
  apply six
  all_goals try (apply rank_ne <;> omega)
  · obtain ⟨σ,b,e⟩ := test_matching (t := h) m size hc (Or.inr rfl)
    have u := b x
    have v := b y
    have w' := b z
    have E : Align (rank p (c*h + L h x)) (rank p (c*h + L h y)) (rank p (c*h + L h z)) (rank p (c*h + R h (σ x))) (rank p (c*h + R h (σ y))) (rank p (c*h + R h (σ z))) :=
      ⟨e x y,e x z,e y z⟩
    have L0 : c*h + L h x = a := by unfold L a; split_ifs <;> omega
    have R0 : c*h + R h x = (a+1) := by unfold R a; split_ifs <;> omega
    have L1 : c*h + L h y = (a+2) := by unfold L a; split_ifs <;> omega
    have R1 : c*h + R h y = (a+3) := by unfold R a; split_ifs <;> omega
    have L2 : c*h + L h z = (a+4) := by unfold L a; split_ifs <;> omega
    have R2 : c*h + R h z = (a+5) := by unfold R a; split_ifs <;> omega
    have i : σ x = x := by omega
    have j : σ y = y := by omega
    have k : σ z = z := by omega
    rw [i,j,k,L0,L1,L2,R0,R1,R2] at E
    exact E
  · obtain ⟨σ,b,e⟩ := test_matching (t := r) m size hc (Or.inl (by omega))
    have u := b x
    have v := b y
    have w' := b z
    have E : Align (rank p (c*h + L r x)) (rank p (c*h + L r y)) (rank p (c*h + L r z)) (rank p (c*h + R r (σ x))) (rank p (c*h + R r (σ y))) (rank p (c*h + R r (σ z))) :=
      ⟨e x y,e x z,e y z⟩
    have L0 : c*h + L r x = a := by unfold L a; split_ifs <;> omega
    have R0 : c*h + R r x = (a+2) := by unfold R a; split_ifs; omega
    have L1 : c*h + L r y = (a+1) := by unfold L a; split_ifs; omega
    have R1 : c*h + R r y = (a+3) := by unfold R a; split_ifs <;> omega
    have L2 : c*h + L r z = (a+4) := by unfold L a; split_ifs <;> omega
    have R2 : c*h + R r z = (a+5) := by unfold R a; split_ifs <;> omega
    have neq := σ.injective.ne nxy
    have choices : (σ x = x ∧ σ y = y ∧ σ z = z) ∨ (σ x = y ∧ σ y = x ∧ σ z = z) := by omega
    rcases choices with ⟨i,j,k⟩ | ⟨i,j,k⟩
    · left
      rw [i,j,k,L0,L1,L2,R0,R1,R2] at E
      exact E
    · right
      rw [i,j,k,L0,L1,L2,R0,R1,R2] at E
      exact E
  · obtain ⟨σ,b,e⟩ := test_matching (t := (r+1)) m size hc (Or.inl (by omega))
    have u := b x
    have v := b y
    have w' := b z
    have E : Align (rank p (c*h + L (r+1) x)) (rank p (c*h + L (r+1) y)) (rank p (c*h + L (r+1) z)) (rank p (c*h + R (r+1) (σ x))) (rank p (c*h + R (r+1) (σ y))) (rank p (c*h + R (r+1) (σ z))) :=
      ⟨e x y,e x z,e y z⟩
    have L0 : c*h + L (r+1) x = a := by unfold L a; split_ifs <;> omega
    have R0 : c*h + R (r+1) x = (a+1) := by unfold R a; split_ifs <;> omega
    have L1 : c*h + L (r+1) y = (a+2) := by unfold L a; split_ifs <;> omega
    have R1 : c*h + R (r+1) y = (a+4) := by unfold R a; split_ifs; omega
    have L2 : c*h + L (r+1) z = (a+3) := by unfold L a; split_ifs <;> omega
    have R2 : c*h + R (r+1) z = (a+5) := by unfold R a; split_ifs <;> omega
    have neq := σ.injective.ne nyz
    have choices : (σ x = x ∧ σ y = y ∧ σ z = z) ∨ (σ x = x ∧ σ y = z ∧ σ z = y) := by omega
    rcases choices with ⟨i,j,k⟩ | ⟨i,j,k⟩
    · left
      rw [i,j,k,L0,L1,L2,R0,R1,R2] at E
      exact E
    · right
      rw [i,j,k,L0,L1,L2,R0,R1,R2] at E
      exact E
end Grid
