import KeyLoop

/-! One invariant, used both for certifying the loop and separating the keys. -/
namespace VanReesKey

variable {P Q : Type}

def Latin (m : P → P → P) : Prop :=
  ∀ x, Function.Bijective (m x) ∧ Function.Bijective (fun y => m y x)

def LoopLaw (m : P → P → P) (e : P) : Prop :=
  Latin m ∧ (∀ x, m e x = x ∧ m x e = x)

def Isotopic (m : P → P → P) (n : Q → Q → Q) : Prop :=
  ∃ A B C : P ≃ Q, ∀ x y, n (A x) (B y) = C (m x y)

def Isomorphic (m : P → P → P) (n : Q → Q → Q) : Prop :=
  ∃ A : P ≃ Q, ∀ x y, n (A x) (A y) = A (m x y)

theorem iso_isotopy {m : P → P → P} {n : Q → Q → Q}
    (h : Isomorphic m n) : Isotopic m n := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, A, A, hA⟩

/-- The left braid with both intermediate left quotients written relationally. -/
def Row (m : P → P → P) : Prop :=
  ∀ x y z a b, m y a = m x z → m x b = m y z → m x a = m y b

theorem transfer {m : P → P → P} {n : Q → Q → Q}
    (h : Isotopic m n) (r : Row m) : Row n := by
  obtain ⟨A, B, C, perm⟩ := h
  intro x y z a b
  obtain ⟨p, rfl⟩ := A.surjective x
  obtain ⟨q, rfl⟩ := A.surjective y
  obtain ⟨u, rfl⟩ := B.surjective z
  obtain ⟨v, rfl⟩ := B.surjective a
  obtain ⟨w, rfl⟩ := B.surjective b
  simp only [perm, Equiv.apply_eq_iff_eq]
  exact r p q u v w

theorem row_cube {m : P → P → P} {e : P} (h : LoopLaw m e) (r : Row m)
    (x z : P) : m x (m x (m x z)) = z := by
  rw [r x e (m x z) (m x (m x z)) z (h.2 _).1 (h.2 _).1.symm, (h.2 z).1]

def Column (m : P → P → P) : Prop := Row (fun x y => m y x)

theorem column_transfer {m : P → P → P} {n : Q → Q → Q}
    (h : Isotopic m n) (r : Column m) : Column n := by
  obtain ⟨A, B, C, perm⟩ := h
  exact transfer (m := fun x y => m y x) (n := fun x y => n y x)
    ⟨B, A, C, fun x y => perm y x⟩ r

def VanRees (m : P → P → P) : Prop :=
  Latin m ∧ ∀ (X : Type) (n : X → X → X) (e : X), Isotopic m n → LoopLaw n e →
     ∀ x z, n x (n x (n x z)) = z ∧ n (n (n z x) x) x = z

theorem van_rees_of_rows {m : P → P → P}
    (q : Latin m) (r : Row m) (c : Column m) : VanRees m := by
  refine ⟨q, ?_⟩
  intro X n e iso lp x z
  have opposite : LoopLaw (fun x y => n y x) e :=
    ⟨fun i => (lp.1 i).symm, fun i => (lp.2 i).symm⟩
  exact ⟨row_cube lp (transfer iso r) x z, row_cube opposite (column_transfer iso c) x z⟩

def Steiner (m : P → P → P) : Prop :=
  Latin m ∧ (∀ x, m x x = x) ∧ (∀ x y, m x y = m y x) ∧ (∀ x y, m x (m x y) = y)

theorem steiner_of_laws {m : P → P → P}
    (i : ∀ x, m x x = x) (c : ∀ x y, m x y = m y x)
    (l : ∀ x y, m x (m x y) = y) : Steiner m := by
  have b (x : P) : Function.Bijective (m x) := Function.Involutive.bijective (l x)
  refine ⟨?_, i, c, l⟩
  intro x
  rw [show (fun y => m y x) = m x from funext fun y => c y x]
  exact ⟨b x, b x⟩

theorem row_iff {m : P → P → P} (s : Steiner m) :
    Row m ↔ ∀ x y z, m x (m y (m x z)) = m y (m x (m y z)) := by
  have l := s.2.2.2
  constructor
  · exact fun r x y z => r x y z _ _ (l y _) (l x _)
  · intro h x y z a b ha hb
    simpa only [← ha, ← hb, l] using h x y z

theorem steiner_van_rees {m : P → P → P} (s : Steiner m) (r : Row m) : VanRees m := by
  have eq : (fun x y => m y x) = m := funext fun x => funext fun y => s.2.2.1 y x
  exact van_rees_of_rows s.1 r (by unfold Column; rw [eq]; exact r)

end VanReesKey

#print axioms VanReesKey.Latin
#print axioms VanReesKey.LoopLaw
#print axioms VanReesKey.Isotopic
#print axioms VanReesKey.Isomorphic
#print axioms VanReesKey.iso_isotopy
#print axioms VanReesKey.Row
#print axioms VanReesKey.transfer
#print axioms VanReesKey.row_cube
#print axioms VanReesKey.Column
#print axioms VanReesKey.column_transfer
#print axioms VanReesKey.VanRees
#print axioms VanReesKey.van_rees_of_rows
#print axioms VanReesKey.Steiner
#print axioms VanReesKey.steiner_of_laws
#print axioms VanReesKey.row_iff
#print axioms VanReesKey.steiner_van_rees
