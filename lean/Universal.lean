import Loop

namespace BKKP73
def Bij {A B : Type} (f : A → B) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

def MiddleAut {A : Type} (m l : A → A → A) : Prop :=
  ∀ x, let t := fun y => l x (m y x)
       Bij t ∧ ∀ y z, t (m y z) = m (t y) (t z)

def Universal {A : Type} (m : A → A → A) : Prop :=
  ∀ (B : Type) (e : B) (n l r : B → B → B), LoopLaws e n l r →
    ∀ F G H : B → A, Bij F → Bij G → Bij H →
       (∀ x y, H (n x y) = m (F x) (G y)) → MiddleAut n l

theorem bijective {B : Type} {e : B} {n l r : B → B → B} (hn : LoopLaws e n l r) (x : B) :
    Bij (fun y => l x (n y x)) := by
  constructor
  · intro y z h
    have k := congrArg (n x) h
    change n x (l x (n y x)) = n x (l x (n z x)) at k
    rw [(hn.2 x _).1,(hn.2 x _).1] at k
    exact (hn.2 x y).2.2.2.symm.trans ((congrArg (r x) k).trans (hn.2 x z).2.2.2)
  · intro y
    exact ⟨r x (n x y),(congrArg (l x) (hn.2 x (n x y)).2.2.1).trans (hn.2 x y).2.1⟩

theorem universal : Universal M := by
  intro B e n l r hn F G H _ _ bh h
  let u := G e
  let v := F e
  have f (x : B) : F x = RD u (H x) := by
    have k : H x = M (F x) u := (congrArg H (hn.1 x).2.symm).trans (h x e)
    rw [k,(laws.2 u _).2.2.2]
  have g (y : B) : G y = LD v (H y) := by
    have k : H y = M v (G y) := (congrArg H (hn.1 y).1.symm).trans (h e y)
    rw [k,(laws.2 v _).2.1]
  have op (x y : B) : H (n x y) = iso M LD RD u v (H x) (H y) := by
    rw [h,f x,g y]
    rfl
  have trans (x y : B) : H (l x (n y x)) = mid M LD RD u v (H x) (H y) := by
    have p := (op x (l x (n y x))).symm.trans ((congrArg H (hn.2 x (n y x)).1).trans (op y x))
    unfold mid
    rw [← p]
    unfold iso
    rw [(laws.2 _ _).2.1,(laws.2 _ _).1]
  intro x
  refine ⟨bijective hn x,?_⟩
  intro y z
  apply bh.1
  change H (l x (n (n y z) x)) = H (n (l x (n y x)) (l x (n z x)))
  rw [trans x (n y z),op,op,trans,trans]
  exact preserved u v (H x) (H y) (H z)

theorem problem73 : ∃ (A : Type) (e : A) (m l r : A → A → A) (j : A → A),
    LoopLaws e m l r ∧ Universal m ∧
    (∀ x, m x (j x) = e ∧ m (j x) x = e) ∧
    ¬ (∀ x y, j (m x y) = m (j y) (j x)) :=
  ⟨L,E,M,LD,RD,J,laws,universal,inverses,failure⟩

#print axioms universal
#print axioms problem73
end BKKP73
