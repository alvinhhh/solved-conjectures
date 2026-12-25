import ReesLines

namespace ReesPlane

/-- A quasigroup with a two-sided identity. -/
def LoopLaw {X : Type} (m : X → X → X) (e : X) : Prop :=
  (∀ x, Function.Bijective (m x) ∧ Function.Bijective (fun y => m y x)) ∧
  (∀ x, m e x = x ∧ m x e = x)

/-- Kinyon–Wanless, Theorem 1(4). The three bijections carry an arbitrary isotope. -/
def AllCubes (m : Point → Point → Point) : Prop :=
  ∀ (X : Type) (n : X → X → X) (e : X), LoopLaw n e →
    ∀ A B C : Point ≃ X, (∀ a b, n (A a) (B b) = C (m a b)) →
      ∀ x, n x (n x x) = e ∧ n (n x x) x = e

theorem loop_law : LoopLaw mul 0 := by
  refine ⟨?_, unit⟩
  intro p
  have left : Function.LeftInverse (mul (-p)) (mul p) := cancel p
  have right : Function.RightInverse (mul (-p)) (mul p) := by
    intro q
    simpa only [neg_neg] using cancel (-p) q
  rw [show (fun q => mul q p) = mul p from funext (fun q => comm q p)]
  exact ⟨⟨left.injective, right.surjective⟩, ⟨left.injective, right.surjective⟩⟩

private theorem row {X : Type} (n : X → X → X)
    (A B C : Point ≃ X) (h : ∀ a b, n (A a) (B b) = C (mul a b))
    (x y z a b : X) (ha : n y a = n x z) (hb : n x b = n y z) : n x a = n y b := by
  obtain ⟨p, rfl⟩ := A.surjective x
  obtain ⟨q, rfl⟩ := A.surjective y
  obtain ⟨t, rfl⟩ := B.surjective z
  obtain ⟨u, rfl⟩ := B.surjective a
  obtain ⟨v, rfl⟩ := B.surjective b
  simp only [h, Equiv.apply_eq_iff_eq] at ha hb ⊢
  simpa only [← ha, ← hb, cancel] using braid p q t

private theorem left_cube {X : Type} (n : X → X → X) (e : X) (law : LoopLaw n e)
    (A B C : Point ≃ X) (h : ∀ a b, n (A a) (B b) = C (mul a b))
    (x : X) : n x (n x x) = e := by
  have r := row n A B C h x e (n x x) (n x (n x x)) x
    (law.2 _).1 (law.2 _).1.symm
  rw [(law.2 x).1] at r
  exact (law.1 x).1.injective (r.trans (law.2 x).2.symm)

theorem all_cubes : AllCubes mul := by
  intro X n e law A B C h x
  refine ⟨left_cube n e law A B C h x, ?_⟩
  have opp : LoopLaw (fun a b => n b a) e :=
    ⟨fun a => (law.1 a).symm, fun a => (law.2 a).symm⟩
  exact left_cube _ e opp B A C (fun a b => (h b a).trans (congrArg C (comm b a))) x

/-- Closure under multiplication and both divisions. -/
def Subloop (S : Point → Prop) : Prop :=
  S 0 ∧ ∀ x y, S x → S y → S (mul x y) ∧ S (mul (-x) y) ∧ S (mul x (-y))

def Generated (p q r : Point) : Prop :=
  ∀ S : Point → Prop, Subloop S → S p → S q → S r

def Diassociative : Prop :=
  ∀ p q x y z, Generated p q x → Generated p q y → Generated p q z →
    mul (mul x y) z = mul x (mul y z)

theorem divisions (p q : Point) :
    mul p (mul (-p) q) = q ∧ mul (mul q (-p)) p = q := by
  have h : mul p (mul (-p) q) = q := by simpa only [neg_neg] using cancel (-p) q
  exact ⟨h, by rw [comm _ p, comm q, h]⟩

private theorem chart_axes (p q : Point) :
    chart p q 0 0 = 0 ∧ chart p q 1 0 = p ∧ chart p q 0 1 = q := by
  have z (x : Point) : scale 0 x = 0 := by
    obtain ⟨a,b,c,d,e⟩ := x
    simp [scale]
  have o (x : Point) : scale 1 x = x := by
    obtain ⟨a,b,c,d,e⟩ := x
    simp [scale]
  simp only [chart, z, o]
  exact ⟨(unit 0).1, (unit p).2, (unit q).1⟩

theorem chart_contains (p q r : Point) (h : Generated p q r) :
    ∃ a b, chart p q a b = r := by
  let S := fun t => ∃ a b, chart p q a b = t
  obtain ⟨e,l,u⟩ := chart_axes p q
  have hm (x y) (hx : S x) (hy : S y) : S (mul x y) := by
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c, b+d, (chart_add p q a b c d).symm⟩
  have hn (x) (hx : S x) : S (-x) := by
    rw [← square x]
    exact hm x x hx hx
  have hs : Subloop S :=
    ⟨⟨0,0,e⟩, fun x y hx hy => ⟨hm x y hx hy, hm _ _ (hn x hx) hy, hm _ _ hx (hn y hy)⟩⟩
  exact h S hs ⟨1,0,l⟩ ⟨0,1,u⟩

theorem diassociative : Diassociative := by
  intro p q x y z hx hy hz
  obtain ⟨a,b,rfl⟩ := chart_contains p q x hx
  obtain ⟨c,d,rfl⟩ := chart_contains p q y hy
  obtain ⟨e,f,rfl⟩ := chart_contains p q z hz
  simp only [chart_add, add_assoc]

def Moufang (m : Point → Point → Point) : Prop :=
  ∀ x y z, m (m x y) (m z x) = m (m x (m y z)) x

theorem failure : ¬ Moufang mul := by
  intro h
  have e := h (1,0,0,0,0) (0,1,0,0,0) (0,0,1,0,0)
  have f := congrArg (fun t : Point => t.2.2.2.2) e
  exact (by decide +kernel : (1 : K) ≠ 0) f

/-- A negative answer, even with commutativity, to Kinyon–Wanless Problem 3. -/
theorem problem_three :
    Fintype.card Point = 243 ∧ LoopLaw mul 0 ∧
    (∀ x y, mul x y = mul y x) ∧ AllCubes mul ∧ Diassociative ∧ ¬ Moufang mul :=
  ⟨size, loop_law, comm, all_cubes, diassociative, failure⟩

end ReesPlane

#print axioms ReesPlane.LoopLaw
#print axioms ReesPlane.AllCubes
#print axioms ReesPlane.loop_law
#print axioms ReesPlane.all_cubes
#print axioms ReesPlane.Subloop
#print axioms ReesPlane.Generated
#print axioms ReesPlane.Diassociative
#print axioms ReesPlane.divisions
#print axioms ReesPlane.chart_contains
#print axioms ReesPlane.diassociative
#print axioms ReesPlane.Moufang
#print axioms ReesPlane.failure
#print axioms ReesPlane.problem_three
