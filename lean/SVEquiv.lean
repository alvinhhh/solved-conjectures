import SVLoop

namespace AssocTest
variable {X : Type} {q : Law X} {A : Set X}

def turn (q : Law X) (x a : X) : X := q.rd (q.mul x a) x

theorem turn_inner (h : IsLoop q) (x : X) : Inner q (turn q x) := by
  refine ⟨?_,?_⟩
  · exact Word.unright (q := q) x (Word.left (q := q) x (Word.start (q := q)))
  · unfold turn
    rw [h.2.1]
    exact (congrArg (fun b => q.rd b x) (h.1 x)).symm.trans (h.2.2.2.2.1 _ _)

theorem middle (h : IsLoop q) (hs : C6 q A) : C4 q A := by
  intro a ha b hb x
  have dr : q.rd b q.e = b :=
    (congrArg (fun t => q.rd t q.e) (h.2.1 b)).symm.trans (h.2.2.2.2.1 _ _)
  have ta : q.rd a a = q.e :=
    (congrArg (fun t => q.rd t a) (h.1 a)).symm.trans (h.2.2.2.2.1 _ _)
  have v := hs a ha x b q.e (by rw [dr]; exact hb)
  unfold assoc at v
  rw [h.2.1, h.2.1, h.2.2.2.2.1, ta] at v
  have w := congrArg (fun t => q.mul t a) v
  change q.mul (q.rd (q.rd (q.mul (q.mul a x) b) (q.mul x b)) a) a = q.mul q.e a at w
  rw [h.2.2.2.2.2, h.1] at w
  have z := congrArg (fun t => q.mul t (q.mul x b)) w
  change q.mul (q.rd (q.mul (q.mul a x) b) (q.mul x b)) (q.mul x b) = q.mul a (q.mul x b) at z
  rwa [h.2.2.2.2.2] at z

/-- Only the conjugation maps on A are needed for the exchange. -/
theorem exchange (h : IsLoop q) (hm : C4 q A)
    (ht : ∀ x, Set.BijOn (turn q x) A A ∧
      ∀ a ∈ A, ∀ b ∈ A, turn q x (q.mul a b) = q.mul (turn q x a) (turn q x b)) :
    C3 q A ↔ C5 q A := by
  have push (x a : X) : q.mul (turn q x a) x = q.mul x a := h.2.2.2.2.2 _ _
  constructor
  · intro h3 a ha b hb x
    have t := ht x
    calc
      q.mul (q.mul x a) b = q.mul (q.mul (turn q x a) x) b := by rw [push]
      _ = q.mul (turn q x a) (q.mul x b) := hm _ (t.1.1 ha) _ hb _
      _ = q.mul (turn q x a) (q.mul (turn q x b) x) := by rw [push]
      _ = q.mul (q.mul (turn q x a) (turn q x b)) x :=
        (h3 _ (t.1.1 ha) _ (t.1.1 hb) x).symm
      _ = q.mul x (q.mul a b) := by rw [← t.2 a ha b hb, push]
  · intro h5 a ha b hb x
    have t := ht x
    obtain ⟨c,hc,rfl⟩ := t.1.2.2 ha
    obtain ⟨d,hd,rfl⟩ := t.1.2.2 hb
    calc
      q.mul (q.mul (turn q x c) (turn q x d)) x = q.mul x (q.mul c d) := by
        rw [← t.2 c hc d hd, push]
      _ = q.mul (q.mul x c) d := (h5 _ hc _ hd _).symm
      _ = q.mul (q.mul (turn q x c) x) d := by rw [push]
      _ = q.mul (turn q x c) (q.mul x d) := hm _ (t.1.1 hc) _ hd _
      _ = q.mul (turn q x c) (q.mul (turn q x d) x) := by rw [push]

theorem reduced (h : IsLoop q) :
    (A3 q A ↔ C1 q A ∧ C2 q A ∧ C3 q A ∧ C6 q A) ∧
    (A3 q A ↔ C1 q A ∧ C2 q A ∧ C5 q A ∧ C6 q A) := by
  constructor
  · constructor
    · rintro ⟨h1,h2,h3,_,_,h6⟩
      exact ⟨h1,h2,h3,h6⟩
    · rintro ⟨h1,h2,h3,h6⟩
      have h4 := middle h h6
      exact ⟨h1,h2,h3,h4,(exchange h h4 (fun x => h1 _ (turn_inner h x))).mp h3,h6⟩
  · constructor
    · rintro ⟨h1,h2,_,_,h5,h6⟩
      exact ⟨h1,h2,h5,h6⟩
    · rintro ⟨h1,h2,h5,h6⟩
      have h4 := middle h h6
      exact ⟨h1,h2,(exchange h h4 (fun x => h1 _ (turn_inner h x))).mpr h5,h4,h5,h6⟩

end AssocTest

#print axioms AssocTest.turn
#print axioms AssocTest.turn_inner
#print axioms AssocTest.middle
#print axioms AssocTest.exchange
#print axioms AssocTest.reduced
