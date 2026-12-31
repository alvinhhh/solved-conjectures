import Init

/-! Six symmetric rank-two generators over the two-element field.
A mask records either a set of generators or a binary coefficient vector. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

namespace SymmetricFour

structure Mask where
  ab : Bool
  cd : Bool
  ac : Bool
  bd : Bool
  ad : Bool
  bc : Bool

def sub (x s : Mask) : Bool :=
  (!x.ab || s.ab) && (!x.cd || s.cd) && (!x.ac || s.ac) &&
  (!x.bd || s.bd) && (!x.ad || s.ad) && (!x.bc || s.bc)

def card (x : Mask) : Nat :=
  x.ab.toNat + x.cd.toNat + x.ac.toNat + x.bd.toNat + x.ad.toNat + x.bc.toNat

/-- Vanishing of the four rows of the symmetric matrix times (a,b,c,d).
Its off-diagonal entries have the indicated labels, with zero diagonal. -/
def kills (x : Mask) (a b c d : Bool) : Bool :=
  !((x.ab && b) ^^ (x.ac && c) ^^ (x.ad && d)) &&
  !((x.ab && a) ^^ (x.bc && c) ^^ (x.bd && d)) &&
  !((x.ac && a) ^^ (x.bc && b) ^^ (x.cd && d)) &&
  !((x.ad && a) ^^ (x.bd && b) ^^ (x.cd && c))

def sum2 (f : Bool → Nat) : Nat := f false + f true

def kernelSize (x : Mask) : Nat :=
  sum2 fun a => sum2 fun b => sum2 fun c => sum2 fun d =>
    (kills x a b c d).toNat

def pf (x : Mask) : Bool :=
  (x.ab && x.cd) ^^ (x.ac && x.bd) ^^ (x.ad && x.bc)

theorem rank_test (x : Mask) :
    4 ≤ kernelSize x ↔ pf x = false := by
  cases x with
  | mk a b c d e f =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem generators (x : Mask) : card x = 1 → kernelSize x = 4 := by
  cases x with
  | mk a b c d e f =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

def Face (s : Mask) : Prop := ∀ x, sub x s = true → 4 ≤ kernelSize x

def clean (s : Mask) : Bool :=
  !((s.ab && s.cd) || (s.ac && s.bd) || (s.ad && s.bc))

def witness (s : Mask) : Mask :=
  if s.ab && s.cd then ⟨true,true,false,false,false,false⟩
  else if s.ac && s.bd then ⟨false,false,true,true,false,false⟩
  else ⟨false,false,false,false,true,true⟩

private theorem dirty (s : Mask) : clean s = false →
    sub (witness s) s = true ∧ pf (witness s) = true := by
  cases s with
  | mk a b c d e f =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem weaker {a b c d : Bool} (left : (!a || c) = true) (right : (!b || d) = true)
    (ok : (c && d) = false) : (a && b) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> trivial

theorem face_iff (s : Mask) : Face s ↔ clean s = true := by
  constructor
  · intro h
    cases e : clean s with
    | true => rfl
    | false =>
      have w := dirty s e
      have z := (rank_test _).mp (h _ w.1)
      rw [w.2] at z
      contradiction
  · intro h x xs
    simp only [sub, Bool.and_eq_true] at xs
    simp only [clean, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    apply (rank_test x).mpr
    obtain ⟨⟨⟨⟨⟨ab,cd⟩,ac⟩,bd⟩,ad⟩,bc⟩ := xs
    rw [pf, weaker ab cd h.1.1, weaker ac bd h.1.2, weaker ad bc h.2]
    rfl
/-- Fill every vacant opposite pair on its first side or on its second. -/
def fill (s : Mask) (i : Bool) : Mask :=
  ⟨s.ab || (i && !s.cd), s.cd || (!i && !s.ab),
   s.ac || (i && !s.bd), s.bd || (!i && !s.ac),
   s.ad || (i && !s.bc), s.bc || (!i && !s.ad)⟩

def join (x y : Mask) : Mask :=
  ⟨x.ab || y.ab, x.cd || y.cd, x.ac || y.ac,
   x.bd || y.bd, x.ad || y.ad, x.bc || y.bc⟩

private theorem fork (s : Mask) : clean s = true → card s ≤ 2 →
    (clean (fill s true) = true ∧ sub s (fill s true) = true) ∧
    (clean (fill s false) = true ∧ sub s (fill s false) = true) ∧
    clean (join (fill s true) (fill s false)) = false := by
  cases s with
  | mk a b c d e f =>
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem transBit {a b c : Bool} :
    (!a || b) = true → (!b || c) = true → (!a || c) = true := by
  cases a <;> cases b <;> cases c <;> decide

private theorem bothBit {a b c : Bool} :
    (!a || c) = true → (!b || c) = true → (!(a || b) || c) = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem downward {u t : Mask} (h : Face t) (s : sub u t = true) : Face u := by
  intro x q
  apply h
  simp only [sub, Bool.and_eq_true] at s q ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := q
  obtain ⟨⟨⟨⟨⟨i,j⟩,k⟩,l⟩,m⟩,n⟩ := s
  exact ⟨⟨⟨⟨⟨transBit a i, transBit b j⟩, transBit c k⟩, transBit d l⟩, transBit e m⟩,
    transBit f n⟩

private theorem both {x y t : Mask} (q : sub x t = true) (s : sub y t = true) :
    sub (join x y) t = true := by
  simp only [sub, join, Bool.and_eq_true] at s q ⊢
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := q
  obtain ⟨⟨⟨⟨⟨i,j⟩,k⟩,l⟩,m⟩,n⟩ := s
  exact ⟨⟨⟨⟨⟨bothBit a i, bothBit b j⟩, bothBit c k⟩, bothBit d l⟩, bothBit e m⟩,
    bothBit f n⟩

inductive Collapses (d : Nat) : (Mask → Prop) → Prop where
  | void {K : Mask → Prop} (empty : ∀ s, ¬K s) : Collapses d K
  | step {K : Mask → Prop} {s t : Mask} (size : card s ≤ d) (hs : K s) (ht : K t)
      (incl : sub s t = true) (top : ∀ u, K u → sub s u = true → sub u t = true)
      (next : Collapses d (fun u => K u ∧ sub s u = false)) : Collapses d K

theorem obstruction : ¬Collapses 2 Face := by
  intro h
  cases h with
  | void empty =>
    exact empty ⟨false,false,false,false,false,false⟩ ((face_iff _).mpr rfl)
  | @step _ s t size hs ht _ top _ =>
    obtain ⟨a,b,c⟩ := fork s ((face_iff s).mp hs) size
    have left := top _ ((face_iff _).mpr a.1) a.2
    have right := top _ ((face_iff _).mpr b.1) b.2
    have z := (face_iff _).mp (downward ht (both left right))
    rw [c] at z
    contradiction

end SymmetricFour
