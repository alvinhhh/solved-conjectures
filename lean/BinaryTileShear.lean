import BinaryTileTriangle

/-! A shear into a hyperplane preserves the two unaffected polar pairs.
It yields a triangle for every translate in polar rank at least six. -/

namespace BinaryTile

variable {V : Type} [AddCommGroup V] {F : Form V}

structure Pair (F : Form V) where
  a : V
  b : V
  one : F.b a b = 1

def Pair.perp (P : Pair F) (v : V) : Prop := F.b v P.a = 0 ∧ F.b v P.b = 0

def Pair.apart (P Q : Pair F) : Prop := P.perp Q.a ∧ P.perp Q.b

theorem Pair.apart_comm {P Q : Pair F} (h : P.apart Q) : Q.apart P :=
  ⟨⟨(F.sym _ _).trans h.1.1,(F.sym _ _).trans h.2.1⟩,
   ⟨(F.sym _ _).trans h.1.2,(F.sym _ _).trans h.2.2⟩⟩

def shear (F : Form V) (x t u : V) : V := if F.b x u = 0 then u else u+t

variable {x u v t : V}

theorem shear_into (ht : F.b x t = 1) (u : V) : F.b x (shear F x t u) = 0 := by
  unfold shear
  split
  · assumption
  · rename_i h
    rw [F.plus,(cases_bit _).resolve_left h,ht,twice_bit]

theorem shear_preserves (hu : F.b t u = 0) (hv : F.b t v = 0) (x : V) :
    F.b (shear F x t u) (shear F x t v) = F.b u v := by
  have ut := (F.sym u t).trans hu
  unfold shear
  split <;> split <;> simp [F.plus,F.plus_left,hv,ut,F.alt]

theorem triangle_shear (P Q : Pair F) (sep : P.apart Q)
    (hp : P.perp t) (hq : Q.perp t) (ht : F.b x t = 1) : Triangle F x := by
  apply triangle_of_two ((shear_preserves hp.1 hp.2 x).trans P.one)
    ((shear_preserves hq.1 hq.2 x).trans Q.one)
  · exact ⟨shear_into ht _,(shear_preserves hq.1 hp.1 x).trans sep.1.1,
                          (shear_preserves hq.2 hp.1 x).trans sep.2.1⟩
  · exact ⟨shear_into ht _,(shear_preserves hq.1 hp.2 x).trans sep.1.2,
                          (shear_preserves hq.2 hp.2 x).trans sep.2.2⟩
  · exact shear_into ht _
  · exact shear_into ht _

theorem triangle_outside (P Q R : Pair F)
    (pq : P.apart Q) (pr : P.apart R) (qr : Q.apart R)
    (h : ¬ R.perp x) : Triangle F x := by
  rcases cases_bit (F.b x R.a) with a|a
  · exact triangle_shear P Q pq pr.2 qr.2
      ((cases_bit (F.b x R.b)).resolve_left (fun b => h ⟨a,b⟩))
  · exact triangle_shear P Q pq pr.1 qr.1 a

def RankSix (F : Form V) : Prop := ∃ P Q R : Pair F, P.apart Q ∧ P.apart R ∧ Q.apart R

theorem triangle (h : RankSix F) (x : V) : Triangle F x := by
  obtain ⟨P,Q,R,pq,pr,qr⟩ := h
  by_cases hp : P.perp x
  · by_cases hq : Q.perp x
    · exact triangle_of_two P.one Q.one ⟨hp.1,pq.1.1,pq.2.1⟩
        ⟨hp.2,pq.1.2,pq.2.2⟩ hq.1 hq.2
    · exact triangle_outside P R Q pr pq (Pair.apart_comm qr) hq
  · exact triangle_outside Q R P qr (Pair.apart_comm pq) (Pair.apart_comm pr) hp


end BinaryTile
