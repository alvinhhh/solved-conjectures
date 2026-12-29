import Mathlib.Data.ZMod.Basic

/-! A triangle in a binary quadratic level set, with one extra linear
constraint. Nondegeneracy in four directions suffices. -/

namespace BinaryTile

abbrev Bit := ZMod 2

theorem cases_bit (a : Bit) : a = 0 ∨ a = 1 := (by decide : ∀ b : Bit, b = 0 ∨ b = 1) a

theorem twice_bit (a : Bit) : a + a = 0 := (by decide : ∀ b : Bit, b + b = 0) a

theorem sum_three : (1 : Bit) + 1 + 1 = 1 := by decide

variable {V : Type} [AddCommGroup V]

structure Form (V : Type) [AddCommGroup V] where
  q : V → Bit
  b : V → V → Bit
  quad : ∀ x y, q (x+y) = q x + q y + b x y
  alt : ∀ x, b x x = 0
  sym : ∀ x y, b x y = b y x
  plus : ∀ x y z, b x (y+z) = b x y + b x z

theorem Form.plus_left (F : Form V) (x y z : V) :
    F.b (x+y) z = F.b x z + F.b y z := by
  rw [F.sym,F.plus,F.sym z x,F.sym z y]

def Fit (F : Form V) (x c d a : V) : Prop :=
  F.b x a = 0 ∧ F.b c a = 0 ∧ F.b d a = 0

variable {F : Form V} {x a b c d : V}

theorem Fit.sum (u : Fit F x c d a) (v : Fit F x c d b) : Fit F x c d (a+b) := by
  unfold Fit
  rw [F.plus,F.plus,F.plus,u.1,u.2.1,u.2.2,v.1,v.2.1,v.2.2,zero_add]
  exact ⟨rfl,rfl,rfl⟩

theorem choose_first (ab : F.b a b = 1) (ha : Fit F x c d a) (hb : Fit F x c d b) :
    ∃ u v, Fit F x c d u ∧ Fit F x c d v ∧ F.q u = 1 ∧ F.b u v = 1 := by
  rcases cases_bit (F.q a) with qa|qa
  · rcases cases_bit (F.q b) with qb|qb
    · refine ⟨a+b,b,ha.sum hb,hb,?_,?_⟩
      · rw [F.quad,qa,qb,ab,zero_add,zero_add]
      · rw [F.plus_left,F.alt,ab,add_zero]
    · exact ⟨b,a,hb,ha,qb,(F.sym b a).trans ab⟩
  · exact ⟨a,b,ha,hb,qa,ab⟩

def Triangle (F : Form V) (x : V) : Prop :=
  ∃ u v, F.b x u = 0 ∧ F.b x v = 0 ∧ F.q u = 1 ∧ F.q v = 1 ∧ F.q (u+v) = 1

theorem triangle_of_two (ab : F.b a b = 1) (cd : F.b c d = 1)
    (ha : Fit F x c d a) (hb : Fit F x c d b)
    (cx : F.b x c = 0) (dx : F.b x d = 0) : Triangle F x := by
  obtain ⟨u,v,hu,hv,uq,uv⟩ := choose_first ab ha hb
  rcases cases_bit (F.q v) with vq|vq
  · have hc : Fit F x u v c := ⟨cx,(F.sym u c).trans hu.2.1,(F.sym v c).trans hv.2.1⟩
    have hd : Fit F x u v d := ⟨dx,(F.sym u d).trans hu.2.2,(F.sym v d).trans hv.2.2⟩
    obtain ⟨w,_,hw,_,wq,_⟩ := choose_first cd hc hd
    have qvw : F.q (v+w) = 1 := by rw [F.quad,vq,wq,hw.2.2,zero_add,add_zero]
    refine ⟨u,v+w,hu.1,?_,uq,qvw,?_⟩
    · rw [F.plus,hv.1,hw.1,zero_add]
    · rw [F.quad,uq,qvw,F.plus,uv,hw.2.1,add_zero,sum_three]
  · exact ⟨u,v,hu.1,hv.1,uq,vq,by rw [F.quad,uq,vq,uv,sum_three]⟩


end BinaryTile
