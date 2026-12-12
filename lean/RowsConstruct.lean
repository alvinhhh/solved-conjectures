import RowsZone
import RowsAttain
import Mathlib.Tactic.Linarith

/-! Moving all the first zone's A's out gives a smaller competitor at the upper threshold. -/
namespace TernaryRows

private theorem ahead (t q : ℕ) (u v : Word) :
    Earlier (run B t ++ C::u) (run B q ++ A::v) := by
  induction q generalizing t with
  | zero =>
    cases t with
    | zero => exact List.Lex.rel (by decide : C < A)
    | succ t =>
      simp only [run, List.replicate_succ, List.cons_append, List.replicate_zero,
        List.nil_append]
      exact List.Lex.rel (by decide : B < A)
  | succ q ih =>
    cases t with
    | zero =>
      simp only [run, List.replicate_succ, List.cons_append, List.replicate_zero,
        List.nil_append]
      exact List.Lex.rel (by decide : C < B)
    | succ t =>
      simp only [run, List.replicate_succ, List.cons_append]
      exact List.Lex.cons (ih t)

theorem large_reject {a b q h D e : ℕ} (hb : 1 ≤ b) (hh : h < a) (hd : a ≤ D)
    (hp : a*b + D*min e (b+q) ≤ 3*a*min e (b+q) + h) :
    Reject (sample a b q h D e) := by
  let j := min e (b+q)
  let t := 3*a*j + h - (a*b + D*j)
  have hba : B ≠ A := by decide
  have hab : h ≤ a*b := hh.le.trans (Nat.le_mul_of_pos_right a hb)
  have ht : t ≤ 2*a*(2*j) := by
    have hm : t ≤ 3*a*j := by unfold t; omega
    exact hm.trans (by nlinarith)
  obtain ⟨y,hy,hval⟩ := attain (2*a) (2*j) t ht
  let x := run B (b+q-j)
  let z := test (D-a) (e-j)
  have hx : Zone x (a-a) (b+q-j) := by
    simp [Zone,x,run,List.count_replicate,A,B,C]
  have hz : Zone z (D-a) (e-j) := by
    simp [Zone,z,test,run,List.count_replicate,A,B,C]
  refine ⟨zones x y z, (zone_iff hb hh.le hx.2.2 hy.2.2 hz.2.2).mpr ?_, ?_⟩
  · refine ⟨a,j,le_rfl,hd,Nat.min_le_right _ _,Nat.min_le_left _ _,hx,hy,hz,?_⟩
    have hzero : pairs B A z = 0 := by
      unfold z test
      rw [pairs_append,
        pairs_run hba, pairs_run hba]
      simp [run,List.count_replicate,A,B]
    rw [hval,hzero,show pairs B A x = 0 from pairs_run hba _ _,Nat.sub_self,
      Nat.mul_zero,Nat.mul_comm b a]
    change a*b + D*j ≤ 3*a*j + h at hp
    unfold t
    omega
  · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show a-h ≠ 0 by omega)
    have he : run A (a-h) = A :: run A k := by rw [hk,run,List.replicate_succ]
    simp only [zones, sample, front, he, x, List.append_assoc,
      List.cons_append]
    exact ahead _ _ _ _

end TernaryRows
