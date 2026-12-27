import RowJoint

/-!
# Positive lengths for the four-class, three-row family

A tally is built from arbitrary pairs of omitted profiles, with optional
repetition. Its four final coordinates record the differences of total
omitted counts. At equal price only two sorts of winning omissions
survive, with readily distinguished linear values.
-/

namespace TwoRows

inductive ListDiff (d : Setting) : ℤ → ℤ → ℤ → ℤ → ℤ → Prop where
  | empty : ListDiff d 0 0 0 0 0
  | step {m i j k l : ℤ} {x y : Profile} {r : ℤ} :
      ListDiff d m i j k l → fits d x → good d x → fits d y → ¬good d y → 0 < r →
      ListDiff d (m+r) (i+r*(x.z-y.z)) (j+r*(x.b-y.b)) (k+r*(x.c-y.c)) (l+r*(x.a-y.a))

def trade (d : Setting) (m : ℤ) := 0 < m ∧ ListDiff d m 0 0 0 0

private def amount (d : Setting) (i j k l : ℤ) := cost d ⟨i,j,k,l⟩
private def digit (d : Setting) (i j k l : ℤ) := j+d.k*(i+j+k+l)
private def marker (d : Setting) (v : Profile) := v.b + d.k*size v - d.k*(d.k+1)

private theorem invariant {d : Setting} {m i j k l : ℤ} (t : ListDiff d m i j k l) :
    amount d i j k l ≤ 0 ∧
      (amount d i j k l = 0 → ∃ e : ℤ, 0 ≤ e ∧ m - digit d i j k l = (d.h+2)*e) := by
  induction t with
  | empty =>
    refine ⟨by simp [amount,cost,size],fun _ => ⟨0,by omega,?_⟩⟩
    simp [digit]
  | @step m i j k l x y r _ _ hx fy hy hr ih =>
    obtain ⟨lo,H⟩ := winningBound d hx
    obtain ⟨hi,J⟩ := losingBound d fy hy
    have add : amount d (i+r*(x.z-y.z)) (j+r*(x.b-y.b)) (k+r*(x.c-y.c)) (l+r*(x.a-y.a)) =
        amount d i j k l + r*(cost d x-cost d y) := by
      simp only [amount,cost,size]
      ring
    rw [add]
    have ep := mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (lo.trans hi))
    refine ⟨add_nonpos ih.1 ep,fun eq => ?_⟩
    have prev : amount d i j k l = 0 := by linarith [ih.1]
    have same : cost d x = cost d y :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show r*(cost d x-cost d y) = 0 by omega)).resolve_left hr.ne')
    obtain ⟨u,hu,v⟩ := ih.2 prev
    have fromY : marker d y = 0 := by
      rcases J (by omega) with rfl|rfl|rfl
      all_goals (simp only [marker,size,C,D,B]; ring)
    have fromX : marker d x = 1 - (d.h+2) ∨ marker d x = 1 := by
      rcases H (by omega) with rfl|rfl
      · left; simp only [marker,size,E]; ring
      · right; simp only [marker,size,A]; ring
    have next : m+r-digit d (i+r*(x.z-y.z)) (j+r*(x.b-y.b)) (k+r*(x.c-y.c)) (l+r*(x.a-y.a)) =
        (d.h+2)*u + r*(1-marker d x) := by
      rw [← v]
      simp only [digit,marker,size] at fromY ⊢
      linear_combination r * fromY
    rw [next]
    rcases fromX with a|a
    · exact ⟨u+r,by omega,by rw [a]; ring⟩
    · exact ⟨u,hu,by rw [a]; ring⟩

theorem trade_length {d : Setting} {m : ℤ} (t : trade d m) :
    ∃ u : ℤ, 0 < u ∧ m = (d.h+2)*u := by
  obtain ⟨u,hu,v⟩ := (invariant t.2).2 (by simp [amount,cost,size])
  simp only [digit,add_zero,mul_zero,sub_zero] at v
  refine ⟨u,?_,v⟩
  by_contra! h
  have e : u = 0 := by omega
  rw [e,mul_zero] at v
  exact t.1.ne v.symm

theorem trade_exists (d : Setting) {u : ℤ} (hu : 0 < u) : trade d ((d.h+2)*u) := by
  obtain ⟨be,ba,_,bc,bd,bb⟩ := candidates d
  obtain ⟨ge,ga,_,lc,ld,lb⟩ := verdicts d
  have h := d.hpos
  have t1 := ListDiff.step ListDiff.empty ba ga bd ld (mul_pos (show 0 < d.h by omega) hu)
  have t2 := ListDiff.step t1 ba ga bc lc hu
  have t3 := ListDiff.step t2 be ge bb lb hu
  refine ⟨mul_pos (by omega) hu,?_⟩
  simp only [A,E,C,D,B,d.hk_eq] at t3
  convert t3 using 1 <;> ring

theorem ordinary_spectrum (d : Setting) (m : ℤ) :
    trade d m ↔ ∃ u : ℤ, 0 < u ∧ m = (d.h+2)*u := by
  constructor
  · exact trade_length
  · rintro ⟨u,hu,rfl⟩
    exact trade_exists d hu

theorem every_target {m : ℤ} (hm : 3 ≤ m) : ∃ d : Setting,
    d.h + 2 = m ∧ (d.p = if m = 3 then 2 else 1) ∧
      ∀ n : ℤ, trade d n ↔ ∃ u : ℤ, 0 < u ∧ n = m*u := by
  let p : ℤ := if m = 3 then 2 else 1
  obtain ⟨d,h,pd⟩ := parameters (h := m-2) (p := p)
    (by omega) (by unfold p; split <;> omega) (by unfold p; split <;> omega)
  have em : d.h+2 = m := by omega
  refine ⟨d,em,pd,fun n => ?_⟩
  rw [ordinary_spectrum,em]

end TwoRows

#print axioms TwoRows.trade_length
#print axioms TwoRows.trade_exists
#print axioms TwoRows.ordinary_spectrum
#print axioms TwoRows.every_target
