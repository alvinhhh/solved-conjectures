import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Four voter types and three shift-minimal winning profiles

The coordinates are counts of voters omitted in decreasing order of
desirability.  Omitting less in prefix order means a stronger coalition.
-/

namespace TwoRows

structure Setting where
  h : ℤ
  p : ℤ
  k : ℤ
  M : ℤ
  L : ℤ
  hpos : 1 ≤ h
  ppos : 1 ≤ p
  hk : h < k
  pk : p+1 < k
  hk_eq : k = p*(h+1)
  mid : M = p*h+1
  low : L = (k-1)*M-p
  spread : 2*p < (k-2)*M

theorem parameters {h p : ℤ} (hh : 1 ≤ h) (hp : 1 ≤ p) (hn : 2 ≤ h ∨ p = 2) :
    ∃ d : Setting, d.h = h ∧ d.p = p := by
  let k := p*(h+1)
  let M := p*h+1
  have ph := mul_nonneg (show 0 ≤ p-1 by omega) (show 0 ≤ h-1 by omega)
  have hm : p < M := by unfold M; nlinarith
  have kh : h < k := by unfold k; nlinarith
  have pk : p+1 < k := by unfold k; rcases hn with a|a <;> nlinarith
  have spread : 2*p < (k-2)*M := by
    by_cases q : p = 1
    · have hm' : 3 ≤ M := by unfold M; subst p; omega
      nlinarith [mul_nonneg (show 0 ≤ k-3 by omega) (show 0 ≤ M by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ k-4 by omega) (show 0 ≤ M by omega)]
  exact ⟨⟨h,p,k,M,(k-1)*M-p,hh,hp,kh,pk,rfl,rfl,rfl,spread⟩,rfl,rfl⟩

structure Profile where
  z : ℤ
  b : ℤ
  c : ℤ
  a : ℤ

def size (x : Profile) := x.z+x.b+x.c+x.a

def fits (d : Setting) (x : Profile) : Prop :=
  0 ≤ x.z ∧ x.z ≤ d.h ∧ 0 ≤ x.b ∧ x.b ≤ d.k ∧
  0 ≤ x.c ∧ x.c ≤ d.k+1 ∧ 0 ≤ x.a ∧ x.a ≤ d.k

def below (x y : Profile) : Prop :=
  x.z ≤ y.z ∧ x.z+x.b ≤ y.z+y.b ∧ x.z+x.b+x.c ≤ y.z+y.b+y.c ∧ size x ≤ size y

def E (d : Setting) : Profile := ⟨d.h,d.k-1-d.h,1,0⟩
def A (d : Setting) : Profile := ⟨0,1,d.p,d.k-d.p⟩
def X (d : Setting) : Profile := ⟨0,0,d.k,1⟩
def C (d : Setting) : Profile := ⟨0,d.k,0,0⟩
def D (d : Setting) : Profile := ⟨1,0,0,d.k⟩
def B (d : Setting) : Profile := ⟨0,0,d.k+1,0⟩

def good (d : Setting) (x : Profile) : Prop :=
  below x (E d) ∨ below x (A d) ∨ below x (X d)

def cost (d : Setting) (x : Profile) : ℤ :=
  d.L * size x + d.M * (x.z+x.b) + d.p * x.z + x.c

def cut (d : Setting) := d.k * (d.L + d.M)

theorem prices (d : Setting) : 0 < d.L ∧ 1 < d.M ∧ 0 < d.p ∧ d.p < d.M ∧
    d.M + d.p = d.k + 1 ∧ d.k*d.M < 2*d.L := by
  have h := d.hpos
  have p := d.ppos
  have k := d.pk
  have mid := d.mid
  have t : d.p < d.M := by
    nlinarith [mul_nonneg (show 0 ≤ d.h-1 by omega) (show 0 ≤ d.p by omega)]
  have s : d.k*d.M < 2*d.L := by linarith [d.low,d.spread]
  refine ⟨?_,by omega,by omega,t,?_,s⟩
  · have := mul_pos (show 0 < d.k by omega) (show 0 < d.M by omega)
    omega
  · linarith [d.hk_eq]

theorem candidates (d : Setting) : fits d (E d) ∧ fits d (A d) ∧ fits d (X d) ∧
    fits d (C d) ∧ fits d (D d) ∧ fits d (B d) := by
  have hk := d.hk
  have pk := d.pk
  have hh := d.hpos
  have hp := d.ppos
  simp only [fits,E,A,X,C,D,B]
  omega

theorem antichain (d : Setting) :
    ¬below (E d) (A d) ∧ ¬below (A d) (E d) ∧ ¬below (X d) (E d) ∧
    ¬below (E d) (X d) ∧ ¬below (A d) (X d) ∧ ¬below (X d) (A d) := by
  have h := d.hpos
  have k := d.pk
  simp only [below,size,E,A,X]
  omega

theorem verdicts (d : Setting) :
    good d (E d) ∧ good d (A d) ∧ good d (X d) ∧
    ¬good d (C d) ∧ ¬good d (D d) ∧ ¬good d (B d) := by
  have h := d.hpos
  have k := d.pk
  have p := d.ppos
  simp only [good,below,size,E,A,X,C,D,B]
  omega

private theorem smaller (d : Setting) {x y : Profile} (le : below x y) (ne : x ≠ y) :
    cost d x < cost d y := by
  obtain ⟨l,r,p,_,_,_⟩ := prices d
  obtain ⟨hz,hb,hc,ha⟩ := le
  have a := mul_le_mul_of_nonneg_left ha l.le
  have b := mul_le_mul_of_nonneg_left hb (show 0 ≤ d.M-1 by omega)
  have c := mul_le_mul_of_nonneg_left hz p.le
  have hh : x.z < y.z ∨ x.z+x.b < y.z+y.b ∨
      x.z+x.b+x.c < y.z+y.b+y.c ∨ size x < size y := by
    by_contra h
    apply ne
    cases x
    cases y
    simp only [size,Profile.mk.injEq] at hz hb hc ha h ⊢
    omega
  unfold cost
  rcases hh with t|t|t|t
  · have := mul_lt_mul_of_pos_left t p
    linarith
  · have := mul_lt_mul_of_pos_left t (show 0 < d.M-1 by omega)
    linarith
  · linarith
  · have := mul_lt_mul_of_pos_left t l
    linarith

theorem winningBound (d : Setting) {x : Profile} (h : good d x) :
    cost d x ≤ cut d ∧ (cost d x = cut d → x = E d ∨ x = A d) := by
  have hE : cost d (E d) = cut d := by
    simp only [E,cost,size,cut]
    linarith [d.mid]
  have hA : cost d (A d) = cut d := by
    simp only [A,cost,size,cut]
    linarith [d.low]
  have hX : cost d (X d) < cut d := by
    simp only [X,cost,size,cut]
    linarith [d.low,(prices d).2.2.2.2.1]
  rcases h with h|h|h
  · by_cases e : x = E d
    · subst x; exact ⟨hE.le,fun _ => Or.inl rfl⟩
    · have lt := (smaller d h e).trans_eq hE
      exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
  · by_cases e : x = A d
    · subst x; exact ⟨hA.le,fun _ => Or.inr rfl⟩
    · have lt := (smaller d h e).trans_eq hA
      exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩
  · by_cases e : x = X d
    · subst x; exact ⟨hX.le,fun eq => (hX.ne eq).elim⟩
    · have lt := (smaller d h e).trans hX
      exact ⟨lt.le,fun eq => (lt.ne eq).elim⟩

theorem losingBound (d : Setting) {x : Profile} (box : fits d x) (bad : ¬good d x) :
    cut d ≤ cost d x ∧ (cost d x = cut d → x = C d ∨ x = D d ∨ x = B d) := by
  obtain ⟨l,r,p,pm,eq,s⟩ := prices d
  have h := d.hpos
  have hk := d.hk
  have pk := d.pk
  have z0 : 0 ≤ x.z := box.1
  have b0 : 0 ≤ x.b := box.2.2.1
  have c0 : 0 ≤ x.c := box.2.2.2.2.1
  have z := mul_nonneg p.le z0
  have u := mul_nonneg (show 0 ≤ d.M by omega) (add_nonneg z0 b0)
  have tr : (size x = d.k ∧ x.z+x.b = d.k) ∨ size x = d.k+1 ∨ d.k+2 ≤ size x := by
    simp only [fits,good,below,size,E,A,X] at box bad ⊢
    omega
  have strict : cut d < cost d x →
      cut d ≤ cost d x ∧ (cost d x = cut d → x = C d ∨ x = D d ∨ x = B d) :=
    fun lt => ⟨lt.le,fun e => (lt.ne e.symm).elim⟩
  rcases tr with ⟨n,t⟩|n|n
  · have g : cost d x - cut d = d.p*x.z + x.c := by
      unfold cost cut
      rw [n,t]
      ring
    refine ⟨by omega,fun e => Or.inl ?_⟩
    have q := (mul_eq_zero.mp (show d.p*x.z = 0 by omega)).resolve_left p.ne'
    cases x
    simp only [C,Profile.mk.injEq,fits,size] at q box t n ⊢
    omega
  · have g : cost d x - cut d = d.M*((x.z+x.b)-1)+d.p*x.z+x.c-d.p := by
      unfold cost cut
      rw [n]
      linarith [d.low]
    by_cases big : 2 ≤ x.z+x.b
    · apply strict
      have hM := mul_le_mul_of_nonneg_left (show 1 ≤ x.z+x.b-1 by omega)
        (show 0 ≤ d.M by omega)
      linarith
    have options : (x.z = 0 ∧ x.b = 0 ∧ x.c = d.k+1) ∨
        (x.z = 0 ∧ x.b = 1 ∧ d.p < x.c) ∨ (x.z = 1 ∧ x.b = 0) := by
      simp only [good, below, size, E,A,X,fits] at bad box
      unfold size at n
      omega
    rcases options with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b⟩
    · rw [a,b,c] at g
      have eqc : cost d x = cut d := by linarith
      refine ⟨eqc.ge,fun _ => Or.inr (Or.inr ?_)⟩
      cases x
      simp only [B,Profile.mk.injEq,size] at n a b c ⊢
      omega
    · rw [a,b] at g
      apply strict
      linarith
    · rw [a,b] at g
      refine ⟨by linarith,fun e => Or.inr (Or.inl ?_)⟩
      have cx : x.c = 0 := by linarith
      cases x
      simp only [D,Profile.mk.injEq,size] at n a b cx ⊢
      omega
  · apply strict
    have := mul_le_mul_of_nonneg_left n l.le
    unfold cost cut
    linarith

end TwoRows

#print axioms TwoRows.parameters
#print axioms TwoRows.prices
#print axioms TwoRows.candidates
#print axioms TwoRows.antichain
#print axioms TwoRows.verdicts
#print axioms TwoRows.winningBound
#print axioms TwoRows.losingBound
