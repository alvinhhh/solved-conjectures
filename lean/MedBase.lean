import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Interval

noncomputable section
namespace Med
abbrev E := ℝ × ℝ
def Z (u : E) := ∃ a b : ℤ, u = ((a:ℝ),(b:ℝ))
def EvenPt (u : E) := ∃ a b : ℤ, u = (2*(a:ℝ),2*(b:ℝ))
def D (u v : E) := u.1 * v.2 - u.2 * v.1
def area (u v w : E) := D v w + D w u + D u v
def Bal (u v w : E) := ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 < a+b+c ∧
    a • u + b • v + c • w = 0
lemma Bal.rot {u v w : E} (h : Bal u v w) : Bal v w u := by
  obtain ⟨a,b,c,A,B,C,H,e⟩ := h
  exact ⟨b,c,a,B,C,A,by linarith,by rw [← e]; module⟩
lemma Bal.swap {u v w : E} (h : Bal u v w) : Bal v u w := by
  obtain ⟨a,b,c,A,B,C,H,e⟩ := h
  exact ⟨b,a,c,B,A,C,by linarith,by rw [← e]; module⟩

lemma combo {P : Set E} (cv : Convex ℝ P) {u v w : E}
    (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P) {a b c : ℝ}
    (A : 0 ≤ a) (B : 0 ≤ b) (C : 0 ≤ c) (H : a+b+c=1) :
    a • u + b • v + c • w ∈ P := by
  by_cases h : a+b=0
  · rw [show a=0 by linarith,show b=0 by linarith,show c=1 by linarith]
    simpa using hw
  have ab : 0 < a+b := lt_of_le_of_ne (add_nonneg A B) (Ne.symm h)
  have t := cv hu hv (div_nonneg A ab.le) (div_nonneg B ab.le)
    (show a/(a+b)+b/(a+b)=1 by rw [← add_div,div_self h])
  have k := cv t hw ab.le C H
  rwa [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h,mul_div_cancel₀ _ h] at k

lemma pair {P : Set E} (cv : Convex ℝ P) (hz : (0:E) ∈ P) {u v : E}
    (hu : u ∈ P) (hv : v ∈ P) {a b : ℝ} (A : 0 ≤ a) (B : 0 ≤ b)
    (H : a+b ≤ 1) : a • u + b • v ∈ P := by
  simpa using combo cv hu hv hz A B (sub_nonneg.mpr H) (by ring)

structure Site where
  P : Set E
  C : Set E
  cv : Convex ℝ P
  hz : (0:E) ∈ P
  lat : ∀ {x}, x ∈ C → Z x
  neg : ∀ {x}, x ∈ C → -x ∈ C
  tri : ∀ {x y z}, x ∈ C → y ∈ C → z ∈ C → x+y+z ∈ C
  sub : (0:E) ∈ C → ∀ {x y : E} (m : ℤ), x ∈ C → y ∈ C → x - (m:ℝ) • y ∈ C
  no : ∀ {x}, x ∈ C → x ∈ P → -x ∈ P → x = 0

variable {s : Site} {u v w : E}
def Good (s : Site) (x : E) := x ∈ s.C ∧ x ∈ s.P ∧ x ≠ 0
structure Tri (s : Site) (u v w : E) : Prop where
  U : Good s u
  V : Good s v
  W : Good s w
  bal : Bal u v w
lemma Tri.rot (h : Tri s u v w) : Tri s v w u := ⟨h.V,h.W,h.U,h.bal.rot⟩
lemma Tri.swap (h : Tri s u v w) : Tri s v u w := ⟨h.V,h.U,h.W,h.bal.swap⟩
lemma Good.opp (hu : Good s u) (hv : Good s v) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : a • u + b • v = 0) : False := by
  have aux : ∀ {x y : E} {i j : ℝ}, Good s x → Good s y → 0 < i → i ≤ j →
      i • x + j • y = 0 → False := by
    intro x y i j hx hy hi hij heq
    have hj : 0 < j := by linarith
    have hh : -y = (i/j) • x := by
      apply smul_right_injective E hj.ne'
      dsimp only
      rw [smul_neg, smul_smul, mul_div_cancel₀ _ hj.ne']
      exact (eq_neg_of_add_eq_zero_left heq).symm
    apply hy.2.2 (s.no hy.1 hy.2.1 ?_)
    rw [hh]
    simpa using pair s.cv s.hz hx.2.1 s.hz (div_nonneg hi.le hj.le) (le_refl (0:ℝ))
      (by rw [add_zero]; exact (div_le_one hj).mpr hij)
  rcases le_total a b with h|h
  · exact aux hu hv ha h he
  · exact aux hv hu hb h (by rw [add_comm,he])

lemma small (hu : Good s u) (hv : Good s v) (hw : Good s w) {a b c : ℝ}
    (_A : 0 ≤ a) (B : 0 ≤ b) (C : 0 ≤ c) (H : 0 < a+b+c)
    (e : a • u + b • v + c • w = 0) : a < b+c := by
  by_contra! h
  have ha : 0 < a := by linarith
  apply hu.2.2 (s.no hu.1 hu.2.1 ?_)
  have hh : -u = (b/a) • v + (c/a) • w := by
    apply smul_right_injective E ha.ne'
    dsimp only
    rw [smul_neg, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne']
    exact neg_eq_of_add_eq_zero_left (by rw [← e]; module)
  rw [hh]
  exact pair s.cv s.hz hv.2.1 hw.2.1 (div_nonneg B ha.le) (div_nonneg C ha.le)
    (by rw [← add_div]; exact (div_le_one ha).mpr h)

lemma Tri.weights (h : Tri s u v w) : ∃ a b c : ℝ, 0<a ∧ 0<b ∧ 0<c ∧
    a+b+c=1 ∧ a<1/2 ∧ b<1/2 ∧ c<1/2 ∧ a • u + b • v + c • w = 0 := by
  obtain ⟨a,b,c,A,B,C,H,e⟩ := h.bal
  have ha := small h.U h.V h.W A B C H e
  have hb := small h.V h.W h.U B C A (by linarith) (by rw [← e]; module)
  have hc := small h.W h.U h.V C A B (by linarith) (by rw [← e]; module)
  refine ⟨a/(a+b+c),b/(a+b+c),c/(a+b+c),div_pos (by linarith) H,
    div_pos (by linarith) H,div_pos (by linarith) H,?_,?_,?_,?_,?_⟩
  · rw [← add_div,← add_div,div_self H.ne']
  · rw [div_lt_iff₀ H]; linarith
  · rw [div_lt_iff₀ H]; linarith
  · rw [div_lt_iff₀ H]; linarith
  · apply smul_right_injective E H.ne'
    dsimp only
    rw [smul_zero,smul_add,smul_add,smul_smul,smul_smul,smul_smul,
      mul_div_cancel₀ _ H.ne',mul_div_cancel₀ _ H.ne',mul_div_cancel₀ _ H.ne',e]
end Med
