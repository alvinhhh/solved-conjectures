import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite second-moment bound. Translation of one coordinate can fix
any one other coordinate. No joint independence of a whole window is used. -/
noncomputable section
namespace BinomialRows.Stream
open Finset
variable {I Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [AddCommGroup Γ] [DecidableEq Γ]

def Mobile (f : Ω → Γ) (g : Ω → ℤ) : Prop :=
  ∀ a : Γ, ∃ e : Equiv.Perm Ω, ∀ x, f (e x) = f x + a ∧ g (e x) = g x

def PairMoves (u : I → Ω → Γ) : Prop :=
  (∀ i a, ∃ e : Equiv.Perm Ω, ∀ x, u i (e x) = u i x + a) ∧
  ∀ i j, i ≠ j → ∀ a, ∃ e : Equiv.Perm Ω, ∀ x,
    u i (e x) = u i x + a ∧ u j (e x) = u j x

def score (S : Finset Γ) (x : Γ) : ℤ :=
  (if x ∈ S then (Fintype.card Γ : ℤ) else 0) - S.card

variable (S : Finset Γ)

omit [AddCommGroup Γ] in
theorem score_sum : ∑ x, score S x = 0 := by
  unfold score
  rw [sum_sub_distrib,← sum_filter]
  simp [mul_comm]

theorem orthogonal {f : Ω → Γ} {g : Ω → ℤ} (h : Mobile f g) :
    ∑ x, score S (f x) * g x = 0 := by
  have eq (a : Γ) : ∑ x, score S (f x) * g x = ∑ x, score S (f x + a) * g x := by
    obtain ⟨e,he⟩ := h a
    rw [← Equiv.sum_comp e (fun x => score S (f x) * g x)]
    exact sum_congr rfl fun x _ => by rw [(he x).1,(he x).2]
  have zero : (Fintype.card Γ : ℤ) * ∑ x, score S (f x) * g x = 0 := by
    rw [← nsmul_eq_mul,← card_univ,← sum_const,sum_congr rfl (fun a _ => eq a),sum_comm]
    apply sum_eq_zero
    intro x _
    rw [← sum_mul,show ∑ a, score S (f x + a) = 0 from
      (Equiv.sum_comp (Equiv.addLeft (f x)) (score S)).trans (score_sum S)]
    simp
  exact (mul_eq_zero.mp zero).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

variable {u : I → Ω → Γ}

theorem PairMoves.diagonal (h : PairMoves u) (i : I) :
    ∑ x, score S (u i x) * score S (u i x) =
      (Fintype.card Ω : ℤ) * (S.card * ((Fintype.card Γ : ℤ) - S.card)) := by
  have mob : Mobile (u i) (fun _ => 1) := by
    intro a
    obtain ⟨e,he⟩ := h.1 i a
    exact ⟨e,fun x => ⟨he x,rfl⟩⟩
  have hzero := orthogonal S mob
  simp only [mul_one] at hzero
  have e (x : Ω) : score S (u i x) * score S (u i x) =
      ((Fintype.card Γ : ℤ) - 2*S.card) * score S (u i x) +
        S.card * ((Fintype.card Γ : ℤ) - S.card) := by
    unfold score
    split <;> ring
  rw [sum_congr rfl (fun x _ => e x),sum_add_distrib,← mul_sum,hzero]
  simp

theorem PairMoves.cross (h : PairMoves u) (i j : I) (hne : i ≠ j) :
    ∑ x, score S (u i x) * score S (u j x) = 0 := by
  apply orthogonal
  intro a
  obtain ⟨e,he⟩ := h.2 i j hne a
  exact ⟨e,fun x => ⟨(he x).1,congrArg (score S) (he x).2⟩⟩

variable [Fintype I]

theorem PairMoves.variance (h : PairMoves u) :
    ∑ x, (∑ i, score S (u i x))^2 =
      (Fintype.card I : ℤ) * (Fintype.card Ω * (S.card * ((Fintype.card Γ : ℤ)-S.card))) := by
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  suffices aux : ∀ i, ∑ x, ∑ j, score S (u i x) * score S (u j x) =
      (Fintype.card Ω : ℤ) * (S.card * ((Fintype.card Γ : ℤ) - S.card)) by
    simp only [aux,sum_const,card_univ,nsmul_eq_mul]
  intro i
  rw [sum_comm, sum_eq_single i]
  · exact h.diagonal S i
  · exact fun j _ hj => h.cross S i j hj.symm
  · simp

theorem PairMoves.missed (h : PairMoves u) (hs : 0 < Fintype.card I * S.card) :
    (univ.filter fun x => ∀ i, u i x ∉ S).card * (Fintype.card I * S.card) ≤
      Fintype.card Ω * Fintype.card Γ := by
  classical
  let M := univ.filter fun x => ∀ i, u i x ∉ S
  let X := fun x => (∑ i, score S (u i x))^2
  have hm : ∑ x ∈ M, X x = (M.card : ℤ) * (Fintype.card I * (S.card : ℤ))^2 := by
    have eq : ∀ x ∈ M, X x = (Fintype.card I * (S.card : ℤ))^2 := by
      intro x hx
      have en := (mem_filter.mp hx).2
      simp [X,score,en]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  have le : ∑ x ∈ M, X x ≤ ∑ x, X x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => sq_nonneg _)
  rw [hm, show ∑ x, X x = _ from h.variance S] at le
  have hp : (0 : ℤ) < Fintype.card I * (S.card : ℤ) := by exact_mod_cast hs
  suffices f : (M.card : ℤ) * (Fintype.card I * (S.card : ℤ)) ≤
      (Fintype.card Ω : ℤ) * Fintype.card Γ by exact_mod_cast f
  apply le_of_mul_le_mul_right _ hp
  have hnon := mul_nonneg (mul_nonneg hp.le (Int.natCast_nonneg (Fintype.card Ω)))
    (Int.natCast_nonneg S.card)
  nlinarith only [le,hnon]

end BinomialRows.Stream

#print axioms BinomialRows.Stream.Mobile
#print axioms BinomialRows.Stream.PairMoves
#print axioms BinomialRows.Stream.score
#print axioms BinomialRows.Stream.score_sum
#print axioms BinomialRows.Stream.orthogonal
#print axioms BinomialRows.Stream.PairMoves.diagonal
#print axioms BinomialRows.Stream.PairMoves.cross
#print axioms BinomialRows.Stream.PairMoves.variance
#print axioms BinomialRows.Stream.PairMoves.missed
