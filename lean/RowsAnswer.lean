import RowsRead
import RowsSignature
import Mathlib.Computability.DFA
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! Residuals of the lexicographically least representatives, with the
prefix and suffix budgets of Lejeune, Rigo and Rosenfeld, §6. -/
namespace TernaryRows

def residual (H t : ℕ) (w : Word) : Set Word :=
  {z | z.length ≤ H-t ∧ Least (w ++ z)}

noncomputable def rowCount (H t : ℕ) : ℕ :=
  (residual H t '' {w : Word | w.length ≤ t}).ncard

private theorem marked_eq {N H t : ℕ} (hh : 102*N ≤ H-t) {w v : Word}
    (he : residual H t w = residual H t v) : marked N w = marked N v := by
  funext e f
  apply propext
  by_cases hs : e ≤ 6*N ∧ f ≤ 96*N
  · have ht : (test f e).length ≤ H-t := by
      simp only [test, run, List.length_append, List.length_replicate]
      omega
    have mm : test f e ∈ residual H t w ↔ test f e ∈ residual H t v := by rw [he]
    simp only [residual, Set.mem_ofPred_eq, ht, true_and, least_iff] at mm
    simp only [marked, hs.1, hs.2, true_and]
    exact not_iff_not.mp mm
  · unfold marked
    tauto

private def probe {N : ℕ} (s : Fin 5 → Fin N) : Word :=
  start (24*N+8*(s 0).val) (2*N+2*(s 1).val+1) ((s 2).val+1)
    (3*N+(s 3).val+1) (2*((s 4).val+1))

private theorem box {N : ℕ} (hn : 3 ≤ N) (s : Fin 5 → Fin N) :
    Valid N (24*N+8*(s 0).val) (2*N+2*(s 1).val+1) ((s 2).val+1)
      (3*N+(s 3).val+1) (2*((s 4).val+1)) := by
  constructor <;> omega

theorem lower {H t N : ℕ} (hn : 3 ≤ N) (ht : 102*N ≤ t) (hh : 102*N ≤ H-t) :
    N^5 ≤ rowCount H t := by
  let f : (Fin 5 → Fin N) → Set Word := fun s => residual H t (probe s)
  have hinj : Function.Injective f := by
    intro i j he
    have hm : marked N (probe i) = marked N (probe j) := marked_eq hh he
    have hp := read_tests (box hn i)
    unfold probe at hm
    rw [hm] at hp
    obtain ⟨e0,e1,e2,e3,e4⟩ := identify (box hn i) (box hn j) hp (read_tests (box hn j))
    funext x
    apply Fin.ext
    fin_cases x
    · change (i 0).val = (j 0).val
      omega
    · change (i 1).val = (j 1).val
      omega
    · change (i 2).val = (j 2).val
      omega
    · change (i 3).val = (j 3).val
      omega
    · change (i 4).val = (j 4).val
      omega
  have hsub : Set.range f ⊆ residual H t '' {w : Word | w.length ≤ t} := by
    rintro _ ⟨s,rfl⟩
    refine ⟨probe s, ?_, rfl⟩
    change (probe s).length ≤ t
    simp [probe, start, front, run]
    omega
  have z := Set.ncard_le_ncard hsub ((List.finite_length_le Letter t).image (residual H t))
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at z
  exact z

theorem quintic (H t : ℕ) (h : 306 ≤ min t (H-t)) :
    (min t (H-t) / 102)^5 ≤ rowCount H t := by
  apply lower <;> omega

theorem states {H t : ℕ} (ht : t ≤ H) {σ : Type*} [Fintype σ] (M : DFA Letter σ)
    (hc : ∀ w : Word, w.length ≤ H → (w ∈ M.accepts ↔ Least w)) :
    rowCount H t ≤ Fintype.card σ := by
  let F : σ → Set Word := fun s => {z | z.length ≤ H-t ∧ M.evalFrom s z ∈ M.accept}
  have hsub : residual H t '' {w : Word | w.length ≤ t} ⊆ F '' Set.univ := by
    rintro _ ⟨w,hw,rfl⟩
    change w.length ≤ t at hw
    refine ⟨M.eval w, Set.mem_univ _, ?_⟩
    ext z
    change (_ ∧ _) ↔ (_ ∧ _)
    apply and_congr_right
    intro hz
    have hc' := hc (w ++ z) (by rw [List.length_append]; omega)
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hc'
    exact hc'
  unfold rowCount
  refine (Set.ncard_le_ncard hsub (Set.finite_univ.image F)).trans ?_
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
    (Set.ncard_image_le (f := F) (Set.finite_univ : (Set.univ : Set σ).Finite))

theorem state_lower {H : ℕ} (h : 612 ≤ H) {σ : Type*} [Fintype σ] (M : DFA Letter σ)
    (hc : ∀ w : Word, w.length ≤ H → (w ∈ M.accepts ↔ Least w)) :
    (H / 204)^5 ≤ Fintype.card σ := by
  exact (lower (by omega : 3 ≤ H/204) (by omega : 102*(H/204) ≤ H/2)
    (by omega : 102*(H/204) ≤ H-H/2)).trans (states (by omega) M hc)

end TernaryRows
