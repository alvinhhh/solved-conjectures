import SlowBoard
import SlowFlip
import SlowExchange
import SlowRectangle

/-! The hereditary characterization and the three product and board questions. -/
namespace Slow
open Finset SimpleGraph

/-- The one-round recurrence, stated as a bound against every mark. -/
theorem recurrence {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (b : ℕ) :
    cost G S ≤ b ↔
      ∀ M : Finset V, M ⊆ S → M.Nonempty →
        ∃ I : Finset V, I ⊆ M ∧ I.Nonempty ∧ Free G I ∧
          M.card + cost G (S \ I) ≤ b := by
  constructor
  · intro h M hm hp
    have hw := attained G S
    rw [Budget] at hw
    obtain ⟨I,c,hi,hi',hf,hc,hw'⟩ := hw M hm hp
    have hs := card_sdiff_add_card_eq_card (hi.trans hm)
    have hpos := hi'.card_pos
    have hv : cost G (S \ I) ≤ c := Nat.sInf_le (hw' (by omega))
    exact ⟨I,hi,hi',hf,by omega⟩
  · intro h
    suffices hb : Budget G S b from Nat.sInf_le hb
    rw [Budget]
    intro M hm hp
    obtain ⟨I,hi,hi',hf,hc⟩ := h M hm hp
    exact ⟨I,_,hi,hi',hf,hc,fun _ => attained G (S \ I)⟩

theorem claw_free_value {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hc : ClawFree G) (S : Finset V) :
    cost G S = chromatic G S :=
  (equality G (exchange G (flip G hc)) S).1

theorem hereditary {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (∀ S : Finset V, cost G S = chromatic G S) ↔ ClawFree G := by
  refine ⟨fun he => ?_, claw_free_value G⟩
  by_contra hc
  obtain ⟨S, -, hsum, hcost⟩ := obstruction G hc
  rw [he] at hcost
  omega

/-- Every subset of the board works, including all Ferrers diagrams. -/
theorem any_board {m n : ℕ} (S : Finset (Fin m × Fin n)) :
    cost (board m n) S = chromatic (board m n) S :=
  claw_free_value _ (board_free m n) S

theorem conjecture_3_12 {m : ℕ} (n : ℕ) (width : Fin m → ℕ) :
    cost (board m n) (squares n width) = chromatic (board m n) (squares n width) :=
  any_board _

theorem conjecture_3_10 {m n : ℕ} (hmn : m ≤ n) :
    cost (board m n) univ = chromatic (board m n) univ ∧
      chromatic (board m n) univ = m * (n+1).choose 2 :=
  ⟨any_board _, rectangle hmn _
    (fun _ _ h he => board_adj.mpr ⟨he, Or.inl h⟩) (fun _ _ h => (board_adj.mp h).2)⟩

/-- Only the complete board needs to be claw-free in the upper bound. -/
theorem conjecture_3_11 {m n : ℕ} (hmn : m ≤ n) (H : SimpleGraph (Fin m)) :
    let G := H □ (⊤ : SimpleGraph (Fin n))
    cost G univ = chromatic G univ ∧ chromatic G univ = m * (n+1).choose 2 := by
  let G := H □ (⊤ : SimpleGraph (Fin n))
  have hsub : G ≤ board m n := by
    intro x y h
    refine board_adj.mpr ⟨h.ne, ?_⟩
    rcases boxProd_adj.mp h with ⟨_, he⟩ | ⟨_, he⟩
    · exact Or.inr he
    · exact Or.inl he
  have hsum : chromatic G univ = m * (n+1).choose 2 := by
    apply rectangle hmn
    · intro x y he hne
      exact boxProd_adj.mpr (Or.inr ⟨fun h => hne (Prod.ext he h), he⟩)
    · exact fun _ _ h => (board_adj.mp (hsub h)).2
  have hcost := cost_mono hsub univ
  obtain ⟨h1,h2⟩ := conjecture_3_10 hmn
  rw [h1, h2, ← hsum] at hcost
  exact ⟨le_antisymm hcost (budget_lower G _ _ (attained G univ)), hsum⟩

end Slow

#print axioms Slow.recurrence
#print axioms Slow.claw_free_value
#print axioms Slow.hereditary
#print axioms Slow.any_board
#print axioms Slow.conjecture_3_12
#print axioms Slow.conjecture_3_10
#print axioms Slow.conjecture_3_11
