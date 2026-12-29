import BobFacts

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]

theorem bob_step (s : Scores) (π : V → I) (x : V → Option C)
    (pf : PaintFacts π x) (pr : Projection π x) (rf : RuleFacts π x)
    (ok : ¬Blocked π x) : BobStep s π x := by
  suffices step : ∀ v c, Legal π x v c →
      (Short s π (paint x v c) false → Short s π x true) ∧
      (∀ prev, Prescribed π x prev v c → Short s π x true →
        Short s π (paint x v c) false) from
    ⟨fun v c h => (step v c h).1, fun prev v c h => (step v c h.1).2 prev h⟩
  intro v c legal
  simp only [Short, need, Bool.false_eq_true, ↓reduceIte]
  by_cases opened : Opened π x (π v)
  · obtain ⟨same, count⟩ := pr.pool_move v c legal opened
    rw [same, count]
    by_cases empty : sizes π x = 0
    · simp [empty, s.a_nil, s.b_nil]
    have available : (unused x).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero (fun hz => ok (rf.stuck.mpr ⟨empty, hz⟩)))
    constructor
    · have bound := s.b_pool _ (poolSites π (paint x v c)).card pr.good empty
      by_cases fresh : c ∈ unused x
      · rw [pf.fresh v c legal fresh]
        omega
      · rw [pf.reuse v c legal fresh]
        omega
    · intro prev prescribed
      rw [pf.fresh v c legal (prescribed.2.2 available), pool_rule s _ _ pr.good empty]
      omega
  · obtain ⟨parts, count⟩ := pr.opening v c legal opened
    have good := pr.good
    rw [parts] at good
    have pos : 0 < (fibre π (π v)).card := good _ (Multiset.mem_cons_self _ _)
    have rest : Good (sizes π (paint x v c)) :=
      fun r hr => good r (Multiset.mem_cons.mpr (Or.inr hr))
    rw [parts, Multiset.card_cons, count, pf.fresh v c legal (pf.new_move v c legal opened)]
    constructor
    · have bound := s.b_open _ _ (poolSites π x).card pos rest
      omega
    · intro prev prescribed
      obtain ⟨zero, choice⟩ := rf.follows prev v prescribed.2.1 opened
      rw [zero, Nat.zero_add, right_size s pos rest (choice _ parts)]
      omega

end BobGame
