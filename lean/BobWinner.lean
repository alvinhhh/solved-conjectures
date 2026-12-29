import BobFacts

set_option autoImplicit false
set_option warningAsError true
namespace BobGame
open scoped Classical

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]

/-- Any proper board without blanks is a win for Alice. -/
theorem complete_cost (s : Scores) (π : V → I) (x : V → Option C)
    (pr : Projection π x) (done : (blanks x).card = 0) (bob : Bool) :
    ¬Blocked π x ∧ ¬Short s π x bob := by
  have filled : ∀ v, x v ≠ none := by
    intro v h
    have mem : v ∈ blanks x := by simp [blanks, h]
    have := Finset.card_pos.mpr ⟨v, mem⟩
    omega
  have noParts : sizes π x = 0 := by
    by_contra un
    rcases s.a_best _ 0 pr.good un with ⟨q,hq,-⟩ | ⟨r,U,eq,-⟩
    · omega
    obtain ⟨v, hv, -⟩ := pr.liftPart r U eq
    exact filled v hv
  constructor
  · rintro ⟨v,hv,-⟩
    exact filled v hv
  · simp [Short, need, noParts, s.a_nil, s.b_nil]

/-- The two Boolean flags select the player to move and whether Bob
has to cover all ties under the policy. The same test works for both
versions of the game, including at arbitrary proper intermediate boards. -/
theorem palette_test (s : Scores) (π : V → I)
    (facts : ∀ x : V → Option C, Proper π x →
      PaintFacts π x ∧ Projection π x ∧ RuleFacts π x ∧
      (¬Blocked π x → (blanks x).Nonempty → AliceStep s π x) ∧
      (¬Blocked π x → BobStep s π x))
    (policy : Bool) (n : ℕ) (bob : Bool) (prev : Option I)
    (x : V → Option C) (hx : Proper π x) (hn : (blanks x).card = n) :
    Win π policy n bob prev x ↔ Short s π x bob := by
  induction n generalizing x prev bob with
  | zero =>
    have done := complete_cost s π x (facts x hx).2.1 hn bob
    rw [Win]
    exact iff_of_false done.1 done.2
  | succ n ih =>
    obtain ⟨pf,pr,rf,alice,reply⟩ := facts x hx
    have live : (blanks x).Nonempty := Finset.card_pos.mp (by omega)
    rw [Win]
    by_cases stop : Blocked π x
    · obtain ⟨unfinished,noFree⟩ := rf.stuck.mp stop
      have pos := Multiset.card_pos.mpr unfinished
      exact iff_of_true (.inl stop) (by unfold Short need; omega)
    rw [or_iff_right stop, and_iff_right live]
    have nextWin (v : V) (c : C) (legal : Legal π x v c) (b : Bool) (last : Option I) :
        Win π policy n b last (paint x v c) ↔ Short s π (paint x v c) b :=
      ih b last _ (pf.proper v c legal) (by have := pf.count v c legal; omega)
    cases bob with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have turn := alice stop live
      unfold AliceStep at turn
      rw [turn]
      exact forall_congr' fun v => forall_congr' fun c =>
        forall_congr' fun h => nextWin v c h true (some (π v))
    | true =>
      simp only [ite_true]
      obtain ⟨direct, forced⟩ := reply stop
      obtain ⟨w,d,prescribed⟩ := rf.exists_move prev stop live
      have achieves (v : V) (c : C) (move : Prescribed π x prev v c)
          (h : Short s π x true) : Win π policy n false none (paint x v c) :=
        (nextWin v c move.1 false none).mpr (forced prev v c move h)
      split
      · constructor
        · rintro ⟨-,all⟩
          exact direct w d prescribed.1
            ((nextWin w d prescribed.1 false none).mp (all w d prescribed))
        · exact fun h => ⟨⟨w,d,prescribed⟩,fun v c move => achieves v c move h⟩
      · constructor
        · rintro ⟨v,c,move,wins⟩
          exact direct v c move ((nextWin v c move false none).mp wins)
        · exact fun h => ⟨w,d,prescribed.1,achieves w d prescribed h⟩

end BobGame
