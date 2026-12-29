import BobFacts

set_option autoImplicit false
set_option warningAsError true
namespace BobGame
open scoped Classical

variable {V I C : Type} [Fintype V] [Fintype I] [Fintype C]

theorem alice_step (s : Scores) (π : V → I) (x : V → Option C)
    (pf : PaintFacts π x) (pr : Projection π x) (rf : RuleFacts π x)
    (ok : ¬Blocked π x) (live : (blanks x).Nonempty) : AliceStep s π x := by
  change (unused x).card < (sizes π x).card + s.A (sizes π x) (poolSites π x).card ↔
    ∀ v c, Legal π x v c → (unused (paint x v c)).card <
      (sizes π (paint x v c)).card +
        s.B (sizes π (paint x v c)) (poolSites π (paint x v c)).card
  constructor
  · intro short v c legal
    by_cases opened : Opened π x (π v)
    · obtain ⟨same, pool⟩ := pr.pool_move v c legal opened
      rw [same]
      rw [pool] at short
      have bound := s.a_pool _ (poolSites π (paint x v c)).card pr.good
      by_cases fresh : c ∈ unused x
      · rw [pf.fresh v c legal fresh] at short
        omega
      · rw [pf.reuse v c legal fresh] at short
        omega
    · obtain ⟨parts, pool⟩ := pr.opening v c legal opened
      have good := pr.good
      rw [parts] at good
      have pos := good _ (Multiset.mem_cons_self _ _)
      have rest : Good (sizes π (paint x v c)) :=
        fun r hr => good r (Multiset.mem_cons_of_mem hr)
      have bound := s.a_open _ _ (poolSites π x).card pos rest
      rw [parts, Multiset.card_cons, pf.fresh v c legal (pf.new_move v c legal opened)] at short
      rw [pool]
      omega
  · intro allShort
    by_cases empty : sizes π x = 0
    · obtain ⟨v, c, legal, _⟩ := rf.exists_move none ok live
      have short := allShort v c legal
      by_cases opened : Opened π x (π v)
      · rw [(pr.pool_move v c legal opened).1, empty, Multiset.card_zero, s.b_nil] at short
        omega
      · have parts := (pr.opening v c legal opened).1
        rw [empty] at parts
        exact False.elim (Multiset.cons_ne_zero parts.symm)
    rcases s.a_best _ (poolSites π x).card pr.good empty with
      ⟨q, count, best⟩ | ⟨r, U, parts, best⟩
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (poolSites π x).card by omega)
      obtain ⟨c, legal, old⟩ := pf.local_move v hv
      obtain ⟨same, pool⟩ := pr.pool_move v c legal (Finset.mem_filter.mp hv).2
      have short := allShort v c legal
      rw [same, Nat.succ.inj (pool.symm.trans count)] at short
      rw [best, pf.reuse v c legal old]
      exact short
    · obtain ⟨v, blank, closed, size⟩ := pr.liftPart r U parts
      have avail : 0 < (unused x).card :=
        Nat.pos_of_ne_zero (fun h => ok (rf.stuck.mpr ⟨empty, h⟩))
      obtain ⟨c, fresh⟩ := Finset.card_pos.mp avail
      have legal := pf.legal v c blank fresh
      obtain ⟨next, pool⟩ := pr.opening v c legal closed
      rw [size, parts] at next
      have same : sizes π (paint x v c) = U := (Multiset.cons_inj_right r).mp next.symm
      have short := allShort v c legal
      rw [same, pool, size] at short
      rw [best, parts, Multiset.card_cons, pf.fresh v c legal fresh]
      omega

end BobGame
