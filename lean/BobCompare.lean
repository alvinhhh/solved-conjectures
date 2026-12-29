import BobEven
import BobSplit
import BobReplace
import BobMoved
import BobRush
import BobPlay
import BobPrefix
import BobPool
import BobEnd
import BobMinimax

set_option autoImplicit false
set_option warningAsError true
namespace BobGame

/-- Compare two opening choices at an empty pool. The induction
hypothesis is only invoked after at least one more part has gone. -/
theorem compare_opening (s : Scores) (n a b : ℕ) (W : Parts)
    (ih : LargestBelow s n) (small : W.card < n) (ha : 3 ≤ a)
    (hb : 0 < b) (ba : b ≤ a) (good : Good W) (bound : Bounded a W) :
    s.A (a ::ₘ W) (b-1) ≤ s.A (b ::ₘ W) (a-1) := by
  have pool := pool_rule s
  have rush := rush_rule s
  have pref := extract_prefix s pool
  obtain ⟨exh, res⟩ := play_schedule s pool rush
  have gb : Good (b ::ₘ W) := by
    intro r hr
    rcases Multiset.mem_cons.mp hr with rfl | h
    · exact hb
    · exact good _ h
  rcases pref _ (a-1) gb with fast | ⟨Q, e, R, eq, ne, bal, val⟩
  · have best := rush (a ::ₘ W) (b-1) (by
      intro r hr
      rcases Multiset.mem_cons.mp hr with rfl | h
      · omega
      · exact good _ h)
    rw [Multiset.card_cons] at best fast
    exact best.trans fast
  rw [val]
  rw [eq] at gb
  by_cases used : b ∈ Q
  · have comp := replace_part s exh a b e Q R (by omega) hb used gb ne bal
    rw [Multiset.coe_eq_coe.mpr (List.perm_cons_erase used), ← Multiset.cons_coe,
      Multiset.cons_add, Multiset.cons_inj_right] at eq
    rw [eq]
    exact comp
  have left : b ∈ R := by
    have mem : b ∈ (Q : Parts) + R := eq ▸ Multiset.mem_cons_self b W
    exact (Multiset.mem_add.mp mem).resolve_left (by simpa using used)
  let V := R.erase b
  have er : R = b ::ₘ V := (Multiset.cons_erase left).symm
  rw [er, Multiset.add_cons, Multiset.cons_inj_right] at eq
  rw [er]
  subst W
  have tail : Good V := fun r h => good r (Multiset.mem_add.mpr (.inr h))
  have low := s.b_open b V 0 hb tail
  rw [zero_add] at low
  refine le_trans ?_ (Nat.add_le_add_left low _)
  have gq : Good (Q : Parts) := fun r h => good r (Multiset.mem_add.mpr (.inl h))
  rcases split_prefix a b e Q ha hb ba gq bal with ⟨X,Y,f,g,part,cost,hx,hy⟩ |
      ⟨large,ev,j,hj,tot⟩
  · have len := congrArg Multiset.card part
    rw [Multiset.card_add] at len
    change Q.length = X.length + Y.length at len
    rw [part] at good bound small
    rw [part, len, cost]
    exact moved s exh res ih a b f g X Y V ha good (by
      rw [add_assoc] at bound
      exact fun r hr => bound r (Multiset.mem_add.mpr (.inr hr))) (by
      rw [add_assoc, Multiset.card_add] at small
      omega) hx hy
  · have dv : Bounded a V := fun r h => bound r (Multiset.mem_add.mpr (.inr h))
    rw [Multiset.card_add] at small
    have extra := even_extra s pool rush pref exh ih a (b-1) V large ev tail dv (by omega)
    have again := res Q j (b-1) (b-1) (a ::ₘ V) (by
      rw [Multiset.add_cons]
      intro r hr
      rcases Multiset.mem_cons.mp hr with rfl | h
      · omega
      · exact good _ h) (by rw [hj, add_zero])
    rw [Multiset.add_cons] at again
    omega

/-- With no pool, open a largest part of size at least three,
or a smallest part if only ones and twos remain. -/
def RightSize (a : ℕ) (U : Parts) : Prop :=
  (3 ≤ a ∧ Bounded a U) ∨ (Bounded 2 (a ::ₘ U) ∧ ∀ b ∈ U, a ≤ b)

theorem right_size (s : Scores) {a : ℕ} {U : Parts} (ha : 0 < a)
    (hu : Good U) (choice : RightSize a U) :
    s.B (a ::ₘ U) 0 = s.A U (a-1) := by
  rcases choice with ⟨large, bd⟩ | ⟨bd, least⟩
  · exact largest_rule s (compare_opening s) a U large hu bd
  · exact end_rule s (pool_rule s) a U ha hu bd least

end BobGame
