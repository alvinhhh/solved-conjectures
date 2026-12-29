import BobValues

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

private theorem spend_odd_pool (s : Scores) (pool : Pool s) (R : Parts)
    (good : Good R) (ne : R ≠ 0) (k : ℕ) :
    s.A R (2*k+1) ≤ s.B R 0 + k := by
  induction k with
  | zero => simpa using s.a_pool R 0 good
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega]
    have h := s.a_pool R (2*k+1+1) good
    rw [pool R (2*k+1) good ne] at h
    omega

theorem even_extra (s : Scores) (pool : Pool s) (rush : Rush s) (pref : Prefix s)
    (exh : Exhaust s) {n : ℕ} (ih : LargestBelow s n) (a p : ℕ) (V : Parts)
    (ha : 4 ≤ a) (ae : a % 2 = 0) (good : Good V) (bound : Bounded a V)
    (small : V.card < n) : s.A (a ::ₘ V) p ≤ s.A V p + (a-2)/2 := by
  have goodA : Good (a ::ₘ V) := by
    intro r hr
    rcases Multiset.mem_cons.mp hr with rfl | h
    · omega
    · exact good r h
  rcases pref V p good with fast | ⟨Q, e, R, rfl, ne, hd, score⟩
  · have h := rush _ p goodA
    rw [Multiset.card_cons] at h
    omega
  · have goodR : Good R := fun r hr => good r (Multiset.mem_add.mpr (.inr hr))
    have boundR : Bounded a R := fun r hr => bound r (Multiset.mem_add.mpr (.inr hr))
    rw [Multiset.card_add] at small
    have largest := ih a R (by omega) goodR boundR (by omega)
    have spend := spend_odd_pool s pool R goodR ne ((a-2)/2)
    rw [show 2*((a-2)/2)+1 = a-1 by omega] at spend
    have replay := exh Q e p (a ::ₘ R) (by rw [Multiset.add_cons]; exact goodA)
      Multiset.cons_ne_zero hd
    rw [Multiset.add_cons, largest] at replay
    omega


end BobGame
