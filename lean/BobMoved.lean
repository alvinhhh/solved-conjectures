import BobValues

set_option autoImplicit false
set_option warningAsError true

namespace BobGame

theorem moved (s : Scores) (exh : Exhaust s) (res : Resume s) {n : ℕ}
    (ih : LargestBelow s n) (a b f g : ℕ) (X Y : List ℕ) (V : Parts)
    (ha : 3 ≤ a) (good : Good (((X : Parts)+(Y : Parts))+V))
    (bound : Bounded a ((Y : Parts)+V)) (small : ((Y : Parts)+V).card < n)
    (bal : ((b-1 : ℕ) : ℤ)+(delta X f).sum = -1)
    (bak : ((a-1 : ℕ) : ℤ)+(delta Y g).sum = ((b-1 : ℕ) : ℤ)) :
    s.A (a ::ₘ (((X : Parts)+(Y : Parts))+V)) (b-1) ≤
      X.length + Y.length + (f+g) - 1 + s.A V (b-1) := by
  have pos : 0 < X.length + f := by
    by_contra h
    have hx : X = [] := List.length_eq_zero_iff.mp (by omega)
    have hf : f = 0 := by omega
    rw [hx, hf] at bal
    change ((b-1 : ℕ) : ℤ) + 0 = -1 at bal
    omega
  rw [add_assoc] at good
  have tailGood : Good ((Y : Parts) + V) :=
    fun r hr => good r (Multiset.mem_add.mpr (.inr hr))
  have first := exh X f (b-1) (a ::ₘ ((Y : Parts) + V)) (by
    rw [Multiset.add_cons]
    intro r hr
    rcases Multiset.mem_cons.mp hr with rfl | h
    · omega
    · exact good r h) Multiset.cons_ne_zero bal
  rw [Multiset.add_cons, ← add_assoc (X : Parts), ih a _ ha tailGood bound small] at first
  have second := res Y g (a-1) (b-1) V tailGood bak
  omega

end BobGame
