import RowsZone
import RowsSplit
import RowsLex
import RowsAttain
import RowsLimits

/-! The inversion budget forces both redistributions to be positive. -/
namespace TernaryRows

theorem necessary {a b q h D e : ℕ}
    (hh : 0 < h) (ha : h < a) (hb : 1 < b) (hd : 0 < D)
    (hr : Reject (sample a b q h D e)) :
    b ≤ 2*e+1 ∧ (b = 2*e+1 → D ≤ h) ∧
    (a ≤ D → a*b + D*min e (b+q) ≤ 3*a*min e (b+q) + h) := by
  obtain ⟨v,hs,he⟩ := hr
  obtain ⟨x,y,z,rfl,hx,hy,hz⟩ := split_sample hs
  obtain ⟨i,j,hi,hD,hj,he',h1,h2,h3,hp⟩ :=
    (zone_iff (by omega) ha.le hx hy hz).mp hs
  have hlex : Earlier (x ++ [C] ++ (y ++ [C] ++ z))
      (front a b q h ++ [C] ++ ([C] ++ test D e)) := by
    simpa only [sample,zones,List.append_assoc,List.cons_append,List.nil_append] using he
  have hc := lex_cost hh ha (by omega) hi h1.1 hx hlex
  have bound : b*i + D*j ≤ min i h + 3*i*j := by omega
  have hip : 0 < i := by
    by_contra hn
    have hei : i = 0 := by omega
    subst i
    have hej : j = 0 := by
      simp only [Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.zero_min] at bound
      exact Nat.eq_zero_of_not_pos fun hjp => Nat.not_lt_of_ge bound (Nat.mul_pos hd hjp)
    subst j
    simp only [Nat.sub_zero,Nat.mul_zero,Nat.add_zero] at h1 h2 h3 hp hc
    have hfront := lex_equal hh ha (by omega) h1 hlex (by omega)
    have hmid := sorted h2 (by omega)
    have hend := sorted h3 (by omega)
    have heq : zones x y z = sample a b q h D e := by
      rw [hfront,hmid,hend]
      simp [zones, sample, test,run]
    rw [heq] at he
    exact (List.lex_irrefl (r := (· < ·)) (fun c : Letter => Nat.lt_irrefl c.val) _) he
  have hjp : 0 < j := by
    by_contra hn
    have hej : j = 0 := by omega
    subst j
    rw [Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.add_zero] at bound
    have hlt := Nat.mul_lt_mul_of_pos_right hb hip
    rw [Nat.one_mul] at hlt
    omega
  exact budget_limits ha (by omega) hi hD hj he' hip hjp bound

end TernaryRows
