import WordAlign

namespace WordsLower
namespace Grid
variable {d T M i b n : ℕ} {w : ℕ → Fin (d+1)} {f : ℕ → ℕ}
variable {j c r : ℕ} {g' : ℕ → ℕ} {s p m : ℕ}

theorem read (g : Grid w T M i b n f) (g2 : Grid w T M i c r g')
    (hm : 0 < M) (h : Match w s p m) (right : s+m ≤ f n) (right' : s+p+m ≤ g' r)
    {l k L : ℕ} (a : s < f l) (e : g' k = f l+p) (hk : k < r) (hl : l < n)
    (small : f l + L*(width T i+b+2*M) < s+m) :
    ∀ x < L, b+label M (l+x) = c+label M (k+x) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul] at small
    have u := ih (by omega)
    have common : k+L < r ∧ g' (k+L) = f (l+L)+p := by
      have v : ∀ y ≤ L, k+y < r ∧ g' (k+y) = f (l+y)+p ∧ l+y < n := by
        intro y hy
        induction y with
        | zero => exact ⟨hk,e,hl⟩
        | succ y iy =>
          obtain ⟨t,z,o⟩ := iy (by omega)
          have up := (g.span hm (show l ≤ l+y+1 by omega) (show l+y+1 ≤ n by omega)).2
          rw [show l+y+1-l=y+1 by omega] at up
          have := Nat.mul_le_mul_right (width T i+b+2*M) hy
          have lt : l+y+1 < n := by
            by_contra bad
            rw [show l+y+1=n by omega] at up
            omega
          have mono := g.mono (show l ≤ l+y by omega) o.le
          obtain ⟨v1,v2,_⟩ := g.follow g2 h right' (by omega) z t lt (by omega)
          exact ⟨v1,v2,lt⟩
      exact ⟨(v L le_rfl).1,(v L le_rfl).2.1⟩
    intro x hx
    by_cases xx : x < L
    · exact u x xx
    have ex : x = L := by omega
    subst x
    have limit : l+L+1 < n := by
      by_contra e'
      have up := (g.span hm hl.le le_rfl).2
      have t := Nat.mul_le_mul_right (width T i+b+2*M) (show n-l ≤ L+1 by omega)
      rw [Nat.succ_mul L] at t
      omega
    have up := (g.span hm (show l ≤ l+L+1 by omega) limit.le).2
    rw [show l+L+1-l=L+1 by omega,Nat.succ_mul] at up
    have mono := g.mono (show l ≤ l+L by omega) (by omega)
    exact (g.follow g2 h right' (by omega) common.2 common.1 limit (by omega)).2.2

theorem within (g : Grid w T M i b n f) (hm : 0 < M) (hb : 2*M ≤ b)
    (h : Match w s p m) (hp : 0 < p) (left : f 0 ≤ s) (right : s+p+m ≤ f n) :
    M*m ≤ 16*p + 6*M*(width T i+b+2*M) := by
  let U := width T i+b+2*M
  have hu : 0 < U := by unfold U; omega
  by_cases small : m ≤ 6*U
  · have t := Nat.mul_le_mul_left M small
    rw [show M*(6*U)=6*M*U by ring] at t
    exact t.trans (Nat.le_add_left _ _)
  obtain ⟨l,k,hl,hk,a,bnd,eq,_⟩ :=
    g.align g hm h left (by omega) (by omega) right (by unfold U at small; omega)
  have ll : l < k := by
    by_contra bad
    have := g.mono (Nat.le_of_not_gt bad) hl.le
    omega
  let L := (m-1)/U-1
  have lo : 4 ≤ L := by
    have : 5 ≤ (m-1)/U := (Nat.le_div_iff_mul_le hu).mpr (by omega)
    unfold L; omega
  have low : (L+1)*U ≤ m-1 := by
    have t := Nat.div_mul_le_self (m-1) U
    rw [show L+1=(m-1)/U by unfold L at *; omega]; exact t
  have high : m ≤ (L+2)*U := by
    have := Nat.mod_lt (m-1) hu
    have t := Nat.div_add_mod (m-1) U
    rw [show L+2=(m-1)/U+1 by unfold L at *; omega,Nat.succ_mul,Nat.mul_comm _ U]
    omega
  rw [Nat.succ_mul] at low
  have read' := g.read g hm h (by omega) right a eq hk hl
    (L:=L) (by change f l+L*U < _; change f l ≤ s+U at bnd; omega)
  have lm : Match (label M) l (k-l) L := by
    intro x hx
    rw [show l+(k-l)=k by omega]
    exact Nat.add_left_cancel (read' x hx)
  have count := label_bound hm (by omega) lo lm
  have span' := (g.span hm ll.le hk.le).1
  have bound : (k-l)*U ≤ 2*p := by
    have t := Nat.mul_le_mul_left (k-l) (show U ≤ 2*(width T i+b) by unfold U; omega)
    rw [Nat.mul_left_comm] at t
    omega
  calc
    M*m ≤ M*((L+2)*U) := Nat.mul_le_mul_left _ high
    _ = (M*(L+1))*U + M*U := by ring
    _ ≤ (8*(k-l))*U + M*U := Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _
    _ ≤ 16*p+6*M*U := by rw [Nat.mul_assoc 8,Nat.mul_assoc 6]; omega

end Grid
end WordsLower
