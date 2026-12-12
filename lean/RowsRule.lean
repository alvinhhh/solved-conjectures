import RowsParams
import RowsPeak
import RowsRecover

/-! Recovering all five parameters from a bounded relation on test suffixes. -/
namespace TernaryRows

structure Record (N a b q h d : ℕ) (P : ℕ → ℕ → Prop) : Prop where
  first : ∀ e f, P e f → b ≤ 2*e+1
  exact_first : ∀ e f, b = 2*e+1 → (P e f ↔ d+f ≤ h)
  upper : ∀ e f, b < 2*e → e ≤ 6*N → ((∃ g, f ≤ g ∧ P e g) ↔ High a b q h d e f)

variable {N a b q h d a' b' q' h' d' : ℕ} {P : ℕ → ℕ → Prop}

private theorem first_le (v : Valid N a b q h d) (p : Record N a b q h d P)
    (p' : Record N a' b' q' h' d' P) : b' ≤ b := by
  have hb := v.b_step
  have hh := v.h_low
  have hd := v.d_high
  have hs := p'.first (b/2) 0 ((p.exact_first _ _ (by omega)).mpr (by omega))
  omega

private theorem stop_le (v : Valid N a b q h d) (p : Record N a b q h d P)
    (p' : Record N a' b q' h' d' P) : h+d' ≤ h'+d := by
  have hb := v.b_step
  have hh := v.h_low
  have hd := v.d_high
  have hx := (p.exact_first (b/2) (h-d) (by omega)).mpr (by omega)
  have := (p'.exact_first (b/2) (h-d) (by omega)).mp hx
  omega

private theorem same_window (v : Valid N a b q h d)
    (p : Record N a b q h d P) (p' : Record N a' b q' h' d' P)
    {e : ℕ} (he : b < 2*e) (hle : e ≤ b) :
    ∃ f, (a*b + (d+f)*e ≤ 3*a*e + h) ∧ (3*a*e + h < a*b + (d+(f+1))*e) ∧
      (a'*b + (d'+f)*e ≤ 3*a'*e + h') ∧ (3*a'*e + h' < a'*b + (d'+(f+1))*e) := by
  have hb := v.b_high
  have hc : e ≤ 6*N := by omega
  obtain ⟨f,_,_,h1,h2⟩ := peak v he
  have eq (i : ℕ) := (p.upper e i he hc).symm.trans (p'.upper e i he hc)
  have h3 := (eq f).mp h1
  have h4 := mt (eq (f+1)).mpr h2
  unfold High at h1 h2 h3 h4
  rw [Nat.min_eq_left (by omega : e ≤ b+q)] at h1 h2
  rw [Nat.min_eq_left (by omega : e ≤ b+q')] at h3 h4
  exact ⟨f,h1,Nat.lt_of_not_ge h2,h3,Nat.lt_of_not_ge h4⟩

private theorem plateau (v : Valid N a b q h d)
    (p : Record N a b q h d P) (p' : Record N a' b q' h' d' P) : q ≤ q' := by
  by_contra hn
  have hb := v.b_low
  have hv := v.b_high
  have hq := v.q_high
  let e := b+q'
  have he : b < 2*e := by unfold e; omega
  have hj : e < b+q := by unfold e; omega
  have hs : b < 2*(e+1) := by omega
  obtain ⟨f,_,_,hp,hnp⟩ := peak v he
  have hr := rising v he hj hp
  have hh := (p.upper _ _ hs (by omega)).mpr hr
  have hx := (p'.upper _ _ hs (by omega)).mp hh
  have heq : High a' b q' h' d' e (f+1) := by
    unfold High at hx ⊢
    rw [Nat.min_eq_right (by unfold e; omega : b+q' ≤ e+1)] at hx
    rw [Nat.min_eq_right (by unfold e; omega : b+q' ≤ e)]
    exact hx
  exact hnp ((p.upper _ _ he (by omega)).mp ((p'.upper _ _ he (by omega)).mpr heq))

theorem identify (v : Valid N a b q h d) (v' : Valid N a' b' q' h' d')
    (p : Record N a b q h d P) (p' : Record N a' b' q' h' d' P) :
    a=a' ∧ b=b' ∧ q=q' ∧ h=h' ∧ d=d' := by
  have heq := Nat.le_antisymm (first_le v' p' p) (first_le v p p')
  subst b'
  have hr := Nat.le_antisymm (stop_le v p p') (stop_le v' p' p)
  have hq := Nat.le_antisymm (plateau v p p') (plateau v' p' p)
  have hb := v.b_low
  have hn := v.large
  have hs := v.b_step
  let u := b/2+1
  have hu : 2*u = b+1 := by unfold u; omega
  obtain ⟨_,h1,h2,h3,h4⟩ := same_window v p p' (e:=u) (by omega) (by omega)
  obtain ⟨_,h5,h6,h7,h8⟩ := same_window v p p' (e:=b) (by omega) le_rfl
  obtain ⟨ea,ed,eh⟩ := recover (by omega) hu v.a_step v'.a_step v.d_step v'.d_step
    hr h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨ea,rfl,hq,eh,ed⟩

end TernaryRows
