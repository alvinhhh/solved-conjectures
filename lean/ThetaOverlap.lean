import ThetaIntervals
import ThetaPeriods

/-! Overlapping square prefixes against a periodic tail. -/
namespace ThetaWords

variable {α : Type*} {w : ℕ → α}

private theorem run_at {l r p x y : ℕ} (H : Run w l r p) (hl : l ≤ x) (hy : y = x + p)
    (hr : y < r) : w x = w y := by
  subst hy
  exact H x hl hr

private theorem dvd_of_add {g x y z : ℕ} (hx : g ∣ x) (hz : g ∣ z) (h : z = x + y) : g ∣ y := by
  subst h
  exact (Nat.dvd_add_right hx).mp hz

/-- A shift valid on a full residue window of a periodic interval is valid throughout. -/
private theorem run_window {l r g s : ℕ} (hg : 0 < g)
    (hmul : ∀ k : ℕ, Run w l r (g * k))
    (hwin : ∀ x : ℕ, l ≤ x → x < l + g → w x = w (x + s)) : Run w l r s := by
  intro y hy hys
  obtain ⟨k, m, hkm, hm⟩ : ∃ k m, g * k + m = y - l ∧ m < g :=
    ⟨(y - l) / g, (y - l) % g, Nat.div_add_mod (y - l) g, Nat.mod_lt (y - l) hg⟩
  have e1 : w (l + m) = w y := run_at (hmul k) (by omega) (by omega) (by omega)
  have e2 : w (l + m + s) = w (y + s) := run_at (hmul k) (by omega) (by omega) (by omega)
  have e3 : w (l + m) = w (l + m + s) := hwin (l + m) (by omega) (by omega)
  exact e1.symm.trans (e3.trans e2)

/-- Two overlapping square prefixes and a periodic tail force the larger square length. -/
theorem overlap_eq {n a b c : ℕ}
    (hab : 2*a < b) (hbc : b < c) (hc : c < 2*b) (hn : 2*c ≤ n)
    (hb : Run w 0 (2*b) b) (hs : Run w 0 (2*c) c)
    (hf : Run w (2*a) n (2*(b-a)))
    (hbad : ∀ g : ℕ, 0 < g → g ∣ b → g ∣ c → Run w 0 (2*c) g → False) :
    c = 2*(b-a) := by
  obtain ⟨d, hd⟩ : ∃ d, b = 2*a + d := ⟨b - 2*a, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, c = b + e := ⟨c - b, by omega⟩
  have hh : 2*(b-a) = b + d := by omega
  rw [hh] at hf
  rw [hh]
  -- the block after the first half-square has period e
  have hR : Run w b (b + c) e := by
    intro i hi hie
    have e1 : w (i - b) = w i := run_at hb (Nat.zero_le _) (by omega) (by omega)
    have e2 : w (i - b) = w (i + e) := run_at hs (Nat.zero_le _) (by omega) (by omega)
    exact e1.symm.trans e2
  -- a finer period on that block together with a second shift on a residue window is absurd
  have close : ∀ g s : ℕ, 0 < g → g ∣ e → Run w b (b + c) g →
      (∀ x : ℕ, b ≤ x → x < b + g → w x = w (x + s)) → g + s ≤ c →
      Nat.gcd g s ∣ b → False := by
    intro g s hg hge hRg hwin hlen hsb
    have hRs : Run w b (b + c) s :=
      run_window hg (fun k => Run.multiple hRg (Nat.dvd_mul_right g k)) hwin
    have hRt : Run w b (b + c) (Nat.gcd g s) := Run.fine hRg hRs (by omega)
    have htpos : 0 < Nat.gcd g s := Nat.gcd_pos_of_pos_left s hg
    have hte : Nat.gcd g s ∣ e := Nat.dvd_trans (Nat.gcd_dvd_left g s) hge
    have htc : Nat.gcd g s ∣ c := by
      rw [he]
      exact Nat.dvd_add hsb hte
    have htb : Nat.gcd g s ≤ b := Nat.le_of_dvd (by omega) hsb
    have hRb : Run w b (2*b) (Nat.gcd g s) := hRt.restrict (Nat.le_refl b) (by omega)
    have h1 : Run w 0 (2*b) (Nat.gcd g s) :=
      Run.extend hb hRb hsb (Nat.zero_le b) (Nat.le_refl (2*b)) (by omega) (by omega)
    have h2 : Run w 0 (b + c) (Nat.gcd g s) := Run.glue h1 hRt (by omega)
    have h3 : Run w 0 (2*c) (Nat.gcd g s) :=
      Run.extend hs h2 htc (Nat.le_refl 0) (by omega) (by omega) (by omega)
    exact hbad _ htpos hsb htc h3
  rcases Nat.lt_trichotomy e d with hlt | heq | hgt
  · exfalso
    have hD : Run w (b + 2*a) (2*b + e) d := by
      intro j hj hjd
      have e1 : w (j - b) = w j := run_at hb (Nat.zero_le _) (by omega) (by omega)
      have e2 : w (j - b) = w (j + d) := run_at hf (by omega) (by omega) (by omega)
      exact e1.symm.trans e2
    have hE : Run w (b + 2*a) (2*b + e) e := hR.restrict (by omega) (by omega)
    have hG : Run w (b + 2*a) (2*b + e) (Nat.gcd e d) := Run.fine hE hD (by omega)
    have hge : Nat.gcd e d ∣ e := Nat.gcd_dvd_left e d
    have hgd : Nat.gcd e d ∣ d := Nat.gcd_dvd_right e d
    have hgpos : 0 < Nat.gcd e d := Nat.gcd_pos_of_pos_left d (by omega)
    have hgf : Nat.gcd e d ∣ d - e := dvd_of_add hge hgd (by omega)
    have hgde : Nat.gcd e d ≤ d - e := Nat.le_of_dvd (by omega) hgf
    have hgle : Nat.gcd e d ≤ e := Nat.le_of_dvd (by omega) hge
    have hRg : Run w b (b + c) (Nat.gcd e d) :=
      Run.extend hR hG hge (by omega) (by omega) (by omega) (by omega)
    refine close (Nat.gcd e d) (b + e - d) hgpos hge hRg ?_ (by omega) ?_
    · intro x hx hxg
      have e1 : w (x + e - d) = w (x + b + e) := run_at hf (by omega) (by omega) (by omega)
      have e2 : w x = w (x + b + e) := run_at hs (Nat.zero_le _) (by omega) (by omega)
      have e3 : w (x + e - d) = w (x + (b + e - d)) :=
        run_at hb (Nat.zero_le _) (by omega) (by omega)
      exact e2.trans (e1.symm.trans e3)
    · have h1 : Nat.gcd (Nat.gcd e d) (b + e - d) ∣ d :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) hgd
      have h2 : Nat.gcd (Nat.gcd e d) (b + e - d) ∣ e :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) hge
      have h3 : Nat.gcd (Nat.gcd e d) (b + e - d) ∣ b + e - d := Nat.gcd_dvd_right _ _
      exact dvd_of_add h2 (Nat.dvd_add h3 h1) (by omega)
  · omega
  · exfalso
    have hT : Run w (2*b) (2*c) (e - d) := by
      intro j hj hjd
      have e1 : w (j - (b + d)) = w j := run_at hf (by omega) (by omega) (by omega)
      have e2 : w (j - (b + d)) = w (j + (e - d)) :=
        run_at hs (Nat.zero_le _) (by omega) (by omega)
      exact e1.symm.trans e2
    have hS : Run w b (b + 2*e - d) (e - d) := by
      intro i hi hie
      have e1 : w i = w (i + (b + d)) := hf i (by omega) (by omega)
      have e2 : w (i + (b + d)) = w (i + (e - d) + (b + d)) :=
        run_at hT (by omega) (by omega) (by omega)
      have e3 : w (i + (e - d)) = w (i + (e - d) + (b + d)) := hf _ (by omega) (by omega)
      exact e1.trans (e2.trans e3.symm)
    have hE : Run w b (b + 2*e - d) e := hR.restrict (Nat.le_refl b) (by omega)
    have hG : Run w b (b + 2*e - d) (Nat.gcd e (e - d)) := Run.fine hE hS (by omega)
    have hge : Nat.gcd e (e - d) ∣ e := Nat.gcd_dvd_left _ _
    have hgf : Nat.gcd e (e - d) ∣ e - d := Nat.gcd_dvd_right _ _
    have hgd : Nat.gcd e (e - d) ∣ d := dvd_of_add hgf hge (by omega)
    have hgpos : 0 < Nat.gcd e (e - d) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgle : Nat.gcd e (e - d) ≤ e - d := Nat.le_of_dvd (by omega) hgf
    have hRg : Run w b (b + c) (Nat.gcd e (e - d)) :=
      Run.extend hR hG hge (Nat.le_refl b) (by omega) (by omega) (by omega)
    refine close (Nat.gcd e (e - d)) (b + d) hgpos hge hRg ?_ (by omega) ?_
    · intro x hx hxg
      exact hf x (by omega) (by omega)
    · have h1 : Nat.gcd (Nat.gcd e (e - d)) (b + d) ∣ d :=
        Nat.dvd_trans (Nat.gcd_dvd_left _ _) hgd
      exact dvd_of_add h1 (Nat.gcd_dvd_right _ _) (by omega)

end ThetaWords

#print axioms ThetaWords.overlap_eq
