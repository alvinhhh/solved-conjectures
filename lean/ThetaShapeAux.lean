import ThetaPeriods
import ThetaTail

/-! From three square cuts to the least period of the entire word. -/
namespace ThetaWords

variable {α : Type*} {τ : α → α} {w : ℕ → α} {n a b c g h : ℕ}

/-- A period dividing the third root length cannot fit in the second root. -/
private theorem long_period (ht : Function.Involutive τ) (hw : ¬Mirror τ w 0 n)
    (hb : Rep τ w n b) (hc : Rep τ w n c) (hbc : b < c)
    (hg0 : 0 < g) (hgc : g ∣ c) (hg : Run w 0 n g) : b < g := by
  by_contra h
  have hr := hb.sq.fine (hg.restrict le_rfl hb.size) (by omega)
  have hp := hg.extend hr (Nat.gcd_dvd_right b g) le_rfl hb.size (by omega) hg0
  exact common_forbidden ht hw hb hc hbc (Nat.gcd_pos_of_pos_left g hb.pos)
    (Nat.gcd_dvd_left b g) ((Nat.gcd_dvd_right b g).trans hgc) (hp.restrict le_rfl hc.size)

private theorem short_multiple (hh : 0 < h) (hd : g ∣ h) (hs : h < 2*g) : g = h := by
  rcases hd with ⟨m, hm⟩
  match m with
  | 0 => simp at hm; omega
  | 1 => simpa using hm.symm
  | k+2 => rw [Nat.mul_add, Nat.mul_two] at hm; omega

theorem shape_of_period (ht : Function.Involutive τ) (hw : ¬Mirror τ w 0 n)
    (hb : Rep τ w n b) (hc : Rep τ w n c) (hab : a < b) (hbc : b < c)
    (hd : 2*(b-a) ∣ c) (hp : Run w 0 n (2*(b-a))) : Shape w n a b c := by
  have hh : 0 < 2*(b-a) := by omega
  refine ⟨hd, hp, long_period ht hw hb hc hbc hh hd hp, ?_⟩
  intro p hpos hr
  by_contra hlt
  have hm := Nat.le_of_dvd hc.pos hd
  have hn := hc.size
  have hq := hp.fine hr (by omega)
  have hz := Nat.gcd_dvd_left (2*(b-a)) p
  have hlong := long_period ht hw hb hc hbc (Nat.gcd_pos_of_pos_left p hh) (hz.trans hd) hq
  have hgp := Nat.le_of_dvd hpos (Nat.gcd_dvd_right (2*(b-a)) p)
  have he := short_multiple hh hz (by omega)
  omega

/-- The overlap of the third square with the periodic tail is long. -/
theorem shape_long (ht : Function.Involutive τ) (hw : ¬Mirror τ w 0 n)
    (ha : Rep τ w n a) (hb : Rep τ w n b) (hc : Rep τ w n c)
    (hab : a < b) (hbc : b < c) (hc2 : 2*b ≤ c) : Shape w n a b c := by
  have hn := hc.size
  have hh : 0 < 2*(b-a) := by omega
  have hf := tail_period ht ha hb hab
  have hr := (hf.restrict (i := 2*a) le_rfl hn).fine
    (hc.sq.restrict (Nat.zero_le _) le_rfl) (by omega)
  have hd := Nat.gcd_dvd_left (2*(b-a)) c
  have he := Nat.gcd_dvd_right (2*(b-a)) c
  have hr1 := hf.extend hr hd le_rfl hn (by omega) hh
  have hr2 := hc.sq.extend hr he (Nat.zero_le _) le_rfl (by omega) hc.pos
  have hg := Nat.le_of_dvd hh hd
  have hp := hr2.glue hr1 (by omega)
  have hlong := long_period ht hw hb hc hbc (Nat.gcd_pos_of_pos_left c hh) he hp
  have heq := short_multiple hh hd (by omega)
  rw [heq] at he hp
  exact shape_of_period ht hw hb hc hab hbc he hp

/-- If the last two squares overlap closely, the first cannot be too long. -/
theorem short_first (ht : Function.Involutive τ) (hw : ¬Mirror τ w 0 n)
    (ha : Rep τ w n a) (hb : Rep τ w n b) (hc : Rep τ w n c)
    (hab : a < b) (hbc : b < c) (hc2 : c < 2*b) : 2*a < b := by
  by_contra hlen
  have hn := hc.size
  have hb0 := hb.pos
  have hh : 0 < 2*(b-a) := by omega
  have he : 0 < c-b := by omega
  have hf := tail_period ht ha hb hab
  have hes : Run w b (b+c) (c-b) := by
    intro i h1 h2
    have h3 := hb.sq (i-b) (Nat.zero_le _) (by omega)
    have h4 := hc.sq (i-b) (Nat.zero_le _) (by omega)
    rw [show i-b+b = i by omega] at h3
    rw [show i-b+c = i+(c-b) by omega] at h4
    exact h3.symm.trans h4
  have hr := (hes.restrict (i:=2*a) (by omega) le_rfl).fine
    (hf.restrict le_rfl (by omega)) (by omega)
  let d := Nat.gcd (c-b) (2*(b-a))
  have hde : d ∣ c-b := Nat.gcd_dvd_left _ _
  have hdh : d ∣ 2*(b-a) := Nat.gcd_dvd_right _ _
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ he
  have hds := Nat.le_of_dvd he hde
  have h1 := hes.extend hr hde (by omega) le_rfl (by omega) he
  have h2 := hf.extend hr hdh le_rfl (by omega) (by omega) hh
  have h3 := h1.glue h2 (by omega)
  have h4 : Run w 0 c d := by
    intro i h0 hi
    have hi1 := hc.sq i h0 (by omega)
    have hi2 := hc.sq (i+d) (Nat.zero_le _) (by omega)
    rw [show i+d+c=i+c+d by omega] at hi2
    exact hi1.trans ((h3 (i+c) (by omega) (by omega)).trans hi2.symm)
  have hg := h4.glue h3 (by omega)
  have htiny := hb.sq.fine (hg.restrict le_rfl hb.size) (by omega)
  have hall := hg.extend htiny (Nat.gcd_dvd_right b d) le_rfl hb.size (by omega) hd0
  have hgcd : Nat.gcd b d ∣ c := by
    have hv := Nat.dvd_add (Nat.gcd_dvd_left b d) ((Nat.gcd_dvd_right b d).trans hde)
    rwa [show b+(c-b)=c by omega] at hv
  exact common_forbidden ht hw hb hc hbc (Nat.gcd_pos_of_pos_left d hb0)
    (Nat.gcd_dvd_left b d) hgcd (hall.restrict le_rfl hc.size)

end ThetaWords

#print axioms ThetaWords.shape_of_period
#print axioms ThetaWords.shape_long
#print axioms ThetaWords.short_first
