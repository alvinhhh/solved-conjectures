import ThetaShapeAux
import ThetaOverlap

/-! The least period and its separation from the first square. -/
namespace ThetaWords

variable {α : Type*} {τ : α → α} {w : ℕ → α} {n a b c : ℕ}

theorem shape (ht : Function.Involutive τ) (hw : ¬Mirror τ w 0 n)
    (ha : Rep τ w n a) (hb : Rep τ w n b) (hc : Rep τ w n c)
    (hab : a < b) (hbc : b < c) : Shape w n a b c := by
  by_cases h : 2*b ≤ c
  · exact shape_long ht hw ha hb hc hab hbc h
  have hc2 : c < 2*b := by omega
  have hshort := short_first ht hw ha hb hc hab hbc hc2
  have hf := tail_period ht ha hb hab
  have heq := overlap_eq hshort hbc hc2 hc.size hb.sq hc.sq hf
    (fun _ => common_forbidden ht hw hb hc hbc)
  have h1 : Run w 0 (2*c) (2*(b-a)) := by rw [← heq]; exact hc.sq
  exact shape_of_period ht hw hb hc hab hbc (dvd_of_eq heq.symm) (h1.glue hf (by omega))

/-- The three roots force more than twice the length of the first square. -/
theorem separation (ht : Function.Involutive τ) (hw : ¬Mirror τ w 0 n)
    (ha : Rep τ w n a) (hb : Rep τ w n b) (hab : a < b)
    (hs : Shape w n a b c) : 4*a < 2*(b-a) := by
  have hl := hs.large
  have hn := hb.size
  have hd : 0 < b-2*a := by omega
  have hdper : Run w 0 b (b-2*a) := by
    intro i h1 h2
    have he := hb.sq (i+(b-2*a)) (Nat.zero_le _) (by omega)
    rw [show i+(b-2*a)+b = i+2*(b-a) by omega] at he
    exact (hs.per i h1 (by omega)).trans he.symm
  by_contra hsmall
  have hr := ha.sq.fine (hdper.restrict le_rfl (by omega)) (by omega)
  have hgd := Nat.gcd_dvd_right a (b-2*a)
  have hga := Nat.gcd_dvd_left a (b-2*a)
  have hgb : Nat.gcd a (b-2*a) ∣ b := by
    have h := Nat.dvd_add (dvd_mul_of_dvd_right hga 2) hgd
    rwa [show 2*a+(b-2*a) = b by omega] at h
  have hq := hdper.extend hr hgd le_rfl (by omega) (by omega) hd
  have hg := hb.sq.extend hq hgb le_rfl (by omega) (by omega) hb.pos
  exact common_forbidden ht hw ha hb hab (Nat.gcd_pos_of_pos_left _ ha.pos) hga hgb hg

end ThetaWords

#print axioms ThetaWords.shape
#print axioms ThetaWords.separation
