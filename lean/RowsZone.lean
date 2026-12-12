import RowsBasic

namespace TernaryRows

private theorem no_c_pairs {w : Word} (hw : w.count C = 0) (l : Letter) :
    pairs C l w = 0 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    by_cases hc : c = C
    · subst c
      simp at hw
    · rw [List.count_cons_of_ne hc] at hw
      simp [pairs, hc, ih hw]

private theorem front_data {a b q h : ℕ} (hb : 1 ≤ b) (hh : h ≤ a) :
    (front a b q h).count A = a ∧ (front a b q h).count B = b + q ∧
    (front a b q h).count C = 0 ∧ pairs B A (front a b q h) = q * a + h := by
  have hba : B ≠ A := by decide
  have hac : A ≠ C := by decide
  have hbc : B ≠ C := by decide
  simp only [front, pairs_append, pairs_run hba, List.count_append]
  simp [run, pairs, List.count_replicate, hba, Ne.symm hba, hac, hbc]
  have eq := congrArg (q * ·) (Nat.sub_add_cancel hh)
  rw [Nat.mul_add] at eq
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem test_data (D e : ℕ) :
    (test D e).count A = D ∧ (test D e).count B = e ∧
    (test D e).count C = 0 ∧ pairs B A (test D e) = 0 := by
  have hba : B ≠ A := by decide
  have hac : A ≠ C := by decide
  have hbc : B ≠ C := by decide
  simp only [test, pairs_append, pairs_run hba, List.count_append]
  simp [run, List.count_replicate, hba, Ne.symm hba, hac, hbc]

private theorem same_data {a b q h D e : ℕ} {x y z : Word}
    (hb : 1 ≤ b) (hh : h ≤ a) (hx : x.count C = 0) (hy : y.count C = 0)
    (hz : z.count C = 0) :
    Same (zones x y z) (sample a b q h D e) ↔
      x.count A + y.count A + z.count A = a + D ∧
      x.count B + y.count B + z.count B = b + q + e ∧
      y.count A + 2 * z.count A = 2 * D ∧
      y.count B + 2 * z.count B = 2 * e ∧
      pairs B A x + pairs B A y + x.count B * y.count A + pairs B A z +
        (x.count B + y.count B) * z.count A = q * a + h + (b + q) * D := by
  obtain ⟨fa, fb, fc, fp⟩ := front_data (q := q) hb hh
  obtain ⟨ta, tb, tc, tp⟩ := test_data D e
  have hca : C ≠ A := by decide
  have hcb : C ≠ B := by decide
  simp only [Same, zones, sample, pairs_append, List.count_append, no_c_pairs hx,
    no_c_pairs hy, no_c_pairs hz, no_c_pairs fc, no_c_pairs tc, fa, fb, fc, fp,
    ta, tb, tc, tp, hx, hy, hz]
  simp [pairs, hca, hcb]

private theorem balance {a b q h D i j : ℕ} (hi : i ≤ a) (hd : i ≤ D)
    (hj : j ≤ b + q) (X Y Z : ℕ) :
    X + Y + (b + q - j) * (2 * i) + Z + (b + q - j + 2 * j) * (D - i) =
      q * a + h + (b + q) * D ↔
    X + Y + Z + b * i + D * j = q * (a - i) + h + 3 * i * j := by
  have ha := congrArg (q * ·) (Nat.sub_add_cancel hi)
  have hu := congrArg ((b + q - j) * ·) (Nat.sub_add_cancel hd)
  have hv := congrArg (j * ·) (Nat.sub_add_cancel hd)
  have hw := congrArg (· * i) (Nat.sub_add_cancel hj)
  have ht := congrArg (· * D) (Nat.sub_add_cancel hj)
  rw [Nat.mul_add] at ha hu hv
  rw [Nat.add_mul, Nat.add_mul b q] at hw
  rw [Nat.add_mul] at ht
  rw [Nat.two_mul, Nat.two_mul, Nat.mul_add, Nat.add_mul (b + q - j),
    Nat.add_mul j j, Nat.mul_comm D j, Nat.mul_assoc 3, Nat.mul_comm i j]
  omega

theorem zone_iff {a b q h D e : ℕ} {x y z : Word}
    (hb : 1 ≤ b) (hh : h ≤ a) (hx : x.count C = 0) (hy : y.count C = 0)
    (hz : z.count C = 0) :
    Same (zones x y z) (sample a b q h D e) ↔
      ∃ i j : ℕ, i ≤ a ∧ i ≤ D ∧ j ≤ b+q ∧ j ≤ e ∧
        Zone x (a-i) (b+q-j) ∧ Zone y (2*i) (2*j) ∧ Zone z (D-i) (e-j) ∧
        pairs B A x + pairs B A y + pairs B A z + b*i + D*j =
          q*(a-i)+h+3*i*j := by
  rw [same_data hb hh hx hy hz]
  constructor
  · rintro ⟨ha, hB, hca, hcb, hp⟩
    let i := D - z.count A
    let j := e - z.count B
    have hi : i ≤ a := by omega
    have hd : i ≤ D := by omega
    have hj : j ≤ b + q := by omega
    have xb : x.count B = b + q - j := by omega
    have ya : y.count A = 2 * i := by omega
    have yb : y.count B = 2 * j := by omega
    have za : z.count A = D - i := by omega
    refine ⟨i, j, hi, hd, hj, by omega, ⟨by omega, xb, hx⟩, ⟨ya, yb, hy⟩,
      ⟨za, by omega, hz⟩, ?_⟩
    rw [xb, ya, yb, za] at hp
    exact (balance hi hd hj _ _ _).mp hp
  · rintro ⟨i, j, hi, hd, hj, he, ⟨xa, xb, _⟩, ⟨ya, yb, _⟩, ⟨za, zb, _⟩, hp⟩
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    rw [xb, ya, yb, za]
    exact (balance hi hd hj _ _ _).mpr hp

end TernaryRows
