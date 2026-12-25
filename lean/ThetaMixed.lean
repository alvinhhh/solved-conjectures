import ThetaIntervals
import ThetaPeriods

/-! A proper middle decomposition is incompatible with three square prefixes. -/
namespace ThetaWords

variable {α : Type*} {τ : α → α} {w : ℕ → α} {n : ℕ}

/-- A shift on the whole word may be repeated. -/
theorem mixed_run_mul {p : ℕ} (hp : Run w 0 n p) : ∀ k : ℕ, Run w 0 n (p * k) := by
  intro k
  induction k with
  | zero => intro i _ _; rfl
  | succ k ih =>
    intro i h0 h1
    have e : p * (k + 1) = p * k + p := by rw [Nat.mul_add, Nat.mul_one]
    have h2 := ih i h0 (by omega)
    have h3 := hp (i + p * k) (Nat.zero_le _) (by omega)
    have e2 : i + p * k + p = i + p * (k + 1) := by omega
    rw [e2] at h3
    exact h2.trans h3

/-- A property stable under a shift, known on one full block, holds everywhere. -/
theorem mixed_spread {P : ℕ → Prop} {h l m : ℕ} (hpos : 0 < h)
    (up : ∀ i : ℕ, i + h < m → P i → P (i + h))
    (down : ∀ i : ℕ, i + h < m → P (i + h) → P i)
    (base : ∀ i : ℕ, l ≤ i → i < l + h → P i) (hl : l + h ≤ m) :
    ∀ i : ℕ, i < m → P i := by
  have upall : ∀ i : ℕ, l ≤ i → i < m → P i := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro h1 h2
      rcases Nat.lt_or_ge i (l + h) with h3 | h3
      · exact base i h1 h3
      · have h4 := ih (i - h) (by omega) (by omega) (by omega)
        have h5 := up (i - h) (by omega) h4
        have h6 : i - h + h = i := by omega
        rw [h6] at h5
        exact h5
  have downall : ∀ d i : ℕ, l ≤ i + d → i < m → P i := by
    intro d
    induction d using Nat.strongRecOn with
    | _ d ih =>
      intro i h1 h2
      rcases Nat.lt_or_ge i l with h3 | h3
      · rcases Nat.lt_or_ge (i + h) l with h4 | h4
        · exact down i (by omega)
            (ih (d - h) (by omega) (i + h) (by omega) (by omega))
        · exact down i (by omega) (upall (i + h) h4 (by omega))
      · exact upall i h3 h2
  intro i hi
  exact downall l i (by omega) hi

/-- A reflection about the whole word seen on one period block is global. -/
theorem mixed_sym_all {h l : ℕ} (hpos : 0 < h) (per : Run w 0 n h) (hl : l + h ≤ n)
    (base : ∀ i : ℕ, l ≤ i → i < l + h → w i = τ (w (n - 1 - i))) :
    Mirror τ w 0 n := by
  have key : ∀ i : ℕ, i < n → w i = τ (w (n - 1 - i)) := by
    refine mixed_spread (P := fun i => w i = τ (w (n - 1 - i))) hpos ?_ ?_ base hl
    · intro i hi hP
      have e1 := per i (Nat.zero_le _) hi
      have e2 := per (n - 1 - (i + h)) (Nat.zero_le _) (by omega)
      have e3 : n - 1 - (i + h) + h = n - 1 - i := by omega
      rw [e3] at e2
      exact e1.symm.trans (hP.trans (congrArg τ e2.symm))
    · intro i hi hP
      have e1 := per i (Nat.zero_le _) hi
      have e2 := per (n - 1 - (i + h)) (Nat.zero_le _) (by omega)
      have e3 : n - 1 - (i + h) + h = n - 1 - i := by omega
      rw [e3] at e2
      exact e1.trans (hP.trans (congrArg τ e2))
  intro i _ hi
  exact key i hi

/-- A shift seen on one period block is a shift of the whole word. -/
theorem mixed_run_all {h p : ℕ} (hpos : 0 < h) (per : Run w 0 n h) (hl : h + p ≤ n)
    (base : ∀ i : ℕ, i < h → w i = w (i + p)) : Run w 0 n p := by
  have key : ∀ i : ℕ, i < n - p → w i = w (i + p) := by
    refine mixed_spread (P := fun i => w i = w (i + p)) (l := 0) hpos ?_ ?_
      (fun i _ hi => base i (by omega)) (by omega)
    · intro i hi hP
      have e1 := per i (Nat.zero_le _) (by omega)
      have e2 := per (i + p) (Nat.zero_le _) (by omega)
      have e3 : i + p + h = i + h + p := by omega
      rw [e3] at e2
      exact e1.symm.trans (hP.trans e2)
    · intro i hi hP
      have e1 := per i (Nat.zero_le _) (by omega)
      have e2 := per (i + p) (Nat.zero_le _) (by omega)
      have e3 : i + p + h = i + h + p := by omega
      rw [e3] at e2
      exact e1.trans (hP.trans e2.symm)
  intro i _ hi
  exact key i (by omega)

/-- Three square prefixes exclude a proper nonempty middle decomposition. -/
theorem no_middle {a b c j : ℕ} (ht : Function.Involutive τ) (hw : ¬Mirror τ w 0 n)
    (ha : Rep τ w n a) (hc : Rep τ w n c) (hj : Middle τ w n j)
    (hjp : 0 < j) (hsmall : 2*j < n) (hbig : 4*a < 2*(b-a))
    (hs : Shape w n a b c) : False := by
  suffices key : ∀ H : ℕ, H ∣ c → Run w 0 n H → b < H →
      (∀ p : ℕ, 0 < p → Run w 0 n p → H ≤ p) → 4 * a < H → False from
    key _ hs.dv hs.per hs.large hs.minimal hbig
  intro H dv per large minimal hbigH
  -- the letter map enters only through the fixed factors
  have _ := ht
  have apos := ha.pos
  have atail := ha.tail
  have cpos := hc.pos
  have csize := hc.size
  have ctail := hc.tail
  have border := hj.border
  have center := hj.center
  have Hpos : 0 < H := by omega
  obtain ⟨m, hm⟩ := dv
  have crun : Run w 0 n c := by
    rw [hm]
    exact mixed_run_mul per m
  -- the final fixed suffix is shorter than the period
  have r_lt : n < 2 * c + H := by
    rcases Nat.lt_or_ge n (2 * c + H) with h1 | h1
    · exact h1
    · exfalso
      apply hw
      refine mixed_sym_all Hpos per (l := 2 * c) h1 ?_
      intro i hi1 hi2
      have e1 := ctail i hi1 (by omega)
      have e2 := crun (n - 1 - i) (Nat.zero_le _) (by omega)
      have e3 := crun (n - 1 - i + c) (Nat.zero_le _) (by omega)
      have e4 : n - 1 - i + c + c = n - 1 - i + 2 * c := by omega
      rw [e4] at e3
      exact e1.trans (congrArg τ (e2.trans e3).symm)
  -- the central fixed factor is shorter than the period
  have mid_lt : n < 2 * j + H := by
    rcases Nat.lt_or_ge n (2 * j + H) with h1 | h1
    · exact h1
    · exfalso
      apply hw
      refine mixed_sym_all Hpos per (l := j) (by omega) ?_
      intro i hi1 hi2
      have e1 := center i hi1 (by omega)
      have e2 : n - j - 1 - i + j = n - 1 - i := by omega
      rw [e2] at e1
      exact e1
  -- the border is shorter than the period
  have j_lt : j < H := by
    rcases Nat.lt_or_ge j H with h1 | h1
    · exact h1
    · exfalso
      have f : Run w 0 n (Nat.gcd H (n - j)) := Run.fine per border (by omega)
      have gpos : 0 < Nat.gcd H (n - j) := Nat.gcd_pos_of_pos_left _ Hpos
      have g1 := minimal _ gpos f
      have g2 : Nat.gcd H (n - j) ≤ H := Nat.le_of_dvd Hpos (Nat.gcd_dvd_left _ _)
      have g3 : Nat.gcd H (n - j) = H := Nat.le_antisymm g2 g1
      have g4 : H ∣ n - j := by
        have g5 := Nat.gcd_dvd_right H (n - j)
        rw [g3] at g5
        exact g5
      obtain ⟨t, ht2⟩ := g4
      rcases Nat.lt_or_ge m t with h2 | h2
      · have h3 : H * (m + 1) ≤ H * t := Nat.mul_le_mul (Nat.le_refl H) h2
        have h4 : H * (m + 1) = H * m + H := by rw [Nat.mul_add, Nat.mul_one]
        omega
      · have h3 : H * t ≤ H * m := Nat.mul_le_mul (Nat.le_refl H) h2
        omega
  -- hence the long square root is exactly one period
  have cH : c = H := by
    rcases Nat.lt_or_ge m 2 with h1 | h1
    · have h2 : m = 0 ∨ m = 1 := by omega
      rcases h2 with h2 | h2
      · rw [h2, Nat.mul_zero] at hm
        omega
      · rw [h2, Nat.mul_one] at hm
        exact hm
    · exfalso
      have h3 : H * 2 ≤ H * m := Nat.mul_le_mul (Nat.le_refl H) h1
      omega
  -- the border, read modulo the period
  have one : ∀ i : ℕ, i < j → w i = w (i + (n - c - j)) := by
    intro i hi
    have e1 := border i (Nat.zero_le _) (by omega)
    have e2 := crun (i + (n - c - j)) (Nat.zero_le _) (by omega)
    have e3 : i + (n - c - j) + c = i + (n - j) := by omega
    rw [e3] at e2
    exact e1.trans e2.symm
  -- its reflection extends it to the right
  have onex : ∀ i : ℕ, i < j + 2 * a → w i = w (i + (n - c - j)) := by
    intro i hi
    rcases Nat.lt_or_ge i (2 * a) with h1 | h1
    · exact one i (by omega)
    · have e1 := atail i h1 (by omega)
      have e2 := atail (i + (n - c - j)) (by omega) (by omega)
      have y : j + 2 * a - 1 - i < j := by omega
      have e3 := crun (j + 2 * a - 1 - i) (Nat.zero_le _) (by omega)
      have e4 := one (j + 2 * a - 1 - i) y
      have e5 := crun (j + 2 * a - 1 - i + (n - c - j)) (Nat.zero_le _) (by omega)
      have i1 : j + 2 * a - 1 - i + c = n - 1 - (i + (n - c - j)) + 2 * a := by omega
      have i2 : j + 2 * a - 1 - i + (n - c - j) + c = n - 1 - i + 2 * a := by omega
      rw [i1] at e3
      rw [i2] at e5
      exact e1.trans ((congrArg τ (e5.symm.trans (e4.symm.trans e3))).trans e2.symm)
  -- the two reflections compose to a short shift on the centre
  have two : ∀ i : ℕ, j ≤ i → i < n - j → w i = w (i + 2 * a) := by
    intro i h1 h2
    have e1 := center i h1 h2
    have e2 := atail (i + 2 * a) (by omega) (by omega)
    have i1 : n - j - 1 - i + j = n - 1 - (i + 2 * a) + 2 * a := by omega
    rw [i1] at e1
    exact e1.trans e2.symm
  -- and the same shift holds on the border
  have three : ∀ i : ℕ, i < j → w i = w (i + 2 * a) := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi
      rcases Nat.lt_or_ge i (n - c - j) with h1 | h1
      · have e1 := crun i (Nat.zero_le _) (by omega)
        have e2 := two (i + c) (by omega) (by omega)
        have e3 := crun (i + 2 * a) (Nat.zero_le _) (by omega)
        have i1 : i + 2 * a + c = i + c + 2 * a := by omega
        rw [i1] at e3
        exact e1.trans (e2.trans e3.symm)
      · have e1 := ih (i - (n - c - j)) (by omega) (by omega)
        have e2 := onex (i - (n - c - j)) (by omega)
        have e3 := onex (i - (n - c - j) + 2 * a) (by omega)
        have i1 : i - (n - c - j) + (n - c - j) = i := by omega
        have i2 : i - (n - c - j) + 2 * a + (n - c - j) = i + 2 * a := by omega
        rw [i1] at e2
        rw [i2] at e3
        exact e2.symm.trans (e1.trans e3)
  have fin : Run w 0 n (2 * a) := by
    refine mixed_run_all cpos crun (by omega) ?_
    intro i hi
    rcases Nat.lt_or_ge i j with h1 | h1
    · exact three i h1
    · exact two i h1 (by omega)
  have last := minimal (2 * a) (by omega) fin
  omega

end ThetaWords

#print axioms ThetaWords.mixed_run_mul
#print axioms ThetaWords.mixed_spread
#print axioms ThetaWords.mixed_sym_all
#print axioms ThetaWords.mixed_run_all
#print axioms ThetaWords.no_middle
