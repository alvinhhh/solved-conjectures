import RowsBasic

namespace TernaryRows

private theorem zone_cons_A {w : Word} {a b : ℕ} (hw : Zone w a b) :
    Zone (A :: w) (a + 1) b := by
  rcases hw with ⟨ha, hb, hc⟩
  simp [Zone, ha, hb, hc, A, B, C]

private theorem zone_cons_B {w : Word} {a b : ℕ} (hw : Zone w a b) :
    Zone (B :: w) a (b + 1) := by
  rcases hw with ⟨ha, hb, hc⟩
  simp [Zone, ha, hb, hc, A, B, C]

theorem attain (a b t : ℕ) (ht : t ≤ a*b) :
    ∃ w : Word, Zone w a b ∧ pairs B A w = t := by
  induction a generalizing b t with
  | zero =>
      have ht0 : t = 0 := by omega
      subst t
      refine ⟨run B b, ?_, pairs_run (by decide) B b⟩
      simp [Zone, run, List.count_replicate, A, B, C]
  | succ a iha =>
      induction b generalizing t with
      | zero =>
          have ht0 : t = 0 := by omega
          subst t
          refine ⟨run A (a + 1), ?_, pairs_run (by decide) A (a + 1)⟩
          simp [Zone, run, List.count_replicate, A, B, C]
      | succ b ihb =>
          by_cases h : t ≤ a * (b + 1)
          · obtain ⟨w, hw, hp⟩ := iha (b + 1) t h
            refine ⟨A :: w, zone_cons_A hw, ?_⟩
            simpa [pairs, A, B] using hp
          · have hlow : a + 1 ≤ t := by
              simp only [Nat.mul_succ] at h
              omega
            have hbound : t - (a + 1) ≤ (a + 1) * b := by
              simp only [Nat.mul_succ] at ht
              omega
            obtain ⟨w, hw, hp⟩ := ihb (t - (a + 1)) hbound
            refine ⟨B :: w, zone_cons_B hw, ?_⟩
            rw [pairs]
            simp only [ite_true, hw.1, hp]
            omega

theorem sorted {a b : ℕ} {w : Word} (hw : Zone w a b)
    (hp : pairs B A w = 0) : w = test a b := by
  induction w generalizing a b with
  | nil =>
      rcases hw with ⟨ha, hb, hc⟩
      simp only [List.count_nil] at ha hb
      subst a
      subst b
      rfl
  | cons c w ih =>
      have hc : c = C ∨ c = B ∨ c = A := by
        rcases c with ⟨c, hc⟩
        have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
        simpa [A, B, C, Fin.ext_iff] using this
      rcases hc with rfl | rfl | rfl
      · have hc := hw.2.2
        simp at hc
      · have ha : w.count A = 0 := by
          simp [pairs] at hp
          omega
        have hw' : Zone w 0 (b - 1) := by
          rcases hw with ⟨hA, hB, hC⟩
          simp [Zone, A, B, C] at *
          omega
        have hp' : pairs B A w = 0 := by
          simp [pairs] at hp
          omega
        have hb : b = (b - 1) + 1 := by
          have := hw.2.1
          simp at this
          omega
        have ha' : a = 0 := by
          have hA : w.count A = a := by
            simpa only [List.count_cons, show (B == A) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hw.1
          omega
        rw [ih hw' hp', ha', hb]
        simp [test, run, List.replicate_succ]
      · have hw' : Zone w (a - 1) b := by
          rcases hw with ⟨hA, hB, hC⟩
          simp [Zone, A, B, C] at *
          omega
        have hp' : pairs B A w = 0 := by
          simpa [pairs, A, B] using hp
        have ha : a = (a - 1) + 1 := by
          have := hw.1
          simp at this
          omega
        rw [ih hw' hp', ha]
        simp [test, run, List.replicate_succ]

end TernaryRows
