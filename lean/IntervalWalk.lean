import IntervalClip
import IntervalSplit
import IntervalExtend

/-! The first translate with a short prefix factorization realizes the desired gap. -/
namespace InfinityGap
open Finset

private theorem clip_translation {w a b z : ℕ → ℕ} {m i t s p : ℕ}
    (hc : Cuts w b m) (hi : i < m) (hw : 0 < w 0)
    (he : ∀ j < m, w j * b j = w (j+1) * a j)
    (hz : prefixMass w z i = w 0 * t + w i * b i)
    (hp : BoundedBy z i p) (hs : s ≤ t) :
    ∃ y, prefixMass w y i = w 0 * s + w i * b i ∧ BoundedBy y i (max s p) := by
  have hdiv (j : ℕ) (hj : j < i) : w (j+1) ∣ (w 0 * t - prefixMass w z j) := by
    have hcon := hc i hi.le j hj z (translated i t (b i))
      (hz.trans (translated_value w i t (b i) i le_rfl).symm)
    rw [translated_below w i t (b i) j hj] at hcon
    have hd : w (j+1) ∣ w j * b j := ⟨a j, he j (hj.trans hi)⟩
    exact dvd_trans hd hcon.dvd'
  obtain ⟨y, hy, hb⟩ := clip hp hw hs (by omega) hdiv
  exact ⟨y, by omega, hb⟩

theorem walk {w a b : ℕ → ℕ} {m i d : ℕ} (hc : Cuts w b m) (hi : i < m)
    (hi0 : 0 < i) (hw : 0 < w 0)
    (hinc : ∀ j k, j < k → k ≤ m → w j < w k)
    (he : ∀ j < m, w j * b j = w (j+1) * a j) (hab : a i < b i)
    (hd : 0 < d)
    (hl : ∀ z, prefixMass w z i = w i * b i → ¬ BoundedBy z i (a i + d)) :
    ∃ y t, FiberLength w m y t ∧ FiberLength w m y (t+d) ∧
      ∀ r, t < r → r < t+d → ¬ FiberLength w m y r := by
  classical
  let good (t : ℕ) := a i ≤ t ∧ ∃ z, prefixMass w z i = w 0 * t + w i * b i ∧
    BoundedBy z i (t+d)
  have htop : good (b i) := by
    refine ⟨hab.le, translated i (b i) (b i), translated_value w _ _ _ _ le_rfl, ?_⟩
    intro j hj
    have h := (translated_peak i (b i) (b i) i hi0 le_rfl).1 j hj
    omega
  let choices := (range (b i + 1)).filter good
  obtain ⟨t, ht, hmin⟩ := choices.exists_min_image id
    ⟨b i, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _), htop⟩⟩
  obtain ⟨htb, ha, z, hz, hb⟩ := mem_filter.mp ht
  have htb' := Nat.le_of_lt_succ (mem_range.mp htb)
  have hat : a i < t := by
    apply lt_of_le_of_ne ha
    intro h
    obtain ⟨y, hy, hyb⟩ := clip_translation hc hi hw he hz hb (Nat.zero_le t)
    apply hl y (by simpa using hy)
    simpa [h] using hyb
  -- A shorter prefix witness would already work one step earlier.
  have lower (u : ℕ → ℕ) (r : ℕ)
      (hu : prefixMass w u i = w 0 * t + w i * b i) (hr : BoundedBy u i r) :
      t + d ≤ r := by
    by_contra h
    obtain ⟨y, hy, hyb⟩ := clip_translation hc hi hw he hu hr (Nat.sub_le t 1)
    have prev : good (t-1) := by
      refine ⟨by omega, y, hy, ?_⟩
      intro j hj
      have hle := hyb j hj
      omega
    have hle : t ≤ t-1 := hmin _ (mem_filter.mpr ⟨mem_range.mpr (by omega), prev⟩)
    omega
  refine ⟨w 0 * t + w i * b i, t, ?_, ?_, ?_⟩
  · refine ⟨translated (i+1) t (a i), ?_, ?_⟩
    · rw [translated_value w _ _ _ _ hi, he i hi]
    · simpa [max_eq_left ha] using translated_peak (i+1) t (a i) m (Nat.succ_pos i) hi
  · obtain ⟨r, hr⟩ := peak_exists z i
    obtain ⟨j, hj, hjr⟩ := hr.2
    have heq : r = t+d := le_antisymm (by rw [← hjr]; exact hb j hj) (lower z r hz hr.1)
    exact extend_length hi.le ⟨z, hz, heq ▸ hr⟩
  · rintro r htr hrd ⟨u, hu, hpeak⟩
    have hmono (j k : ℕ) (hjk : j ≤ k) (hkm : k ≤ m) : w j ≤ w k := by
      rcases hjk.eq_or_lt with h | h
      · exact le_of_eq (congrArg w h)
      · exact (hinc j k h hkm).le
    have hsmall : w 0 * t < w i * b i :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ htb')
        (Nat.mul_lt_mul_of_pos_right (hinc 0 i hi0 hi.le) (by omega))
    rcases split_translation hc hi hw hmono (he i hi) hsmall hu with hpre | hlow
    · exact (not_le.mpr hrd) (lower u r hpre (fun j hj => hpeak.1 j (hj.trans hi.le)))
    · obtain ⟨j, hj, hjr⟩ := hpeak.2
      have hle := hlow j hj
      omega

end InfinityGap
