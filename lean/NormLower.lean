import NormBasic

namespace InfinityGap

variable {ι : Type*} [Fintype ι] {w : ι → ℕ} {a c d : ℕ}

private theorem pair_length (b : ι) {u v x p : ℕ}
    (hx : a * u + w b * v = x) (hu : u ≤ p) (hv : v ≤ p)
    (he : u = p ∨ v = p) : HasLength a w x p := by
  classical
  refine ⟨u, fun i => if i = b then v else 0, ?_, hu, ?_, ?_⟩
  · simpa [mass, mul_ite] using hx
  · intro i
    change (if i = b then v else 0) ≤ p
    split
    · exact hv
    · exact Nat.zero_le _
  · exact he.imp_right fun h => ⟨b, by simp [h]⟩

private theorem larger_dvd (b : ι) (hb : 0 < w b) (hmin : ∀ i, w b ≤ w i)
    (hdvd : ∀ i, c ∣ w i) (hco : Nat.Coprime a c) {n r : ℕ}
    (hr : n < r) (h : HasLength a w (w b * n) r) : c ∣ r := by
  obtain ⟨u, z, hx, _, _, hu | ⟨i, hi⟩⟩ := h
  · rw [← hu]
    apply hco.symm.dvd_of_dvd_mul_left
    have hz : c ∣ mass w z :=
      Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hdvd i) (z i)
    apply (Nat.dvd_add_iff_left hz).mpr
    rw [hx]
    exact dvd_mul_of_dvd_left (hdvd b) n
  · have hle : w b * r ≤ w b * n := calc
      w b * r = w b * z i := by rw [hi]
      _ ≤ w i * z i := Nat.mul_le_mul_right _ (hmin i)
      _ ≤ mass w z := term_le_mass w z i
      _ ≤ a * u + mass w z := Nat.le_add_left _ _
      _ = w b * n := hx
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hr hb) hle).elim

theorem lower (ha : 0 < a) (b : ι) (hb : a < w b) (hmin : ∀ i, w b ≤ w i)
    (hdvd : ∀ i, c ∣ w i) (hco : Nat.Coprime a c) (hd : 0 < d)
    (hle : d ≤ c) : Recurs a w d := by
  intro N
  let t := N + d
  let n := t * w b - d
  have hpos : 0 < w b := lt_trans ha hb
  have hbound : t * a + t ≤ t * w b := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left t hb
  have hn : n + d = t * w b := by omega
  have hN : N ≤ n := by omega
  have hta : t * a ≤ n := by omega
  refine ⟨w b * n, hN.trans (Nat.le_mul_of_pos_left n hpos), n, by omega, ?_, ?_, ?_⟩
  · exact pair_length (u := 0) (v := n) b (by simp) (Nat.zero_le _) le_rfl (.inr rfl)
  · rw [hn]
    refine pair_length (u := t * w b) (v := n - t * a) b ?_ le_rfl (by omega) (.inl rfl)
    rw [show a * (t * w b) = w b * (t * a) by ring, ← Nat.mul_add,
      Nat.add_sub_of_le hta]
  · intro r hr hr' h
    have hcr := larger_dvd b hpos hmin hdvd hco hr h
    have hcq : c ∣ n + d := hn.symm ▸ dvd_mul_of_dvd_right (hdvd b) t
    have hdiff : c ∣ n + d - r := Nat.dvd_sub hcq hcr
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hr') hdiff
    omega

end InfinityGap
