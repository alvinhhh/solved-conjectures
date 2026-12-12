import IntervalCrossing
import IntervalCuts
import IntervalWalk
import IntervalMaximum

/-! The union of all infinity gaps is an initial interval. -/
namespace InfinityGap
variable {a b : ℕ → ℕ} {m d x : ℕ}

private theorem fill {w a b : ℕ → ℕ} {m x d : ℕ}
    (hc : Cuts w b m) (hw : ∀ j ≤ m, 0 < w j)
    (hinc : ∀ j k, j < k → k ≤ m → w j < w k)
    (he : ∀ j < m, w j * b j = w (j+1) * a j)
    (hab : ∀ j < m, 1 < a j ∧ a j < b j) (hd : b 0 < d)
    {p q : ℕ} (hpq : p+d ≤ q) (hp : FiberLength w m x p) (hq : FiberLength w m x q)
    (hg : ∀ r, p < r → r < q → ¬ FiberLength w m x r) :
    ∃ y t, FiberLength w m y t ∧ FiberLength w m y (t+d) ∧
      ∀ r, t < r → r < t+d → ¬ FiberLength w m y r := by
  induction x using Nat.strong_induction_on generalizing p q with
  | h x ih =>
    rcases Nat.eq_or_lt_of_le hpq with heq | hlt
    · subst q
      exact ⟨x, p, hp, hq, hg⟩
    by_cases hs : Separate w m x p q
    · obtain ⟨i, hi, _, hap, hqb, hprefix⟩ :=
        crossing hc hw he hab (by omega) hp hq hg hs
      have hi0 : 0 < i := by
        by_contra hz
        have hi' : i = 0 := by omega
        rw [hi'] at hqb
        omega
      apply walk hc hi hi0 (hw _ (Nat.zero_le _)) hinc he (hab i hi).2 (by omega)
      intro z hz hz'
      obtain ⟨j, hj, hjq⟩ := hprefix z hz
      have := hz' j hj
      omega
    · obtain ⟨y, u, v, hy, hu, hv, hlu, hlv, hgap⟩ := descend hw (by omega) hg hs
      exact ih y hy (by omega) hlu hlv hgap

theorem downward (h : Compound a b m) (hm : 0 < m) {e : ℕ}
    (hg : Gap (node a b m 0) (tail a b m) x e) (hd : 0 < d) (hle : d ≤ e) :
    ∃ y, Gap (node a b m 0) (tail a b m) y d := by
  by_cases hs : d ≤ b 0
  · obtain ⟨y, _, hy⟩ := initial h hm hd hs 0
    exact ⟨y, hy⟩
  obtain ⟨p, _, hp, hq, hgap⟩ := hg
  let w := node a b m
  have hf := lengths_iff w m
  have hi : ∀ j k, j < k → k ≤ m → w j < w k := fun _ _ hj hk => node_lt h hj hk
  have h₁ : FiberLength w m x p := (hf x p).mpr hp
  have h₂ : FiberLength w m x (p+e) := (hf x _).mpr hq
  have h₃ : ∀ r, p < r → r < p+e → ¬ FiberLength w m x r :=
    fun r hr hr' hl => hgap r hr hr' ((hf x r).mp hl)
  obtain ⟨y, t, ht, hu, hn⟩ := fill (compound_cuts h) (fun _ hj => node_pos h hj)
    hi (fun _ hj => step_eq h hj) h.1 (Nat.lt_of_not_ge hs) (Nat.add_le_add_left hle p)
    h₁ h₂ h₃
  exact ⟨y, t, by omega, (hf y t).mp ht, (hf y _).mp hu,
    fun r hr hr' hl => hn r hr hr' ((hf y r).mpr hl)⟩

/-- All gaps, including those occurring only finitely often, form an interval.
Any endpoint larger than b₁ is already witnessed below the explicit cutoff. -/
theorem interval (h : Compound a b m) (hm : 0 < m) :
    ∃ D, b 0 ≤ D ∧
    (∀ d, (∃ x, Gap (node a b m 0) (tail a b m) x d) ↔ 0 < d ∧ d ≤ D) ∧
    (b 0 < D → ∃ x < cutoff a b m, Gap (node a b m 0) (tail a b m) x D) := by
  obtain ⟨D, hb, ⟨x, hx⟩, hmax, hcut⟩ := maximum h hm
  refine ⟨D, hb, ?_, hcut⟩
  intro d
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨?_, hmax y d hy⟩
    obtain ⟨p, hp, _⟩ := hy
    omega
  · exact fun hd => downward h hm hx hd.1 hd.2

end InfinityGap
