import WindowExpose
import Mathlib.Data.Nat.Find

namespace PackingCutoff

variable {m r n : ℕ}

private noncomputable def offset (π : Perm n) (s : ℕ) : ℕ :=
  if h : 1 ≤ s ∧ s ≤ n then (rank_surj π h.1 h.2).choose else 0

private theorem offset_spec (π : Perm n) {s : ℕ} (hs : 1 ≤ s) (hn : s ≤ n) :
    offset π s < n ∧ rank π (offset π s) = s := by
  have h : 1 ≤ s ∧ s ≤ n := ⟨hs,hn⟩
  rw [offset, dite_eq_left h]
  exact (rank_surj π hs hn).choose_spec

private theorem offset_rank (π : Perm n) {x : ℕ} (hx : x < n) : offset π (rank π x) = x := by
  have h := offset_spec π (rank_pos π hx) (rank_le π hx)
  exact rank_inj π h.1 hx h.2

private theorem offset_bij (π : Perm n) :
    Set.BijOn (offset π) (Set.Icc 1 n) (Set.Iio n) := by
  refine ⟨fun _ h => (offset_spec π h.1 h.2).1, ?_, ?_⟩
  · intro a ha b hb he
    exact (offset_spec π ha.1 ha.2).2.symm.trans
      ((congrArg (rank π) he).trans (offset_spec π hb.1 hb.2).2)
  · intro a ha
    exact ⟨rank π a, ⟨rank_pos π ha, rank_le π ha⟩, offset_rank π ha⟩

private def sorted (m r : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then 0 else if i = m+1 then m+r+1 else f i

private theorem sorted_val (r : ℕ) (f : ℕ → ℕ) {i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) :
    sorted m r f i = f i := by
  rw [sorted, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem sorted_inc {f : ℕ → ℕ}
    (hf : ∀ i, 1 ≤ i → i ≤ m → 0 < f i ∧ f i ≤ m+r)
    (hinc : ∀ i, 1 ≤ i → i < m → f i < f (i+1)) :
    ∀ i ≤ m, sorted m r f i < sorted m r f (i+1) := by
  intro i hi
  by_cases h : i = m
  · subst i
    have htop : sorted m r f (m+1) = m+r+1 := by simp [sorted]
    rw [htop]
    by_cases hm : m = 0
    · simp [sorted, hm]
    rw [sorted_val r f (by omega : 1 ≤ m) le_rfl]
    exact Nat.lt_succ_of_le (hf m (by omega) le_rfl).2
  rw [sorted_val (m := m) r f (show 1 ≤ i+1 by omega) (by omega)]
  by_cases h₀ : i = 0
  · subst i
    rw [sorted, ite_eq_left (rfl : (0 : ℕ) = 0)]
    exact (hf 1 le_rfl (by omega)).1
  rw [sorted_val r f (by omega : 1 ≤ i) hi]
  exact hinc i (by omega) (by omega)

/-- The increasing order of the first m positions also indexes the suffix
ranks, because admissibility equates their comparisons. -/
theorem encode (hr : 0 < r) (π : Perm (m+r)) (ha : Admissible m r π) :
    ∃ F : Frame m r, Represents F π := by
  obtain ⟨σ,hσ⟩ := standardize m (rank π)
    (fun x hx y hy h => rank_inj π (by omega : x < m+r) (by omega : y < m+r) h)
  let f := fun i => rank π (offset σ i)
  let g := fun i => rank π (r+offset σ i)
  have hinc (i : ℕ) (hi : 1 ≤ i) (hm : i < m) : f i < f (i+1) := by
    obtain ⟨hx,he⟩ := offset_spec σ hi hm.le
    obtain ⟨hy,he'⟩ := offset_spec σ (Nat.succ_pos i) hm
    exact (hσ _ hx _ hy).mp (by rw [he,he']; omega)
  have hf (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ m) : 0 < f i ∧ f i ≤ m+r := by
    have hx := (offset_spec σ hi hm).1
    have h : offset σ i < m+r := by omega
    exact ⟨rank_pos π h,rank_le π h⟩
  have hg (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ m) : 0 < g i ∧ g i ≤ m+r := by
    have hx := (offset_spec σ hi hm).1
    have h : r+offset σ i < m+r := by omega
    exact ⟨rank_pos π h,rank_le π h⟩
  have hginc (i : ℕ) (hi : 1 ≤ i) (hm : i < m) : g i < g (i+1) :=
    (ha _ (offset_spec σ hi hm.le).1 _ (offset_spec σ (Nat.succ_pos i) hm).1).mp
      (hinc i hi hm)
  have step (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ m) :
      offset π (sorted m r g i) = offset π (sorted m r f i) + r := by
    have hx := (offset_spec σ hi hm).1
    rw [sorted_val r g hi hm, sorted_val r f hi hm]
    unfold f g
    rw [offset_rank π (by omega : r+offset σ i < m+r),
        offset_rank π (by omega : offset σ i < m+r), Nat.add_comm]
  exact ⟨⟨offset π,sorted m r f,sorted m r g,hr,offset_bij π,
    by simp [sorted],by simp [sorted],by simp [sorted],by simp [sorted],
    sorted_inc hf hinc, sorted_inc hg hginc, step⟩, fun _ hx => offset_rank π hx⟩

private theorem compare_sorted {s : ℕ → ℕ} (hs : ∀ i ≤ m, s i < s (i+1))
    {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    s a < s b ↔ a < b := by
  constructor
  · intro h
    by_contra hn
    have := Frame.climb hs (by omega : b ≤ a) (by omega)
    omega
  · intro h
    have := Frame.climb hs h.le (by omega)
    omega

theorem Represents.admissible {π : Perm (m+r)} {F : Frame m r}
    (hp : Represents F π) : Admissible m r π := by
  intro x hx y hy
  obtain ⟨i,_,hi,hpx,hqx⟩ := hp.aligned hx
  obtain ⟨j,_,hj,hpy,hqy⟩ := hp.aligned hy
  rw [hpx,hqx,hpy,hqy,compare_sorted F.pinc hi hj,compare_sorted F.qinc hi hj]

/-- Every frame comes from a permutation. Its ranks are the inverse of the
given position map, with the shift between zero-based and one-based labels. -/
theorem realize (F : Frame m r) :
    ∃ π : Perm (m+r), Admissible m r π ∧ Represents F π := by
  have loc (x : Fin (m+r)) : ∃ i : Fin (m+r), F.pos (i.val+1) = x.val := by
    obtain ⟨s,⟨hs,hs'⟩,he⟩ := F.bij.2.2 (show x.val ∈ Set.Iio (m+r) from x.isLt)
    exact ⟨⟨s-1,by omega⟩,by
      change F.pos (s-1+1) = x.val
      rw [Nat.sub_add_cancel hs, he]⟩
  let f := fun x => (loc x).choose
  have hf (x : Fin (m+r)) : F.pos ((f x).val+1) = x.val := (loc x).choose_spec
  have hinj : Function.Injective f := by
    intro x y he
    apply Fin.ext
    rw [← hf x, he, hf y]
  let π := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,rfl⟩)
  have hp : Represents F π := by
    intro x hx
    rw [rank, dite_eq_left hx]
    exact hf ⟨x,hx⟩
  exact ⟨π,hp.admissible,hp⟩

end PackingCutoff


namespace PackingCutoff

theorem power_iff {m r j : ℕ} {π : Perm (m+r)} {F : Frame m r}
    (ha : Admissible m r π) (hp : Represents F π) (hj : 1 ≤ j) :
    N m r π j = (N m r π 2)^(j-1) ↔
      ∀ t, 0 < t → t+2 ≤ j → ¬ F.Walk t :=
  power_iff_of_obstruction (W := F.Walk) ha ⟨hp.detect, hp.expose ha⟩ j hj

end PackingCutoff


namespace PackingCutoff

def cutoff (m : ℕ) : ℕ :=
  if m = 8 ∨ m = 9 then 4 else if m = 12 then 5 else max 3 ((m+2)/3)

/-- The test J certifies exact power growth at every positive size for every
pattern of overlap m, independently of its positive stride r. -/
def Test (m J : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ π : Perm (m+r), Admissible m r π →
    N m r π J = (N m r π 2)^(J-1) →
    ∀ j : ℕ, 1 ≤ j → N m r π j = (N m r π 2)^(j-1)

variable {m r J t : ℕ}

theorem Frame.exists_first (F : Frame m r) (ht : 0 < t) (hw : F.Walk t) :
    ∃ u, F.First u := by
  classical
  have ex : ∃ u, 0 < u ∧ F.Walk u := ⟨t,ht,hw⟩
  exact ⟨Nat.find ex, (Nat.find_spec ex).1, (Nat.find_spec ex).2,
    fun _ hu hlu hwalk => Nat.find_min ex hlu ⟨hu,hwalk⟩⟩

theorem upper_of_bounds (h : 2 ≤ t → 3*t+4 ≤ m ∨ 4*t ≤ m) : t+2 ≤ cutoff m := by
  by_cases ht : 2 ≤ t
  · have hb := h ht
    unfold cutoff
    split
    · omega
    split <;> omega
  · unfold cutoff
    split
    · omega
    split <;> omega

theorem test_of_upper (hupper : ∀ {r t : ℕ} (F : Frame m r), F.First t → t+2 ≤ J)
    (hJ : 1 ≤ J) : Test m J := by
  intro r hr π ha h j hj
  obtain ⟨F,hp⟩ := encode hr π ha
  apply (power_iff ha hp hj).mpr
  intro t ht _ hw
  obtain ⟨u,hu⟩ := F.exists_first ht hw
  exact (power_iff ha hp hJ).mp h u hu.1 (hupper F hu) hu.2.1

theorem not_test_of_first (F : Frame m r) (h : F.First t) (hJ : 1 ≤ J)
    (hsmall : J < t+2) : ¬Test m J := by
  intro test
  obtain ⟨π,ha,hp⟩ := realize F
  have he := (power_iff ha hp hJ).mpr fun u hu hlen => h.2.2 u hu (by omega)
  have hn := test r F.stride π ha he (t+2) (by omega)
  exact (power_iff ha hp (by omega : 1 ≤ t+2)).mp hn t h.1 le_rfl h.2.1

/-- The permutation statement follows from the extremal gap-walk estimates
and the existence of a frame attaining the bound at each overlap. -/
theorem test_iff_of_bounds_sharp
    (hb : ∀ {m r t : ℕ} (F : Frame m r), F.First t → 2 ≤ t → 3*t+4 ≤ m ∨ 4*t ≤ m)
    (hs : ∀ m : ℕ, 0 < m → ∃ r t, ∃ F : Frame m r, F.First t ∧ t+2 = cutoff m)
    (m J : ℕ) (hm : 0 < m) (hJ : 2 ≤ J) :
    Test m J ↔ cutoff m ≤ J := by
  constructor
  · intro test
    by_contra hn
    obtain ⟨r,t,F,h,he⟩ := hs m hm
    exact not_test_of_first F h (by omega : 1 ≤ J) (by omega) test
  · intro hle
    refine test_of_upper ?_ (by omega)
    intro r t F hf
    exact (upper_of_bounds (hb F hf)).trans hle

end PackingCutoff

#print axioms PackingCutoff.encode
#print axioms PackingCutoff.Represents.admissible
#print axioms PackingCutoff.realize
#print axioms PackingCutoff.power_iff
#print axioms PackingCutoff.Frame.exists_first
#print axioms PackingCutoff.upper_of_bounds
#print axioms PackingCutoff.test_of_upper
#print axioms PackingCutoff.not_test_of_first
#print axioms PackingCutoff.test_iff_of_bounds_sharp
