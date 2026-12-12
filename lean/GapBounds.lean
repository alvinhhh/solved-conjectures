import GapFrame

namespace PackingCutoff
namespace GapUpper

open Frame

variable {m r t : ℕ} {F : Frame m r} {g z : ℕ → ℕ}

theorem pos_lt (F : Frame m r) {x : ℕ} (hl : 1 ≤ x) (hu : x ≤ m+r) :
    F.pos x < m+r := F.bij.1 ⟨hl, hu⟩

theorem pos_inj (F : Frame m r) {x y : ℕ} (hx : 1 ≤ x ∧ x ≤ m+r)
    (hy : 1 ≤ y ∧ y ≤ m+r) (he : F.pos x = F.pos y) : x = y :=
  F.bij.2.1 hx hy he

theorem real_ranks (F : Frame m r) {i : ℕ} (hi : 1 ≤ i) (hm : i ≤ m) :
    (1 ≤ F.p i ∧ F.p i ≤ m+r) ∧ (1 ≤ F.q i ∧ F.q i ≤ m+r) := by
  have := F.p_bounds (show i ≤ m+1 by omega)
  have := F.q_bounds (show i ≤ m+1 by omega)
  omega

/-- Reversing physical positions exchanges the two lists of ranks. -/
def dual (F : Frame m r) : Frame m r where
  pos x := m+r-1-F.pos x
  p := F.q
  q := F.p
  stride := F.stride
  bij := by
    have hr := F.stride
    refine ⟨?_, ?_, ?_⟩
    · intro x _
      change m+r-1-F.pos x < m+r
      omega
    · intro x hx y hy he
      have a : F.pos x < m+r := F.bij.1 hx
      have b : F.pos y < m+r := F.bij.1 hy
      change m+r-1-F.pos x = m+r-1-F.pos y at he
      exact F.bij.2.1 hx hy (by omega)
    · intro y hy
      change y < m+r at hy
      obtain ⟨x, hx, he⟩ := F.bij.2.2
        (show m+r-1-y ∈ Set.Iio (m+r) from show m+r-1-y < m+r by omega)
      exact ⟨x, hx, show m+r-1-F.pos x = y by omega⟩
  pzero := F.qzero
  qzero := F.pzero
  ptop := F.qtop
  qtop := F.ptop
  pinc := F.qinc
  qinc := F.pinc
  step i hi hm := by
    have a := (real_ranks F hi hm).2
    have := pos_lt F a.1 a.2
    have := F.step i hi hm
    omega

theorem reverse_trace (h : F.Trace t g z) :
    (dual F).Trace t (fun i => g (t-i)) (fun i => z (t+1-i)) := by
  refine ⟨h.2.1, ?_, ?_⟩
  · change F.Starts (g (t-t))
    rw [Nat.sub_self]
    exact h.1
  · intro i hi
    have e := h.2.2 (t-(i+1)) (by omega)
    rw [show t-(i+1)+1 = t-i by omega] at e
    change (dual F).Edge (g (t-i)) (g (t-(i+1))) (z (t+1-(i+1)))
    rw [show t+1-(i+1) = t-i by omega]
    exact ⟨e.2.1, e.1, e.2.2.2, e.2.2.1⟩

theorem dual_first (h : F.First t) : (dual F).First t := by
  obtain ⟨g, z, w⟩ := h.2.1
  refine ⟨h.1, ⟨_, _, reverse_trace w⟩, ?_⟩
  rintro u hu hut ⟨a, b, e⟩
  have v := reverse_trace e
  exact h.2.2 u hu hut ⟨fun i => a (u-i), fun i => b (u+1-i), v.1, v.2.1, v.2.2⟩

theorem incoming (w : F.Trace t g z) {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    F.Edge (g (i-1)) (g i) (z i) := by
  have h := w.2.2 (i-1) (by omega)
  rwa [Nat.sub_add_cancel hi] at h

structure Joint (F : Frame m r) (j x y : ℕ) : Prop where
  lo : 1 ≤ j
  hi : j < m
  p : F.p j = x
  q : F.q j = y
  p' : F.p (j+1) = x+1
  q' : F.q (j+1) = y+1

theorem seam (h : F.First t) (w : F.Trace t g z) {i : ℕ} (hi : 1 ≤ i) (hit : i < t) :
    Joint F (g i) (z (i+1)) (z i) := by
  have e := incoming w hi (le_of_lt hit)
  have d := w.2.2 i hit
  have hm := d.1
  have hn : ¬F.Starts (g i) := by
    intro hs
    apply h.2.2 (t-i) (by omega) (by omega)
    refine ⟨fun k => g (i+k), fun k => z (i+k), hs, ?_, ?_⟩
    · change F.Ends (g (i+(t-i)))
      rw [show i+(t-i) = t by omega]
      exact w.2.1
    · intro k hk
      exact w.2.2 (i+k) (by omega)
  have he : ¬F.Ends (g i) := by
    intro ht
    exact h.2.2 i hi hit ⟨g, z, w.1, ht, fun k hk => w.2.2 k (by omega)⟩
  unfold Starts at hn
  unfold Ends at he
  obtain ⟨hp, hp'⟩ := d.2.2.1
  obtain ⟨hq, hq'⟩ := e.2.2.2
  have small : 1 ≤ g i := by
    by_contra ha
    have hz : g i = 0 := by omega
    have ep : F.p (g i) = 0 := by rw [hz, F.pzero]
    have eq : F.q (g i) = 0 := by rw [hz, F.qzero]
    have es := F.step (g i+1) (by omega) (by
      by_contra h0
      have top := F.ptop
      rw [show m+1 = g i+1 by omega] at top
      have := F.stride
      omega)
    have a : F.p (g i+1) = 1 := by omega
    have b : F.q (g i+1) = 1 := by omega
    rw [a, b] at es
    have := F.stride
    omega
  have large : g i < m := by
    by_contra ha
    have es := F.step (g i) small hm
    have a := F.ptop
    have b := F.qtop
    rw [show m+1 = g i+1 by omega] at a b
    rw [show F.p (g i) = F.q (g i) by omega] at es
    have := F.stride
    omega
  exact ⟨small, large, by omega, by omega, by omega, by omega⟩

theorem distinct (h : F.First t) (ht : 2 ≤ t) (w : F.Trace t g z)
    (i : ℕ) (hi : i < t) : g i ≠ g (i+1) := by
  intro he
  by_cases h0 : i = 0
  · subst i
    have s := seam h w (i := 1) le_rfl (by omega)
    have a := w.1.2
    rw [he, s.q, s.q'] at a
    omega
  · have s := seam h w (i := i) (by omega) hi
    have e := (w.2.2 i hi).2.2.2
    rw [← he] at e
    obtain ⟨a, b⟩ := e
    rw [s.q] at a
    rw [s.q'] at b
    have es := F.step (g i) s.lo (le_of_lt s.hi)
    rw [s.p, s.q, show z (i+1) = z i by omega] at es
    have := F.stride
    omega

theorem edge_order {a b c d x y : ℕ} (e : F.Edge a b x) (f : F.Edge c d y)
    (ha : a < c) : x < y ∧ b ≤ d := by
  have hc := f.1
  have hp := F.p_mono (show a+1 ≤ c by omega) (by omega)
  have hx := e.2.2.1.2
  have hy := f.2.2.1.1
  refine ⟨by omega, ?_⟩
  by_contra hn
  have hb := e.2.1
  have hq := F.q_mono (show d+1 ≤ b by omega) (by omega)
  have := e.2.2.2.1
  have := f.2.2.2.2
  omega

theorem direction (h : F.First t) (ht : 2 ≤ t) (w : F.Trace t g z)
    (i : ℕ) (hi : i < t) : g (i+1) < g i ↔ g 1 < g 0 := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    have e := w.2.2 i (by omega)
    have f := w.2.2 (i+1) hi
    have a := distinct h ht w i (by omega)
    have b := distinct h ht w (i+1) hi
    rw [← ih (by omega)]
    constructor
    · intro hh
      by_contra hn
      have := (edge_order e f (by omega)).2
      omega
    · intro hh
      have := (edge_order f e hh).2
      omega

structure Path (F : Frame m r) (t : ℕ) where
  g : ℕ → ℕ
  z : ℕ → ℕ
  first : F.First t
  length : 2 ≤ t
  trace : F.Trace t g z
  dec : ∀ i < t, g (i+1) < g i
  maximal : ∀ g' z', F.Trace t g' z' → g' 1 < g' 0 → z' 1 ≤ z 1

theorem greatest {P : ℕ → Prop} {n : ℕ} (h : ∃ i, P i) (hb : ∀ i, P i → i ≤ n) :
    ∃ i, P i ∧ ∀ j, P j → j ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i, hi⟩ := h
    exact ⟨i, hi, fun j hj => le_trans (hb j hj) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases he : P (n+1)
    · exact ⟨n+1, he, hb⟩
    · apply ih
      intro i hi
      have := hb i hi
      by_contra hn
      exact he ((show i = n+1 by omega) ▸ hi)

theorem choose_path (h : F.First t) (ht : 2 ≤ t) (w : F.Trace t g z) (hd : g 1 < g 0) :
    Nonempty (Path F t) := by
  let P := fun x => ∃ a b, F.Trace t a b ∧ a 1 < a 0 ∧ b 1 = x
  have hb : ∀ i, P i → i ≤ m+r := by
    rintro _ ⟨a, b, hw, _, rfl⟩
    exact F.edge_bound (hw.2.2 0 (by omega))
  obtain ⟨_, ⟨a, b, hw, ha, rfl⟩, hm⟩ := greatest (P := P) ⟨_, g, z, w, hd, rfl⟩ hb
  exact ⟨⟨a, b, h, ht, hw, fun i hi => (direction h ht hw i hi).mpr ha,
    fun g' z' e d => hm _ ⟨_, _, e, d, rfl⟩⟩⟩


/-- There is no injection from [0,n] to [0,n). Remove the last input
and exchange its image with the last output for the induction step. -/
theorem crowded (n : ℕ) (f : ℕ → ℕ) (hb : ∀ i ≤ n, f i < n)
    (hin : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j) : False := by
  induction n generalizing f with
  | zero => exact Nat.not_lt_zero _ (hb 0 le_rfl)
  | succ n ih =>
    let b := fun i => if f i = n then f (n+1) else f i
    apply ih b
    · intro i hi
      have a := hb i (by omega)
      have c := hb (n+1) le_rfl
      have e := hin i (by omega) (n+1) le_rfl
      unfold b
      split <;> omega
    · intro i hi j hj he
      have a := hin i (by omega) (n+1) le_rfl
      have c := hin j (by omega) (n+1) le_rfl
      apply hin i (by omega) j (by omega)
      unfold b at he
      split at he <;> split at he <;> omega

theorem prefix_at (F : Frame m r) {x : ℕ} (hx : 1 ≤ x ∧ x ≤ m+r)
    (hl : F.pos x < m) : ∃ i, 1 ≤ i ∧ i ≤ m ∧ F.p i = x := by
  have hb : ∀ i, 1 ≤ i → i ≤ m → F.pos (F.p i) < m := by
    intro i hi hm
    have a := (real_ranks F hi hm).2
    have := pos_lt F a.1 a.2
    have := F.step i hi hm
    omega
  by_contra hn
  have miss : ∀ i, 1 ≤ i → i ≤ m → F.pos (F.p i) ≠ F.pos x := by
    intro i hi hm he
    exact hn ⟨i, hi, hm, pos_inj F (real_ranks F hi hm).1 hx he⟩
  apply crowded m (fun i => if i = 0 then F.pos x else F.pos (F.p i))
  · intro i hi
    split
    · exact hl
    · exact hb i (by omega) hi
  · intro i hi j hj he
    change (if i = 0 then F.pos x else F.pos (F.p i)) =
      (if j = 0 then F.pos x else F.pos (F.p j)) at he
    by_cases a : i = 0
    · by_cases b : j = 0
      · omega
      · rw [ite_eq_left a, ite_eq_right b] at he
        exact (miss j (by omega) hj he.symm).elim
    by_cases b : j = 0
    · rw [ite_eq_right a, ite_eq_left b] at he
      exact (miss i (by omega) hi he).elim
    rw [ite_eq_right a, ite_eq_right b] at he
    have e := pos_inj F (real_ranks F (by omega : 1 ≤ i) hi).1
      (real_ranks F (by omega : 1 ≤ j) hj).1 he
    rcases le_total i j with h | h
    · have := climb F.pinc h (by omega)
      omega
    · have := climb F.pinc h (by omega)
      omega

theorem suffix_at (F : Frame m r) {x : ℕ} (hx : 1 ≤ x ∧ x ≤ m+r)
    (hl : r ≤ F.pos x) : ∃ i, 1 ≤ i ∧ i ≤ m ∧ F.q i = x := by
  have := pos_lt F hx.1 hx.2
  exact prefix_at (dual F) hx (show m+r-1-F.pos x < m by omega)

theorem march_right (F : Frame m r) {i x : ℕ} (hi : i ≤ m) (hx : 1 ≤ x ∧ x ≤ m+r)
    (hp : F.p i < x) (hq : x ≤ F.q i) (n : ℕ) (hb : F.pos x + n*r < m+r) :
    i+n ≤ m := by
  induction n generalizing i x with
  | zero => exact hi
  | succ n ih =>
    rw [Nat.succ_mul] at hb
    obtain ⟨j, hj, hm, e⟩ := prefix_at F hx (by omega)
    have hij : i < j := by
      by_contra hn
      have := F.p_mono (show j ≤ i by omega) (by omega)
      omega
    have a := climb F.qinc (le_of_lt hij) (by omega)
    have b := F.step j hj hm
    rw [e] at b
    have := ih hm (real_ranks F hj hm).2 (by omega) le_rfl (by omega)
    omega

theorem march_left (F : Frame m r) {i x : ℕ} (hi : i ≤ m) (hx : 1 ≤ x ∧ x ≤ m+r)
    (hp : F.p i ≤ x) (hq : x < F.q i) (n : ℕ) (hb : n*r ≤ F.pos x) :
    n < i := by
  induction n generalizing i x with
  | zero =>
    by_contra hn
    rw [show i = 0 by omega, F.qzero] at hq
    omega
  | succ n ih =>
    rw [Nat.succ_mul] at hb
    obtain ⟨j, hj, hm, e⟩ := suffix_at F hx (by omega)
    have hij : j < i := by
      by_contra hn
      have := F.q_mono (show i ≤ j by omega) (by omega)
      omega
    have a := climb F.pinc (le_of_lt hij) (by omega)
    have b := F.step j hj hm
    rw [e] at b
    have := ih hm (real_ranks F hj hm).1 le_rfl (by omega) (by omega)
    omega

theorem rank_in_gap {s : ℕ → ℕ} (hs : ∀ i ≤ m, s i < s (i+1)) {a x : ℕ}
    (ha : a ≤ m) (hx : InGap s a x) {i : ℕ} (hi : i ≤ m) (he : s i = x) : i = a :=
  gap_unique hs hi ha ⟨le_of_eq he, by rw [← he]; exact hs i hi⟩ hx


namespace Path

variable (w : Path F t)

theorem joint {i : ℕ} (hi : 1 ≤ i) (hit : i < t) :
    Joint F (w.g i) (w.z (i+1)) (w.z i) := seam w.first w.trace hi hit

theorem drop {i : ℕ} (hi : 1 ≤ i) (hit : i < t) : w.z (i+1) < w.z i := by
  have e := incoming w.trace hi (le_of_lt hit)
  have d := w.dec (i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at d
  exact (edge_order (w.trace.2.2 i hit) e d).1

theorem no_loop {i x : ℕ} (hs : F.Starts i) (he : F.Ends i)
    (hp : InGap F.p i x) (hq : InGap F.q i x) (hw : Path F t) : False := by
  have := hw.length
  apply hw.first.2.2 1 (by omega) (by omega)
  refine ⟨fun _ => i, fun _ => x, hs, he, ?_⟩
  exact fun _ _ => ⟨hs.1, hs.1, hp, hq⟩

theorem start_gap : InGap F.p (w.g 0) (w.z 1) :=
  (w.trace.2.2 0 w.first.1).2.2.1

theorem end_gap : InGap F.q (w.g t) (w.z t) :=
  (incoming w.trace w.first.1 le_rfl).2.2.2

theorem top_sep : F.p (w.g 0+1) ≤ F.q (w.g 0) := by
  have ht := w.length
  have e := w.joint (i := 1) le_rfl (by omega)
  have a := w.trace.1.1
  have d := w.dec 0 w.first.1
  have b := climb F.qinc (le_of_lt d) (by omega)
  have c := w.start_gap.1
  have q := w.trace.1.2
  have eq : F.q (w.g (0+1)) = w.z 1 := e.q
  by_contra hn
  exact no_loop w.trace.1 ⟨a, by omega⟩
    (x := F.q (w.g 0)) ⟨by omega, by omega⟩ ⟨le_rfl, by omega⟩ w

theorem last_joint : Joint F (w.g (t-1)) (w.z t) (w.z (t-1)) := by
  have ht := w.length
  have e := w.joint (i := t-1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel w.first.1] at e

theorem last_dec : w.g t < w.g (t-1) := by
  have ht := w.length
  have d := w.dec (t-1) (by omega)
  rwa [Nat.sub_add_cancel w.first.1] at d

theorem bottom_sep : F.p (w.g t+1) ≤ F.q (w.g t) := by
  have d := w.last_dec
  have e := w.last_joint
  have a := w.trace.2.1.1
  have b := e.hi
  have c := F.p_mono (show w.g t+1 ≤ w.g (t-1) by omega) (by omega)
  have p := e.p
  have q := w.end_gap.2
  have u := w.trace.2.1.2
  by_contra hn
  exact no_loop ⟨a, by omega⟩ w.trace.2.1 (x := F.p (w.g t+1)-1)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ w

theorem start_real : w.g 0 < m := by
  have a := w.trace.1.1
  have b := w.top_sep
  have c := F.q_bounds (show w.g 0 ≤ m+1 by omega)
  by_contra hn
  rw [show w.g 0 = m by omega, F.ptop] at b
  rw [show w.g 0 = m by omega] at c
  omega

theorem end_real : 1 ≤ w.g t := by
  have a := w.bottom_sep
  have b := w.trace.2.1.2
  by_contra hn
  rw [show w.g t = 0 by omega, F.qzero] at a
  rw [show w.g t = 0 by omega] at b
  omega

theorem spread (k : ℕ) (h : k ≤ t) : w.g k+k ≤ w.g 0 := by
  induction k with
  | zero => exact le_rfl
  | succ i ih =>
    have := ih (by omega)
    have := w.dec i (by omega)
    omega

theorem interior_bounds {i : ℕ} (hl : w.g t < i) (hu : i ≤ w.g 0) :
    i+1 ≤ F.p i ∧ F.q i+1 ≤ i+r := by
  have a := w.start_real
  have b := w.trace.1.2
  have c := w.trace.2.1.2
  have d := F.p_bounds (show w.g t ≤ m+1 by omega)
  have e := F.q_bounds (show w.g 0+1 ≤ m+1 by omega)
  have f := climb F.pinc (show w.g t+1 ≤ i by omega) (by omega)
  have g := climb F.qinc hu (by omega)
  omega

theorem stride_three (hw : Path F t) : 3 ≤ r := by
  have ht := hw.length
  have d := hw.spread t le_rfl
  have e := hw.interior_bounds (i := hw.g t+1) (by omega) (by omega)
  have a := hw.bottom_sep
  have b := F.qinc (hw.g t) hw.trace.2.1.1
  omega

theorem tails (h : (t-1)*r < m) : t ≤ w.g t ∧ w.g 0+t ≤ m := by
  have a := w.start_real
  have b := w.trace.1.2
  have c := w.trace.2.1.2
  have d := w.top_sep
  have e := w.bottom_sep
  have f := w.trace.2.1.1
  have ht := w.length
  have hr := F.stride
  have u := F.q_bounds (show w.g 0+1 ≤ m+1 by omega)
  have v := F.p_bounds (show w.g t+1 ≤ m+1 by omega)
  constructor
  · let y := F.p (w.g t)+1
    have hy : 1 ≤ y ∧ y ≤ m+r := by unfold y; omega
    have miss : m ≤ F.pos y := by
      by_contra hn
      obtain ⟨i, _, hi, he⟩ := prefix_at F hy (by omega)
      have eq := rank_in_gap F.pinc f
        (show InGap F.p (w.g t) y from ⟨by unfold y; omega, by unfold y; omega⟩) hi he
      subst i
      unfold y at he
      omega
    have := march_left F f hy (by unfold y; omega) (by unfold y; omega) (t-1) (by omega)
    omega
  · let x := F.q (w.g 0)+1
    have hx : 1 ≤ x ∧ x ≤ m+r := by unfold x; omega
    have miss : F.pos x < r := by
      by_contra hn
      obtain ⟨i, _, hi, he⟩ := suffix_at F hx (by omega)
      have eq := rank_in_gap F.qinc w.trace.1.1
        (show InGap F.q (w.g 0) x from ⟨by unfold x; omega, by unfold x; omega⟩) hi he
      subst i
      unfold x at he
      omega
    have := march_right F (show w.g 0+1 ≤ m by omega) hx
      (by unfold x; omega) (by unfold x; omega) (t-1) (by omega)
    omega


/-- Both adjacent rows of cuts advance by the physical stride. -/
theorem span {i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    F.pos (w.z 1) = F.pos (w.z i)+(i-1)*r ∧
    F.pos (w.z 1+1) = F.pos (w.z i+1)+(i-1)*r := by
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have e := w.joint hi hit
    have u := e.hi
    have d := F.step (w.g i) e.lo (by omega)
    have f := F.step (w.g i+1) (by omega) (by omega)
    rw [e.p, e.q] at d
    rw [e.p', e.q'] at f
    rw [show i+1-1 = (i-1)+1 by omega, Nat.succ_mul]
    omega

theorem first_pair :
    (1 ≤ w.z 1 ∧ w.z 1 ≤ m+r) ∧ (1 ≤ w.z 1+1 ∧ w.z 1+1 ≤ m+r) := by
  have ht := w.length
  have e := w.joint (i := 1) le_rfl (by omega)
  have u := e.hi
  have a := (real_ranks F e.lo (by omega)).2
  have b := (real_ranks F (show 1 ≤ w.g 1+1 by omega) (by omega)).2
  rw [e.q] at a
  rw [e.q'] at b
  exact ⟨a, b⟩

theorem last_pair :
    (1 ≤ w.z t ∧ w.z t ≤ m+r) ∧ (1 ≤ w.z t+1 ∧ w.z t+1 ≤ m+r) := by
  have e := w.last_joint
  have u := e.hi
  have a := (real_ranks F e.lo (by omega)).1
  have b := (real_ranks F (show 1 ≤ w.g (t-1)+1 by omega) (by omega)).1
  rw [e.p] at a
  rw [e.p'] at b
  exact ⟨a, b⟩

theorem top_extension (he : F.p (w.g 0+1) = w.z 1+1) : F.pos (w.z 1+1) < m := by
  have a := w.start_real
  have b := (real_ranks F (show 1 ≤ w.g 0+1 by omega) (by omega)).2
  have := pos_lt F b.1 b.2
  have e := F.step (w.g 0+1) (by omega) (by omega)
  rw [he] at e
  omega

theorem low_extension (he : F.q (w.g t+1) = w.z t+1) : r ≤ F.pos (w.z t+1) := by
  have a := w.last_dec
  have b := w.last_joint.hi
  have e := F.step (w.g t+1) (by omega) (by omega)
  rw [he] at e
  omega

theorem predecessor (he : F.p (w.g t+1) = w.z t) : r ≤ F.pos (w.z t) := by
  have a := w.bottom_sep
  have b := w.end_gap.1
  have e := F.step (w.g t) w.end_real w.trace.2.1.1
  rw [show F.q (w.g t) = w.z t by omega] at e
  omega

theorem unit_drop {i : ℕ} (hi : 1 ≤ i) (hit : i < t) (he : w.z i = w.z (i+1)+1) :
    3*t+4 ≤ m := by
  have s := w.joint hi hit
  have hs := s.hi
  have d := F.step (w.g i+1) (by omega) (by omega)
  rw [s.p', s.q', ← he] at d
  obtain ⟨a, b⟩ := w.span hi (le_of_lt hit)
  obtain ⟨c, f⟩ := w.span w.first.1 le_rfl
  have h₁ : F.pos (w.z 1+1) = F.pos (w.z 1)+r := by omega
  have h₂ : F.pos (w.z t+1) = F.pos (w.z t)+r := by omega
  have up : F.pos (w.z 1+1) < m := by
    obtain ⟨x, y⟩ := w.first_pair
    have := pos_lt F y.1 y.2
    obtain ⟨j, hj, hm, hp⟩ := prefix_at F x (by omega)
    have eq := rank_in_gap F.pinc w.trace.1.1 w.start_gap hm hp
    have es := F.step j hj hm
    rw [hp] at es
    have eq' := pos_inj F (real_ranks F hj hm).2 y (by omega)
    rw [eq] at eq'
    have := w.top_sep
    have := w.start_gap.2
    exact w.top_extension (by omega)
  have down : r ≤ F.pos (w.z t) := by
    obtain ⟨x, y⟩ := w.last_pair
    obtain ⟨j, hj, hm, hq⟩ := suffix_at F y (by omega)
    have eq : j = w.g t+1 := by
      have u := w.end_gap.1
      have v := w.end_gap.2
      have l := w.last_dec
      have k := w.last_joint.hi
      apply rank_in_gap F.qinc (show w.g t+1 ≤ m by omega) _ hm hq
      have hle : w.g t < j := by
        by_contra hn
        have := F.q_mono (show j ≤ w.g t by omega) (by omega)
        omega
      have := F.q_mono (show w.g t+1 ≤ j by omega) (by omega)
      have := F.qinc (w.g t+1) (by omega)
      exact ⟨by omega, by omega⟩
    have es := F.step j hj hm
    rw [hq] at es
    have eq' := pos_inj F (real_ranks F hj hm).1 x (by omega)
    rw [eq] at eq'
    exact w.predecessor eq'
  have hmul := Nat.mul_le_mul_left (t-1) (stride_three w)
  have := stride_three w
  have := w.length
  omega


theorem assemble {n : ℕ} (hn : 0 < n) (b x : ℕ → ℕ)
    (ha : InGap F.p (w.g 0) (x 1)) (hc : InGap F.q (w.g t) (x n))
    (hj : ∀ i, 1 ≤ i → i < n →
      b i ≤ m ∧ InGap F.p (b i) (x (i+1)) ∧ InGap F.q (b i) (x i)) :
    ∃ a, F.Trace n a x ∧ a 0 = w.g 0 ∧ ∀ i, 1 ≤ i → i < n → a i = b i := by
  let a := fun i => if i = 0 then w.g 0 else if i = n then w.g t else b i
  have a0 : a 0 = w.g 0 := ite_eq_left rfl
  have an : a n = w.g t := by simp [a, Nat.ne_of_gt hn]
  have ai : ∀ i, 1 ≤ i → i < n → a i = b i := by
    intro i h k
    simp [a, show i ≠ 0 by omega, show i ≠ n by omega]
  refine ⟨a, ⟨?_, ?_, ?_⟩, a0, ai⟩
  · rw [a0]
    exact w.trace.1
  · rw [an]
    exact w.trace.2.1
  · intro i hi
    have p : a i ≤ m ∧ InGap F.p (a i) (x (i+1)) := by
      by_cases h : i = 0
      · subst i
        rw [a0]
        exact ⟨w.trace.1.1, ha⟩
      · rw [ai i (by omega) hi]
        have e := hj i (by omega) hi
        exact ⟨e.1, e.2.1⟩
    have q : a (i+1) ≤ m ∧ InGap F.q (a (i+1)) (x (i+1)) := by
      by_cases h : i+1 = n
      · rw [h, an]
        exact ⟨w.trace.2.1.1, hc⟩
      · rw [ai (i+1) (by omega) (by omega)]
        have e := hj (i+1) (by omega) (by omega)
        exact ⟨e.1, e.2.2⟩
    exact ⟨p.1, q.1, p.2, q.2⟩

theorem raised {i : ℕ} (hi : 1 ≤ i) (hit : i < t) :
    w.g i+1 ≤ m ∧ InGap F.p (w.g i+1) (w.z (i+1)+1) ∧
      InGap F.q (w.g i+1) (w.z i+1) := by
  have e := w.joint hi hit
  have h := e.hi
  have a := F.pinc (w.g i+1) (by omega)
  have b := F.qinc (w.g i+1) (by omega)
  rw [e.p'] at a
  rw [e.q'] at b
  exact ⟨by omega, ⟨le_of_eq e.p', a⟩, ⟨le_of_eq e.q', b⟩⟩

theorem lowered {i : ℕ} (hi : 1 ≤ i) (hit : i < t) :
    w.g i-1 ≤ m ∧ InGap F.p (w.g i-1) (w.z (i+1)-1) ∧
      InGap F.q (w.g i-1) (w.z i-1) := by
  have e := w.joint hi hit
  have h := e.hi
  have a := F.pinc (w.g i-1) (by omega)
  have b := F.qinc (w.g i-1) (by omega)
  rw [Nat.sub_add_cancel e.lo, e.p] at a
  rw [Nat.sub_add_cancel e.lo, e.q] at b
  unfold InGap
  rw [Nat.sub_add_cancel e.lo, e.p, e.q]
  exact ⟨by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem shortcut_high (ha : F.p (w.g 0) = w.z 2+1) : F.q (w.g t+1) = w.z t+1 := by
  have ht := w.length
  have a := w.end_gap.1
  have b := w.end_gap.2
  have c := F.pinc (w.g 0) w.trace.1.1
  by_contra hn
  apply w.first.2.2 (t-1) (by omega) (by omega)
  have last : InGap F.q (w.g t) (w.z (t-1+1)+1) := by
    rw [Nat.sub_add_cancel w.first.1]
    exact ⟨by omega, by omega⟩
  have start : InGap F.p (w.g 0) (w.z 2+1) := ⟨by omega, by omega⟩
  obtain ⟨g, h, _⟩ := w.assemble (n := t-1) (by omega)
    (fun i => w.g (i+1)+1) (fun i => w.z (i+1)+1) start last
    (fun i _ hi => w.raised (i := i+1) (by omega) (by omega))
  exact ⟨_, _, h⟩

theorem shortcut_low (hc : F.q (w.g t+1) = w.z (t-1)) : F.p (w.g 0) = w.z 1 := by
  have ht := w.length
  have a := w.start_gap.1
  have b := w.start_gap.2
  have c := F.qinc (w.g t) w.trace.2.1.1
  by_contra hn
  apply w.first.2.2 (t-1) (by omega) (by omega)
  have start : InGap F.p (w.g 0) (w.z 1-1) := ⟨by omega, by omega⟩
  have last : InGap F.q (w.g t) (w.z (t-1)-1) := ⟨by omega, by omega⟩
  obtain ⟨g, h, _⟩ := w.assemble (n := t-1) (by omega)
    (fun i => w.g i-1) (fun i => w.z i-1) start last
    (fun i hi hit => w.lowered hi (by omega))
  exact ⟨_, _, h⟩

theorem extra (hd : w.g 1+1 < w.g 0) : (t-1)*r < m := by
  have ht := w.length
  have sp := (w.span w.first.1 le_rfl).2
  by_cases hp : F.p (w.g 0+1) = w.z 1+1
  · have := w.top_extension hp
    omega
  by_cases hq : F.q (w.g t+1) = w.z t+1
  · have := w.low_extension hq
    have y := w.first_pair.2
    have := pos_lt F y.1 y.2
    omega
  obtain ⟨a, b⟩ := w.start_gap
  obtain ⟨c, d⟩ := w.end_gap
  have start : InGap F.p (w.g 0) (w.z 1+1) := ⟨by omega, by omega⟩
  have last : InGap F.q (w.g t) (w.z t+1) := ⟨by omega, by omega⟩
  obtain ⟨g, h, h0, hg⟩ := w.assemble w.first.1
    (fun i => w.g i+1) (fun i => w.z i+1) start last (fun _ hi hit => w.raised hi hit)
  have h1 : g 1 = w.g 1+1 := hg 1 le_rfl (by omega)
  have impossible : w.z 1+1 ≤ w.z 1 := w.maximal g (fun i => w.z i+1) h
    (by rw [h0, h1]; exact hd)
  omega


theorem high_case (ha : w.g 0 = w.g 1+1) (hd : w.z 2+2 ≤ w.z 1) : 4*t ≤ m := by
  have ht := w.length
  have e := w.joint (i := 1) le_rfl (by omega)
  have p : F.p (w.g 0) = w.z 2+1 := by rw [ha]; exact e.p'
  have q : F.q (w.g 0) = w.z 1+1 := by rw [ha]; exact e.q'
  have a := w.top_sep
  have b := w.start_gap.2
  have u := w.top_extension (by omega)
  have v := w.low_extension (w.shortcut_high p)
  have d := w.spread t le_rfl
  have h := w.interior_bounds (i := w.g 0) (by omega) le_rfl
  have hm := Nat.mul_le_mul_left (t-1) (show 4 ≤ r by omega)
  have s := (w.span w.first.1 le_rfl).2
  omega

theorem low_case (hc : w.g (t-1) = w.g t+1) (hd : w.z t+2 ≤ w.z (t-1)) : 4*t ≤ m := by
  have ht := w.length
  have p := w.last_joint.p
  have q := w.last_joint.q
  rw [hc] at p q
  have v := w.predecessor p
  have a := w.shortcut_low q
  have d := w.spread t le_rfl
  have h := w.interior_bounds (i := w.g t+1) (by omega) (by omega)
  have hm := Nat.mul_le_mul_left (t-1) (show 4 ≤ r by omega)
  have s := (w.span w.first.1 le_rfl).1
  have h0 : 1 ≤ w.g 0 := by omega
  have u := F.step (w.g 0) h0 w.trace.1.1
  rw [a] at u
  have y := (real_ranks F h0 w.trace.1.1).2
  have := pos_lt F y.1 y.2
  omega

theorem wide_case (ha : w.g 1+1 < w.g 0) (hc : w.g t+1 < w.g (t-1))
    (hd : ∀ i, 1 ≤ i → i < t → w.z (i+1)+2 ≤ w.z i) : 4*t ≤ m := by
  have ht := w.length
  have wide : ∀ i < t, w.g (i+1)+2 ≤ w.g i := by
    intro i hi
    by_cases h : i = 0
    · subst i
      exact ha
    by_cases he : i+1 = t
    · rw [he, show i = t-1 by omega]
      exact hc
    have a := (w.joint (i := i) (by omega) hi).q
    have b := (w.joint (i := i+1) (by omega) (by omega)).q'
    have d := w.dec i hi
    have k := hd i (by omega) hi
    by_contra hn
    rw [show w.g (i+1)+1 = w.g i by omega] at b
    omega
  have sum : ∀ k ≤ t, w.g k+2*k ≤ w.g 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have := ih (by omega)
      have := wide k (by omega)
      omega
  have := sum t le_rfl
  have := w.tails (w.extra ha)
  omega

theorem finish (w : Path F t) : 3*t+4 ≤ m ∨ 4*t ≤ m := by
  have ht := w.length
  by_cases h : ∃ i, 1 ≤ i ∧ i < t ∧ w.z i = w.z (i+1)+1
  · obtain ⟨i, hi, hit, he⟩ := h
    exact Or.inl (w.unit_drop hi hit he)
  right
  have hd : ∀ i, 1 ≤ i → i < t → w.z (i+1)+2 ≤ w.z i := by
    intro i hi hit
    have := w.drop hi hit
    by_contra hn
    exact h ⟨i, hi, hit, by omega⟩
  by_cases ha : w.g 0 = w.g 1+1
  · exact w.high_case ha (hd 1 le_rfl (by omega))
  by_cases hc : w.g (t-1) = w.g t+1
  · have a := hd (t-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel w.first.1] at a
    exact w.low_case hc a
  have a : w.g 1 < w.g 0 := w.dec 0 w.first.1
  have b := w.last_dec
  exact w.wide_case (by omega) (by omega) hd

end Path
end GapUpper

open GapUpper

theorem bounds {m r t : ℕ} (F : Frame m r) (h : F.First t) (ht : 2 ≤ t) :
    3*t+4 ≤ m ∨ 4*t ≤ m := by
  obtain ⟨g, z, w⟩ := h.2.1
  by_cases hd : g 1 < g 0
  · obtain ⟨p⟩ := choose_path h ht w hd
    exact p.finish
  have hn := (direction h ht w (t-1) (by omega)).not.mpr hd
  have he := distinct h ht w (t-1) (by omega)
  rw [Nat.sub_add_cancel h.1] at hn he
  have hi : g (t-1) < g t := by omega
  obtain ⟨p⟩ := choose_path (dual_first h) ht (reverse_trace w) hi
  exact p.finish

end PackingCutoff

#print axioms PackingCutoff.GapUpper.pos_lt
#print axioms PackingCutoff.GapUpper.pos_inj
#print axioms PackingCutoff.GapUpper.real_ranks
#print axioms PackingCutoff.GapUpper.reverse_trace
#print axioms PackingCutoff.GapUpper.dual_first
#print axioms PackingCutoff.GapUpper.incoming
#print axioms PackingCutoff.GapUpper.seam
#print axioms PackingCutoff.GapUpper.distinct
#print axioms PackingCutoff.GapUpper.edge_order
#print axioms PackingCutoff.GapUpper.direction
#print axioms PackingCutoff.GapUpper.greatest
#print axioms PackingCutoff.GapUpper.choose_path
#print axioms PackingCutoff.GapUpper.crowded
#print axioms PackingCutoff.GapUpper.prefix_at
#print axioms PackingCutoff.GapUpper.suffix_at
#print axioms PackingCutoff.GapUpper.march_right
#print axioms PackingCutoff.GapUpper.march_left
#print axioms PackingCutoff.GapUpper.rank_in_gap
#print axioms PackingCutoff.GapUpper.Path.joint
#print axioms PackingCutoff.GapUpper.Path.drop
#print axioms PackingCutoff.GapUpper.Path.no_loop
#print axioms PackingCutoff.GapUpper.Path.start_gap
#print axioms PackingCutoff.GapUpper.Path.end_gap
#print axioms PackingCutoff.GapUpper.Path.top_sep
#print axioms PackingCutoff.GapUpper.Path.last_joint
#print axioms PackingCutoff.GapUpper.Path.last_dec
#print axioms PackingCutoff.GapUpper.Path.bottom_sep
#print axioms PackingCutoff.GapUpper.Path.start_real
#print axioms PackingCutoff.GapUpper.Path.end_real
#print axioms PackingCutoff.GapUpper.Path.spread
#print axioms PackingCutoff.GapUpper.Path.interior_bounds
#print axioms PackingCutoff.GapUpper.Path.stride_three
#print axioms PackingCutoff.GapUpper.Path.tails
#print axioms PackingCutoff.GapUpper.Path.span
#print axioms PackingCutoff.GapUpper.Path.first_pair
#print axioms PackingCutoff.GapUpper.Path.last_pair
#print axioms PackingCutoff.GapUpper.Path.top_extension
#print axioms PackingCutoff.GapUpper.Path.low_extension
#print axioms PackingCutoff.GapUpper.Path.predecessor
#print axioms PackingCutoff.GapUpper.Path.unit_drop
#print axioms PackingCutoff.GapUpper.Path.assemble
#print axioms PackingCutoff.GapUpper.Path.raised
#print axioms PackingCutoff.GapUpper.Path.lowered
#print axioms PackingCutoff.GapUpper.Path.shortcut_high
#print axioms PackingCutoff.GapUpper.Path.shortcut_low
#print axioms PackingCutoff.GapUpper.Path.extra
#print axioms PackingCutoff.GapUpper.Path.high_case
#print axioms PackingCutoff.GapUpper.Path.low_case
#print axioms PackingCutoff.GapUpper.Path.wide_case
#print axioms PackingCutoff.GapUpper.Path.finish
#print axioms PackingCutoff.bounds
