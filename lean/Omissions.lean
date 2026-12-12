import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Basic

/-!
A negative answer to Problem 3.4 of Lee, O'Neill and Van Over, arXiv:1712.06741.
Natural numbers include zero. A set of lengths ignores order and multiplicity
of the different factorizations giving the same length.
-/

namespace Omissions

/-- Exactly k summands from A, with repetitions allowed, summing to n. -/
inductive Sum (A : Set ℕ) : ℕ → ℕ → Prop where
  | zero : Sum A 0 0
  | add {k n x} : x ∈ A → Sum A k n → Sum A (k + 1) (x + n)

def generated (A : Set ℕ) : Set ℕ := {n | ∃ k, Sum A k n}

def atom (T : Set ℕ) : Set ℕ :=
  {n | n ∈ T ∧ n ≠ 0 ∧ ∀ x ∈ T, ∀ y ∈ T, n = x + y → x = 0 ∨ y = 0}

def lengths (T : Set ℕ) (n : ℕ) : Set ℕ := {k | Sum (atom T) k n}

def system (T : Set ℕ) : Set (Set ℕ) := {L | ∃ n ∈ T, lengths T n = L}

def Numerical (T : Set ℕ) : Prop :=
  0 ∈ T ∧ (∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) ∧ ∃ b, ∀ n ≥ b, n ∈ T

def progression (a d w : ℕ) (G : Set ℕ) : Set ℕ :=
  {x | ∃ i ≤ w, i ∉ G ∧ x = a + i * d}

def omitted (a d w : ℕ) (G : Set ℕ) := generated (progression a d w G)

def interior (w : ℕ) : Set ℕ := {i | 1 ≤ i ∧ i < w}

def good (a d w : ℕ) : Set (Set ℕ) :=
  {G | G ⊆ interior w ∧ system (omitted a d w G) = system (omitted a d w ∅)}

def G' : Set ℕ := {i | 3 ≤ i ∧ i ≤ 10}
def G : Set ℕ := {i | i ∈ G' ∨ i = 12}

def fromList (l : List ℕ) : Set ℕ := {x | x ∈ l}
def small := fromList [22,23,24,33,35,36]
def restored := fromList [22,23,24,33,34,35,36]
def full : Set ℕ := {x | 22 ≤ x ∧ x ≤ 36}

theorem indices : G ⊆ interior 14 ∧ G' ⊂ G := by
  rw [Set.ssubset_def]
  refine ⟨?_, fun _ h => Or.inl h, fun h => ?_⟩
  · intro i hi
    simp [G, G', interior] at *
    omega
  · have ha := h (show 12 ∈ G from Or.inr rfl)
    change 3 ≤ 12 ∧ 12 ≤ 10 at ha
    omega

theorem index_small : progression 22 1 14 G = small := by
  apply Set.ext
  intro x
  simp [progression, G, G', small, fromList]
  constructor
  · rintro ⟨i, hi, h, rfl⟩
    omega
  · intro h
    exact ⟨x - 22, by omega⟩

theorem index_restored : progression 22 1 14 G' = restored := by
  apply Set.ext
  intro x
  simp [progression, G', restored, fromList]
  constructor
  · rintro ⟨i, hi, h, rfl⟩
    omega
  · intro h
    exact ⟨x - 22, by omega⟩

theorem index_full : progression 22 1 14 ∅ = full := by
  apply Set.ext
  intro x
  simp [progression, full]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨x - 22, by omega⟩

variable {A B : Set ℕ} {k n x y : ℕ}

theorem Sum.mono (h : A ⊆ B) (s : Sum A k n) : Sum B k n := by
  induction s with
  | zero => exact .zero
  | add hx _ ih => exact .add (h hx) ih

theorem Sum.bounds (h : A ⊆ full) (s : Sum A k n) : 22*k ≤ n ∧ n ≤ 36*k := by
  induction s with
  | zero => simp
  | add hx _ ih =>
    obtain ⟨hl, hu⟩ := h hx
    omega

theorem generated_add (hx : x ∈ generated A) (hy : y ∈ generated A) :
    x + y ∈ generated A := by
  obtain ⟨k, s⟩ := hx
  induction s with
  | zero => simpa using hy
  | add ha _ ih =>
    obtain ⟨j, hj⟩ := ih
    rw [Nat.add_assoc]
    exact ⟨j + 1, .add ha hj⟩

theorem generator_mem (hx : x ∈ A) : x ∈ generated A :=
  ⟨1, Sum.add hx .zero⟩

theorem lower (h : A ⊆ full) (hx : x ∈ generated A) : x = 0 ∨ 22 ≤ x := by
  obtain ⟨k, s⟩ := hx
  have := s.bounds h
  omega

/-- Every generator is below twice the minimum. Every longer nonempty
sum decomposes into the first summand and the remaining summands. -/
theorem atoms (h : A ⊆ full) : atom (generated A) = A := by
  apply Set.ext
  intro n
  constructor
  · rintro ⟨⟨k, s⟩, hn, irr⟩
    cases s with
    | zero => contradiction
    | @add k m x hx s =>
      have hxpos := (h hx).1
      rcases irr x (generator_mem hx) m ⟨k, s⟩ rfl with he | he
      · omega
      · simpa [he] using hx
  · intro hn
    obtain ⟨hl, hu⟩ := h hn
    refine ⟨generator_mem hn, by omega, ?_⟩
    intro x hx y hy he
    have := lower h hx
    have := lower h hy
    omega

/-! A finite sumset certificate. Bit n of a row encodes membership of n.
Shifting a row adds one fixed summand to every represented number. -/

def shifts (r : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (r <<< a) ||| shifts r l

def row (l : List ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => shifts (row l k) l

theorem shifts_spec (l : List ℕ) (r n : ℕ) :
    (shifts r l).testBit n = true ↔ ∃ a ∈ l, a ≤ n ∧ r.testBit (n-a) = true := by
  induction l with
  | nil => simp [shifts]
  | cons a l ih =>
    simp only [shifts, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨b,hb,hr⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr hb, hr⟩
    · rintro ⟨b, rfl | hb, hr⟩
      · exact Or.inl hr
      · exact Or.inr ⟨b, hb, hr⟩

theorem row_spec (l : List ℕ) (k n : ℕ) :
    Sum (fromList l) k n ↔ (row l k).testBit n = true := by
  induction k generalizing n with
  | zero =>
    rw [row, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · intro s
      cases s
      rfl
    · rintro rfl
      exact .zero
  | succ k ih =>
    rw [row, shifts_spec]
    constructor
    · intro s
      cases s with
      | @add _ m x hx hm =>
        exact ⟨x, hx, by omega, by simpa using (ih m).mp hm⟩
    · rintro ⟨x, hx, le, hr⟩
      have s := Sum.add (A := fromList l) (x := x) hx ((ih _).mpr hr)
      rwa [Nat.add_sub_of_le le] at s

def spanBits (lo hi : ℕ) : ℕ := (2^(hi+1-lo) - 1) <<< lo

theorem span_spec (lo hi n : ℕ) :
    (spanBits lo hi).testBit n = true ↔ lo ≤ n ∧ n ≤ hi := by
  simp only [spanBits, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem six : Sum small 6 n ↔ 132 ≤ n ∧ n ≤ 216 := by
  rw [small, row_spec, show row [22,23,24,33,35,36] 6 = spanBits 132 216 by decide,
    span_spec]

theorem five : Sum small 5 n ↔ 110 ≤ n ∧ n ≤ 180 := by
  rw [small, row_spec, show row [22,23,24,33,35,36] 5 = spanBits 110 180 by decide,
    span_spec]

theorem four : Sum small 4 n ↔
    (88 ≤ n ∧ n ≤ 96) ∨ (99 ≤ n ∧ n ≤ 108) ∨
    (110 ≤ n ∧ n ≤ 132) ∨ (134 ≤ n ∧ n ≤ 144) := by
  rw [small, row_spec, show row [22,23,24,33,35,36] 4 =
    spanBits 88 96 ||| spanBits 99 108 ||| spanBits 110 132 ||| spanBits 134 144 by decide]
  simp only [Nat.testBit_or, Bool.or_eq_true, span_spec, or_assoc]

theorem restored_four : Sum restored 4 n ↔
    (88 ≤ n ∧ n ≤ 96) ∨ (99 ≤ n ∧ n ≤ 108) ∨ (110 ≤ n ∧ n ≤ 144) := by
  rw [restored, row_spec, show row [22,23,24,33,34,35,36] 4 =
    spanBits 88 96 ||| spanBits 99 108 ||| spanBits 110 144 by decide]
  simp only [Nat.testBit_or, Bool.or_eq_true, span_spec, or_assoc]

theorem restored_three : Sum restored 3 n ↔
    (66 ≤ n ∧ n ≤ 72) ∨ (77 ≤ n ∧ n ≤ 84) ∨
    (88 ≤ n ∧ n ≤ 96) ∨ (99 ≤ n ∧ n ≤ 108) := by
  rw [restored, row_spec, show row [22,23,24,33,34,35,36] 3 =
    spanBits 66 72 ||| spanBits 77 84 ||| spanBits 88 96 ||| spanBits 99 108 by decide]
  simp only [Nat.testBit_or, Bool.or_eq_true, span_spec, or_assoc]

/-- From the sixth row on, the translates of each interval by 22 and 36 overlap. -/
theorem interval (hk : 6 ≤ k) (hn : 22*k ≤ n ∧ n ≤ 36*k) : Sum small k n := by
  induction k, hk using Nat.le_induction generalizing n with
  | base => exact six.mpr hn
  | succ k hk ih =>
    by_cases ht : n ≤ 36*k + 22
    · have s := Sum.add (show 22 ∈ small by simp [small, fromList])
        (ih (n := n-22) (by omega))
      rwa [Nat.add_sub_of_le (show 22 ≤ n by omega)] at s
    · have s := Sum.add (show 36 ∈ small by simp [small, fromList])
        (ih (n := n-36) (by omega))
      rwa [Nat.add_sub_of_le (show 36 ≤ n by omega)] at s

/-- All three generator sets lie between the two extremes. -/
def Between (A : Set ℕ) := small ⊆ A ∧ A ⊆ full

theorem small_full : small ⊆ full := by
  intro x hx
  simp [small, fromList] at hx
  change 22 ≤ x ∧ x ≤ 36
  omega

theorem small_ok : Between small := ⟨fun _ h => h, small_full⟩
theorem full_ok : Between full := ⟨small_full, fun _ h => h⟩
theorem restored_ok : Between restored := by
  constructor <;> intro x hx <;> simp [small, restored, full, fromList] at * <;> omega

theorem numerical (h : Between A) : Numerical (generated A) := by
  refine ⟨⟨0, .zero⟩, fun _ hx _ hy => generated_add hx hy, 132, ?_⟩
  intro n hn
  exact ⟨n/22, (interval (k := n/22) (n := n) (by omega) (by omega)).mono h.1⟩

/-- For any n ≥ 145 every arithmetically possible length occurs. -/
theorem tail_spec (h : Between A) (hn : 145 ≤ n) :
    Sum A k n ↔ 22*k ≤ n ∧ n ≤ 36*k := by
  refine ⟨Sum.bounds h.2, fun hb => Sum.mono h.1 ?_⟩
  by_cases hk : k = 5
  · subst k
    exact five.mpr hb
  · exact interval (by omega) hb

def spec (A : Set ℕ) (n : ℕ) : Set ℕ := {k | Sum A k n}

theorem mem_system (h : Between A) (L : Set ℕ) :
    L ∈ system (generated A) ↔ L.Nonempty ∧ ∃ n, spec A n = L := by
  change (∃ n ∈ generated A, {k | Sum (atom (generated A)) k n} = L) ↔ _
  rw [atoms h.2]
  constructor
  · rintro ⟨n, ⟨k, s⟩, rfl⟩
    exact ⟨⟨k, s⟩, n, rfl⟩
  · rintro ⟨⟨k, hk⟩, n, rfl⟩
    exact ⟨n, ⟨k, hk⟩, rfl⟩

theorem small_single : spec small 100 = {4} := by
  have noThree : ¬ Sum small 3 100 := by
    rw [small, row_spec]
    decide
  apply Set.ext
  intro k
  change Sum small k 100 ↔ k = 4
  constructor
  · intro s
    have := s.bounds small_full
    have : k ≠ 3 := by rintro rfl; exact noThree s
    omega
  · rintro rfl
    exact four.mpr (by omega)

theorem full_single : spec full 109 = {4} := by
  apply Set.ext
  intro k
  change Sum full k 109 ↔ k = 4
  constructor
  · intro s
    have := s.bounds full_ok.2
    omega
  · rintro rfl
    exact Sum.add (show 22 ∈ full by simp [full])
      (.add (show 22 ∈ full by simp [full]) (.add (show 29 ∈ full by simp [full])
        (.add (show 36 ∈ full by simp [full]) .zero)))

theorem restored_not_single (n : ℕ) : spec restored n ≠ {4} := by
  intro he
  have s : Sum restored 4 n := by
    change 4 ∈ spec restored n
    rw [he]
    exact rfl
  have other : Sum restored 3 n ∨ Sum restored 5 n := by
    rw [restored_four] at s
    by_cases hn : n < 110
    · exact Or.inl (restored_three.mpr (by omega))
    · exact Or.inr (((five (n := n)).mpr (by omega)).mono restored_ok.1)
  change 3 ∈ spec restored n ∨ 5 ∈ spec restored n at other
  rw [he] at other
  change 3 = 4 ∨ 5 = 4 at other
  omega

/-- Transfer a length set to a witness m where every length allowed by
the size bounds already occurs using only the six common generators. -/
private theorem match_at (b : Between B) (m : ℕ)
    (upper : ∀ k, Sum A k n → 22*k ≤ m ∧ m ≤ 36*k)
    (lower : ∀ k, 22*k ≤ m ∧ m ≤ 36*k → Sum A k n ∧ Sum small k m) :
    ∃ m, spec B m = spec A n := by
  refine ⟨m, Set.ext (fun k => ?_)⟩
  change Sum B k m ↔ Sum A k n
  exact ⟨fun s => (lower k (s.bounds b.2)).1,
    fun s => (lower k (upper k s)).2.mono b.1⟩

private theorem short (a : Between A) (b : Between B) (hn : n < 110)
    (nonempty : (spec A n).Nonempty) (hne : spec A n ≠ {4}) :
    ∃ m, spec B m = spec A n := by
  by_cases h3 : Sum A 3 n
  · have b3 := h3.bounds a.2
    by_cases h2 : Sum A 2 n
    · have b2 := h2.bounds a.2
      apply match_at b 66
      · intro k s
        have := s.bounds a.2
        omega
      · intro k hk
        obtain rfl | rfl : k = 2 ∨ k = 3 := by omega
        · exact ⟨h2, by rw [small, row_spec]; decide⟩
        · exact ⟨h3, by rw [small, row_spec]; decide⟩
    by_cases h4 : Sum A 4 n
    · have b4 := h4.bounds a.2
      apply match_at b 88
      · intro k s
        have := s.bounds a.2
        omega
      · intro k hk
        obtain rfl | rfl : k = 3 ∨ k = 4 := by omega
        · exact ⟨h3, by rw [small, row_spec]; decide⟩
        · exact ⟨h4, four.mpr (by omega)⟩
    · apply match_at b 77
      · intro k s
        have := s.bounds a.2
        have hk2 : k ≠ 2 := by rintro rfl; exact h2 s
        have hk4 : k ≠ 4 := by rintro rfl; exact h4 s
        omega
      · intro k hk
        obtain rfl : k = 3 := by omega
        exact ⟨h3, by rw [small, row_spec]; decide⟩
  have h4 : ¬ Sum A 4 n := by
    intro s4
    have b4 := s4.bounds a.2
    apply hne
    apply Set.ext
    intro k
    change Sum A k n ↔ k = 4
    constructor
    · intro s
      have := s.bounds a.2
      have hk3 : k ≠ 3 := by rintro rfl; exact h3 s
      omega
    · rintro rfl
      exact s4
  have low (k) (s : Sum A k n) : k ≤ 2 := by
    have := s.bounds a.2
    have hk3 : k ≠ 3 := by rintro rfl; exact h3 s
    have hk4 : k ≠ 4 := by rintro rfl; exact h4 s
    omega
  obtain ⟨j, hj⟩ := nonempty
  change Sum A j n at hj
  have bj := hj.bounds a.2
  have lj := low j hj
  apply match_at b (22*j)
  · intro k s
    have := s.bounds a.2
    have := low k s
    omega
  · intro k hk
    obtain rfl : k = j := by omega
    refine ⟨hj, ?_⟩
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals rw [small, row_spec]; decide

private theorem middle (a : Between A) (b : Between B) (hl : 110 ≤ n) (hu : n ≤ 144) :
    ∃ m, spec B m = spec A n := by
  have h5 : Sum A 5 n := ((five (n := n)).mpr (by omega)).mono a.1
  by_cases hn : n < 132
  · have h4 : Sum A 4 n := ((four (n := n)).mpr (by omega)).mono a.1
    apply match_at b 110
    · intro k s
      have := s.bounds a.2
      omega
    · intro k hk
      obtain rfl | rfl : k = 4 ∨ k = 5 := by omega
      · exact ⟨h4, four.mpr (by omega)⟩
      · exact ⟨h5, five.mpr (by omega)⟩
  have h6 : Sum A 6 n := ((six (n := n)).mpr (by omega)).mono a.1
  by_cases h4 : Sum A 4 n
  · apply match_at b 132
    · intro k s
      have := s.bounds a.2
      omega
    · intro k hk
      obtain rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 := by omega
      · exact ⟨h4, four.mpr (by omega)⟩
      · exact ⟨h5, five.mpr (by omega)⟩
      · exact ⟨h6, six.mpr (by omega)⟩
  · apply match_at b 145
    · intro k s
      have := s.bounds a.2
      have hk4 : k ≠ 4 := by rintro rfl; exact h4 s
      omega
    · intro k hk
      obtain rfl | rfl : k = 5 ∨ k = 6 := by omega
      · exact ⟨h5, five.mpr (by omega)⟩
      · exact ⟨h6, six.mpr (by omega)⟩

theorem transfer (a : Between A) (b : Between B) {L : Set ℕ}
    (h : L ∈ system (generated A)) (hne : L ≠ {4}) : L ∈ system (generated B) := by
  obtain ⟨ne, n, rfl⟩ := (mem_system a L).mp h
  refine (mem_system b _).mpr ⟨ne, ?_⟩
  by_cases lo : n < 110
  · exact short a b lo ne hne
  by_cases hi : n ≤ 144
  · exact middle a b (by omega) hi
  · refine ⟨n, Set.ext (fun k => ?_)⟩
    exact (tail_spec b (by omega)).trans (tail_spec a (by omega)).symm

theorem full_four_mem : ({4} : Set ℕ) ∈ system (generated full) :=
  (mem_system full_ok _).mpr ⟨⟨4, rfl⟩, 109, full_single⟩

theorem same_system : system (generated small) = system (generated full) := by
  apply Set.ext
  intro L
  by_cases he : L = {4}
  · subst L
    exact iff_of_true ((mem_system small_ok _).mpr ⟨⟨4, rfl⟩, 100, small_single⟩) full_four_mem
  · exact ⟨fun h => transfer small_ok full_ok h he, fun h => transfer full_ok small_ok h he⟩

theorem restored_system : system (generated restored) =
    {L | L ∈ system (generated full) ∧ L ≠ {4}} := by
  apply Set.ext
  intro L
  constructor
  · intro h
    obtain ⟨_, n, he⟩ := (mem_system restored_ok L).mp h
    have hne : L ≠ {4} := fun hl => restored_not_single n (he.trans hl)
    exact ⟨transfer restored_ok full_ok h hne, hne⟩
  · rintro ⟨h, hne⟩
    exact transfer full_ok restored_ok h hne

theorem valid_monoids :
    ∀ H ∈ ({G, G', ∅} : Set (Set ℕ)),
      Numerical (omitted 22 1 14 H) ∧ atom (omitted 22 1 14 H) = progression 22 1 14 H := by
  intro H h
  have b : Between (progression 22 1 14 H) := by
    change H = G ∨ H = G' ∨ H = ∅ at h
    rcases h with rfl | rfl | rfl
    · rw [index_small]
      exact small_ok
    · rw [index_restored]
      exact restored_ok
    · rw [index_full]
      exact full_ok
  exact ⟨numerical b, atoms b.2⟩

/-- The specified pair of omissions violates closure even for a strict
subset obtained by restoring only index 12. -/
theorem counterexample :
    G' ⊂ G ∧ G ∈ good 22 1 14 ∧ G' ∉ good 22 1 14 := by
  refine ⟨indices.2, ⟨indices.1, ?_⟩, ?_⟩
  · unfold omitted
    rw [index_small, index_full, same_system]
  · intro h
    have he := h.2
    unfold omitted at he
    rw [index_restored, index_full, restored_system] at he
    have bad := full_four_mem
    rw [← he] at bad
    exact bad.2 rfl

/-- Negation of the universal assertion in Problem 3.4. -/
theorem problem_3_4 :
    ¬ (∀ a d w : ℕ, 0 < a → 0 < d → 4 ≤ w → Nat.gcd a d = 1 → w < a →
        ∀ J ∈ good a d w, ∀ H ⊆ J, H ∈ good a d w) := by
  intro closed
  exact counterexample.2.2 (closed 22 1 14 (by decide) (by decide) (by decide)
    (by decide) (by decide) G counterexample.2.1 G' (Set.ssubset_def.mp counterexample.1).1)

/-- Coefficients away from F are ignored. -/
theorem counts {A : Set ℕ} (F : Finset ℕ) (e : ∀ x, x ∈ A ↔ x ∈ F) (k n : ℕ) :
    Sum A k n ↔ ∃ z : ℕ → ℕ, (∑ x ∈ F, z x) = k ∧ (∑ x ∈ F, z x * x) = n := by
  constructor
  · intro s
    induction s with
    | zero => exact ⟨fun _ => 0, by simp, by simp⟩
    | @add k n x hx _ ih =>
      obtain ⟨z, hk, hn⟩ := ih
      have hf := (e x).mp hx
      refine ⟨fun y => z y + if y = x then 1 else 0, ?_, ?_⟩
      · simp [Finset.sum_add_distrib, hk, hf]
      · simp [Nat.add_mul, Finset.sum_add_distrib, hn, hf, ite_mul, Nat.add_comm]
  · rintro ⟨z, rfl, rfl⟩
    have build (D : Finset ℕ) (h : ∀ x ∈ D, x ∈ A) :
        Sum A (∑ x ∈ D, z x) (∑ x ∈ D, z x * x) := by
      induction D using Finset.induction_on with
      | empty => simpa using (Sum.zero (A := A))
      | @insert x D hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        have step := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
        have mem := h x (Finset.mem_insert_self x D)
        generalize z x = r
        induction r with
        | zero => simpa using step
        | succ r ih' =>
          rw [Nat.succ_add, Nat.succ_mul, Nat.add_comm (r*x) x, Nat.add_assoc]
          exact Sum.add mem ih'
    exact build F (fun x hx => (e x).mpr hx)

/-- A length-four factorization can be the only length precisely at 100. -/
theorem unique_four (n : ℕ) : spec small n = {4} ↔ n = 100 := by
  refine ⟨fun he => ?_, fun h => h.symm ▸ small_single⟩
  have h4 : Sum small 4 n := by
    change 4 ∈ spec small n
    rw [he]
    exact rfl
  have h3 : ¬ Sum small 3 n := by
    change 3 ∉ spec small n
    rw [he]
    decide
  have h5 : ¬ Sum small 5 n := by
    change 5 ∉ spec small n
    rw [he]
    decide
  rw [four] at h4
  rw [five] at h5
  rw [small, row_spec, show row [22,23,24,33,35,36] 3 =
    spanBits 66 72 ||| spanBits 77 84 ||| spanBits 88 96 ||| spanBits 99 99 |||
      spanBits 101 108 by decide] at h3
  simp only [Nat.testBit_or, Bool.or_eq_true, span_spec] at h3
  omega

/-- All arithmetic hypotheses and all three numerical monoids in one statement. -/
theorem admissible_failure :
    ∃ (a d w : ℕ) (J H : Set ℕ),
      0 < a ∧ 0 < d ∧ 4 ≤ w ∧ w < a ∧ Nat.gcd a d = 1 ∧
      H ⊂ J ∧ J ⊆ interior w ∧
      (∀ K ∈ ({J, H, ∅} : Set (Set ℕ)),
        Numerical (omitted a d w K) ∧
        atom (omitted a d w K) = progression a d w K) ∧
      system (omitted a d w J) = system (omitted a d w ∅) ∧
      system (omitted a d w H) ≠ system (omitted a d w ∅) := by
  refine ⟨22, 1, 14, G, G', by decide, by decide, by decide, by decide,
    by decide, indices.2, indices.1, valid_monoids, counterexample.2.1.2, ?_⟩
  intro he
  exact counterexample.2.2 ⟨fun _ h => indices.1 (Or.inl h), he⟩

#print axioms counts
#print axioms unique_four
#print axioms admissible_failure
#print axioms valid_monoids
#print axioms interval
#print axioms same_system
#print axioms restored_system
#print axioms counterexample
#print axioms problem_3_4

end Omissions
