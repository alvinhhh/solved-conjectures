import CatalanPaths
import CatalanCount

namespace CatalanPeaks

open List CatalanReturn

abbrev PeakFiber (n k d : ℕ) :=
  {x : PeakCode // weight x = n ∧ weakInside x = k ∧ strongInside x = d}

namespace PeakProduct

/-- The number of entries with zero second coordinate. -/
def zeros : Mountains → ℕ
  | [] => 0
  | (_, 0) :: w => zeros w + 1
  | (_, _ + 1) :: w => zeros w

/-- The number of entries with positive second coordinate. -/
def positives : Mountains → ℕ
  | [] => 0
  | (_, 0) :: w => positives w
  | (_, _ + 1) :: w => positives w + 1

theorem counts_length (w : Mountains) : zeros w + positives w = w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      rcases p with ⟨t, h⟩
      cases h <;> simp only [zeros, positives, List.length_cons] <;> omega

theorem zeros_sum (w : Mountains) :
    zeros w = (w.map fun p => if p.2 = 0 then 1 else 0).sum := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      rcases p with ⟨t, h⟩
      cases h <;> simp [zeros, ih, Nat.add_comm]

theorem weakInside_eq (w : Mountains) (s : ℕ) :
    weakInside (w, s) = zeros w := by
  simpa only [weakInside] using (zeros_sum w).symm

theorem strongInside_eq (w : Mountains) (s : ℕ) :
    strongInside (w, s) = positives w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      rcases p with ⟨t,h⟩
      cases h <;> simp [strongInside,positives] at ih ⊢ <;> omega

/-- Increment the first gap. The empty case is irrelevant for encoded gaps. -/
def bump : List ℕ → List ℕ
  | [] => []
  | a :: g => (a + 1) :: g

@[simp]
theorem bump_length (g : List ℕ) : (bump g).length = g.length := by
  cases g <;> rfl

theorem bump_sum (g : List ℕ) (hg : g ≠ []) : (bump g).sum = g.sum + 1 := by
  cases g with
  | nil => exact (hg rfl).elim
  | cons a g => simp [bump, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem bump_ne_nil (g : List ℕ) (hg : g ≠ []) : bump g ≠ [] := by
  cases g <;> simp_all [bump]

/-- Positive entries in each gap between successive zero markers. -/
def gaps : Mountains → List ℕ
  | [] => [0]
  | (_, 0) :: w => 0 :: gaps w
  | (_, _ + 1) :: w => bump (gaps w)

@[simp]
theorem gaps_ne_nil (w : Mountains) : gaps w ≠ [] := by
  induction w with
  | nil => simp [gaps]
  | cons p w ih =>
      rcases p with ⟨t, h⟩
      cases h with
      | zero => simp [gaps]
      | succ h => exact bump_ne_nil (gaps w) ih

theorem gaps_length (w : Mountains) : (gaps w).length = zeros w + 1 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      rcases p with ⟨t, h⟩
      cases h <;> simp only [gaps, zeros, List.length_cons, bump_length] <;> omega

theorem gaps_sum (w : Mountains) : (gaps w).sum = positives w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      rcases p with ⟨t, h⟩
      cases h with
      | zero => simpa only [gaps, positives, List.sum_cons, Nat.zero_add] using ih
      | succ h =>
          simp only [gaps, positives, bump_sum (gaps w) (gaps_ne_nil w), ih]

/-- Store `t` for `(t,0)`, store `t,h` for `(t,h+1)`, and finally store `s`. -/
def extras : Mountains → ℕ → List ℕ
  | [], s => [s]
  | (t, 0) :: w, s => t :: extras w s
  | (t, h + 1) :: w, s => t :: h :: extras w s

theorem extras_length (w : Mountains) (s : ℕ) :
    (extras w s).length = zeros w + 2 * positives w + 1 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
      rcases p with ⟨t, h⟩
      cases h <;>
        simp only [extras, zeros, positives, List.length_cons] <;> omega

theorem extras_mass (w : Mountains) (s : ℕ) :
    (extras w s).sum + (extras w s).length = weight (w, s) := by
  induction w with
  | nil => simp [extras, weight, ups, downs]
  | cons p w ih =>
      rcases p with ⟨t, h⟩
      cases h <;>
        simp [extras, weight, ups, downs] at ih ⊢ <;> omega

def prepend (p : ℕ × ℕ) (x : PeakCode) : PeakCode := (p :: x.1, x.2)

/-- Decode by consuming one payload value at a zero marker and two at a
positive entry. The unmatched cases make this a total function. -/
def unpack : List ℕ → List ℕ → PeakCode
  | [], _ => ([], 0)
  | 0 :: [], l => ([], l.headD 0)
  | 0 :: _ :: _, [] => ([], 0)
  | 0 :: a :: g, t :: l => prepend (t, 0) (unpack (a :: g) l)
  | (_ + 1) :: _, [] => ([], 0)
  | (_ + 1) :: _, [_] => ([], 0)
  | (a + 1) :: g, t :: h :: l => prepend (t, h + 1) (unpack (a :: g) l)
termination_by _ l => l.length
decreasing_by all_goals simp_wf

theorem unpack_zero (g l : List ℕ) (t : ℕ) (hg : g ≠ []) :
    unpack (0 :: g) (t :: l) = prepend (t, 0) (unpack g l) := by
  cases g with
  | nil => exact (hg rfl).elim
  | cons a g => simp only [unpack]

theorem unpack_bump (g l : List ℕ) (t h : ℕ) (hg : g ≠ []) :
    unpack (bump g) (t :: h :: l) = prepend (t, h + 1) (unpack g l) := by
  cases g with
  | nil => exact (hg rfl).elim
  | cons a g => simp only [bump, unpack]

theorem unpack_pack (w : Mountains) (s : ℕ) :
    unpack (gaps w) (extras w s) = (w, s) := by
  induction w with
  | nil => simp [gaps, extras, unpack]
  | cons p w ih =>
      rcases p with ⟨t, h⟩
      cases h with
      | zero =>
          rw [gaps, extras, unpack_zero (gaps w) (extras w s) t (gaps_ne_nil w), ih]
          rfl
      | succ h =>
          rw [gaps, extras,
            unpack_bump (gaps w) (extras w s) t h (gaps_ne_nil w), ih]
          rfl

/-- A nonempty gap list needs exactly `length + 2 * sum` payload values. -/
theorem pack_unpack (g l : List ℕ) (hg : g ≠ [])
    (hlen : l.length = g.length + 2 * g.sum) :
    gaps (unpack g l).1 = g ∧ extras (unpack g l).1 (unpack g l).2 = l := by
  have aux : ∀ m : ℕ, ∀ g l : List ℕ,
      l.length = m → g ≠ [] → l.length = g.length + 2 * g.sum →
      gaps (unpack g l).1 = g ∧ extras (unpack g l).1 (unpack g l).2 = l := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro g l hm hg hlen
        cases g with
        | nil => exact (hg rfl).elim
        | cons a g =>
            cases a with
            | zero =>
                cases g with
                | nil =>
                    have hl : l.length = 1 := by simpa using hlen
                    cases l with
                    | nil => simp at hl
                    | cons s l =>
                        cases l with
                        | nil => simp [unpack, gaps, extras]
                        | cons t l => simp only [List.length_cons] at hl; omega
                | cons a g =>
                    cases l with
                    | nil =>
                        simp only [List.length_nil, List.length_cons,
                          List.sum_cons, Nat.zero_add] at hlen
                        omega
                    | cons t l =>
                        have hsmall : l.length < m := by
                          simp only [List.length_cons] at hm
                          omega
                        have htail : l.length = (a :: g).length + 2 * (a :: g).sum := by
                          simp only [List.length_cons, List.sum_cons, Nat.zero_add] at hlen ⊢
                          omega
                        obtain ⟨hg', hl'⟩ :=
                          ih l.length hsmall (a :: g) l rfl (by simp) htail
                        simp only [unpack, prepend, gaps, extras]
                        exact ⟨congrArg (fun z => 0 :: z) hg',
                          congrArg (fun z => t :: z) hl'⟩
            | succ a =>
                cases l with
                | nil =>
                    simp only [List.length_nil, List.length_cons, List.sum_cons] at hlen
                    omega
                | cons t l =>
                    cases l with
                    | nil =>
                        simp only [List.length_nil, List.length_cons, List.sum_cons] at hlen
                        omega
                    | cons h l =>
                        have hsmall : l.length < m := by
                          simp only [List.length_cons] at hm
                          omega
                        have htail : l.length = (a :: g).length + 2 * (a :: g).sum := by
                          simp only [List.length_cons, List.sum_cons] at hlen ⊢
                          omega
                        obtain ⟨hg', hl'⟩ :=
                          ih l.length hsmall (a :: g) l rfl (by simp) htail
                        simp only [unpack, prepend, gaps, extras]
                        constructor
                        · rw [hg']; rfl
                        · rw [hl']
  exact aux l.length g l rfl hg hlen

theorem product_shape (n k d : ℕ)
    (g : RunExtras (k + d + 1) (k + 1))
    (l : RunExtras n (k + 2 * d + 1)) :
    g.val ≠ [] ∧ l.val.length = g.val.length + 2 * g.val.sum := by
  have hgl := g.property.1
  have hgm := g.property.2
  have hll := l.property.1
  constructor
  · intro he
    rw [he] at hgl
    simp only [List.length_nil] at hgl
    omega
  · omega

def toProduct (n k d : ℕ) (x : PeakFiber n k d) :
    RunExtras (k + d + 1) (k + 1) × RunExtras n (k + 2 * d + 1) := by
  rcases x with ⟨⟨w, s⟩, hw, hk, hd⟩
  have hz : zeros w = k := (weakInside_eq w s).symm.trans hk
  have hp : positives w = d := (strongInside_eq w s).symm.trans hd
  refine (⟨gaps w, ?_⟩, ⟨extras w s, ?_⟩)
  · constructor
    · rw [gaps_length, hz]
    · rw [gaps_sum, gaps_length, hz, hp]
      omega
  · constructor
    · rw [extras_length, hz, hp]
    · exact (extras_mass w s).trans hw

theorem unpack_fiber (n k d : ℕ)
    (g : RunExtras (k + d + 1) (k + 1))
    (l : RunExtras n (k + 2 * d + 1)) :
    weight (unpack g.val l.val) = n ∧
      weakInside (unpack g.val l.val) = k ∧
      strongInside (unpack g.val l.val) = d := by
  obtain ⟨hg, hlen⟩ := product_shape n k d g l
  obtain ⟨hg', hl'⟩ := pack_unpack g.val l.val hg hlen
  have hgl := g.property.1
  have hgm := g.property.2
  have hlm := l.property.2
  have hz := gaps_length (unpack g.val l.val).1
  have hp := gaps_sum (unpack g.val l.val).1
  rw [hg'] at hz hp
  have hw := extras_mass (unpack g.val l.val).1 (unpack g.val l.val).2
  rw [hl'] at hw
  have hk := weakInside_eq (unpack g.val l.val).1 (unpack g.val l.val).2
  have hd := strongInside_eq (unpack g.val l.val).1 (unpack g.val l.val).2
  exact ⟨hw.symm.trans hlm, hk.trans (Nat.succ.inj (hz.symm.trans hgl)),
    hd.trans (hp.symm.trans (by omega))⟩

def fromProduct (n k d : ℕ)
    (y : RunExtras (k + d + 1) (k + 1) × RunExtras n (k + 2 * d + 1)) :
    PeakFiber n k d :=
  ⟨unpack y.1.val y.2.val, unpack_fiber n k d y.1 y.2⟩

theorem from_to (n k d : ℕ) (x : PeakFiber n k d) :
    fromProduct n k d (toProduct n k d x) = x := by
  rcases x with ⟨⟨w, s⟩, hx⟩
  apply Subtype.ext
  change unpack (gaps w) (extras w s) = (w, s)
  exact unpack_pack w s

theorem to_from (n k d : ℕ)
    (y : RunExtras (k + d + 1) (k + 1) × RunExtras n (k + 2 * d + 1)) :
    toProduct n k d (fromProduct n k d y) = y := by
  obtain ⟨hg, hlen⟩ := product_shape n k d y.1 y.2
  obtain ⟨hg', hl'⟩ := pack_unpack y.1.val y.2.val hg hlen
  apply Prod.ext
  · apply Subtype.ext
    change gaps (unpack y.1.val y.2.val).1 = y.1.val
    exact hg'
  · apply Subtype.ext
    change extras (unpack y.1.val y.2.val).1 (unpack y.1.val y.2.val).2 = y.2.val
    exact hl'

end PeakProduct

/-- Gap sizes and numeric extras give independent weak compositions. -/
def peakFiberEquiv (n k d : ℕ) :
    PeakFiber n k d ≃
      RunExtras (k + d + 1) (k + 1) × RunExtras n (k + 2 * d + 1) where
  toFun := PeakProduct.toProduct n k d
  invFun := PeakProduct.fromProduct n k d
  left_inv := PeakProduct.from_to n k d
  right_inv := PeakProduct.to_from n k d

instance peakFiberFinite (n k d : ℕ) : Finite (PeakFiber n k d) :=
  Finite.of_equiv
    (RunExtras (k + d + 1) (k + 1) × RunExtras n (k + 2 * d + 1))
    (peakFiberEquiv n k d).symm

theorem peakFiber_card (n k d : ℕ) (hn : 1 ≤ n) :
    Nat.card (PeakFiber n k d) = Nat.choose (k + d) d * Nat.choose (n - 1) (k + 2 * d) := by
  classical
  let : Fintype (PeakFiber n k d) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr (peakFiberEquiv n k d), Fintype.card_prod,
    runExtras_card (k + d + 1) (k + 1) (by omega) (by omega),
    runExtras_card n (k + 2 * d + 1) hn (by omega)]
  have hkd : k + d + 1 - 1 = k + d := by omega
  have hk : k + 1 - 1 = k := by omega
  have hkd' : k + 2 * d + 1 - 1 = k + 2 * d := by omega
  rw [hkd, hk, hkd']
  have hsymm : Nat.choose (k + d) k = Nat.choose (k + d) d := by
    simpa using (Nat.choose_symm (by omega : d ≤ k + d))
  rw [hsymm]


def pathsByCode (n k d : ℕ) : PeakPaths n k d ≃ PeakFiber n k d where
  toFun p := by
    have hp := p.property
    have h : close (unclose p.val) = p.val := close_unclose hp.1
    have u := close_ups (unclose p.val)
    have w := close_weak (unclose p.val)
    have l := close_length (unclose p.val)
    rw [h,hp.2.1] at u
    rw [h,hp.2.2.1] at w
    rw [h,hp.2.2.2] at l
    exact ⟨unclose p.val,u.symm,by omega,by omega⟩
  invFun x := by
    obtain ⟨hw,hk,hd⟩ := x.property
    exact ⟨close x.val,close_valid _,(close_ups _).trans hw,by rw [close_weak,hk],
      by rw [close_length,hk,hd]; omega⟩
  left_inv p := Subtype.ext (close_unclose p.property.1)
  right_inv x := Subtype.ext (unclose_close x.val)

def wordsByCode (n k d : ℕ) : PeakWords n k d ≃ PeakFiber n k d :=
  (last_descent_bijection n k d).trans (pathsByCode n k d)

theorem peakPaths_finite (n k d : ℕ) : Finite (PeakPaths n k d) :=
  Finite.of_equiv _ (pathsByCode n k d).symm

theorem peakWords_finite (n k d : ℕ) : Finite (PeakWords n k d) :=
  Finite.of_equiv _ (wordsByCode n k d).symm

theorem path_count (n k d : ℕ) (hn : 1 ≤ n) :
    Nat.card (PeakPaths n k d) = Nat.choose (k+d) d * Nat.choose (n-1) (k+2*d) :=
  (Nat.card_congr (pathsByCode n k d)).trans (peakFiber_card n k d hn)

theorem word_count (n k d : ℕ) (hn : 1 ≤ n) :
    Nat.card (PeakWords n k d) = Nat.choose (k+d) d * Nat.choose (n-1) (k+2*d) :=
  (Nat.card_congr (wordsByCode n k d)).trans (peakFiber_card n k d hn)

end CatalanPeaks
