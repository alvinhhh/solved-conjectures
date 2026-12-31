import Init

/-!
The three-block witness for six elements.
See Reperta Laboratory and Jehu Lara, The pairwise independent correlation
gap for five elements, Theorem 3 and Table 1, with k = 3, l = 2, i = 0, j = 1.
-/

namespace GapSixSharp

inductive Site where
  | a | b | c | d | e | w
  deriving DecidableEq

abbrev State := Site → Bool
abbrev Obs := State → Nat

def bits (a b c d e w : Bool) : State
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .w => w

theorem bits_id (s : State) :
    bits (s .a) (s .b) (s .c) (s .d) (s .e) (s .w) = s := by
  funext i
  cases i <;> rfl

def sub (s t : State) : Prop := ∀ i, s i = true → t i = true
def join (s t : State) : State := fun i => s i || t i
def meet (s t : State) : State := fun i => s i && t i

def plus (f g : Obs) : Obs := fun s => f s + g s
def times (n : Nat) (f : Obs) : Obs := fun s => n * f s
def fixed (n : Nat) : Obs := fun _ => n
def single (i : Site) : Obs := fun s => (s i).toNat
def pair (i j : Site) : Obs := fun s => (s i && s j).toNat

def Admissible (f : Obs) : Prop :=
  (∀ s, 0 ≤ f s) ∧
  (∀ s t, sub s t → f s ≤ f t) ∧
  (∀ s t, f (join s t) + f (meet s t) ≤ f s + f t)

def touch (i j : Site) (s : State) : Bool := (s i || s j) || s .w
def hit (i j : Site) : Obs := fun s => (touch i j s).toNat

def coverage : Obs :=
  plus (plus (hit .a .d) (hit .a .e))
    (plus (plus (hit .b .d) (hit .b .e)) (plus (hit .c .d) (hit .c .e)))

theorem hit_mono (i j : Site) (s t : State) (h : sub s t) : hit i j s ≤ hit i j t := by
  have hst : touch i j s = true → touch i j t = true := by
    simp only [touch, Bool.or_eq_true]
    exact Or.imp (Or.imp (h i) (h j)) (h .w)
  unfold hit
  cases hs : touch i j s with
  | false => exact Nat.zero_le _
  | true => simp [hst hs]

theorem hit_admissible (i j : Site) : Admissible (hit i j) := by
  refine ⟨fun _ => Nat.zero_le _, hit_mono i j, ?_⟩
  intro s t
  have hs := hit_mono i j (meet s t) s (by
    intro k h
    simp only [meet, Bool.and_eq_true] at h
    exact h.1)
  have ht := hit_mono i j (meet s t) t (by
    intro k h
    simp only [meet, Bool.and_eq_true] at h
    exact h.2)
  have hu : touch i j (join s t) = (touch i j s || touch i j t) := by
    unfold touch join
    cases s i <;> cases s j <;> cases s .w <;>
      cases t i <;> cases t j <;> cases t .w <;> rfl
  unfold hit at hs ht ⊢
  rw [hu]
  have hbits : ∀ x y z : Bool, z.toNat ≤ x.toNat → z.toNat ≤ y.toNat →
      (x || y).toNat + z.toNat ≤ x.toNat + y.toNat := by
    intro x y z
    cases x <;> cases y <;> cases z <;> decide
  exact hbits (touch i j s) (touch i j t) (touch i j (meet s t)) hs ht

theorem admissible_plus {f g : Obs} (hf : Admissible f) (hg : Admissible g) :
    Admissible (plus f g) := by
  refine ⟨fun _ => Nat.zero_le _, fun s t h => Nat.add_le_add (hf.2.1 s t h) (hg.2.1 s t h), ?_⟩
  intro s t
  have h := hf.2.2 s t
  have k := hg.2.2 s t
  unfold plus
  omega

theorem coverage_admissible : Admissible coverage :=
  admissible_plus (admissible_plus (hit_admissible _ _) (hit_admissible _ _))
    (admissible_plus (admissible_plus (hit_admissible _ _) (hit_admissible _ _))
      (admissible_plus (hit_admissible _ _) (hit_admissible _ _)))

theorem coverage_le (s : State) : coverage s ≤ 6 := by
  exact coverage_admissible.2.1 s (fun _ => true) (fun _ _ => rfl)

def marg : Site → Nat
  | .a | .b | .c => 99
  | .d | .e => 95
  | .w => 117

/- Expectations can be multiplied by a common positive mass. All comparisons
   are homogeneous, and the range need not have rational-valued elements. -/
variable {R : Type} [Add R] [LE R]

structure Law (E : Obs → R) : Prop where
  add : ∀ f g, E (plus f g) = E f + E g
  mono : ∀ {f g : Obs}, (∀ s, f s ≤ g s) → E f ≤ E g
  cancel : ∀ x y z : R, x + z ≤ y + z → x ≤ y
  unscale : ∀ (n : Nat) (f g : Obs), 0 < n → E (times n f) ≤ E (times n g) → E f ≤ E g
  positive : ¬ E (fixed 1) ≤ E (fixed 0)

def Marginals (E : Obs → R) : Prop :=
  ∀ i, E (times 311 (single i)) = E (fixed (marg i))

/-- A mean with denominator 311². -/
def Mean (E : Obs → R) (f : Obs) (a : Nat) : Prop :=
  E (times 96721 f) = E (fixed a)

def Pairwise (E : Obs → R) : Prop :=
  ∀ i j, i ≠ j → Mean E (pair i j) (marg i * marg j)

variable {E : Obs → R}

theorem scale_eq (L : Law E) {f : Obs} {a : Nat} (h : E f = E (fixed a)) (n : Nat) :
    E (times n f) = E (fixed (n * a)) := by
  induction n with
  | zero =>
    have h0 : times 0 f = fixed 0 := by funext s; simp [times, fixed]
    rw [h0, Nat.zero_mul]
  | succ n ih =>
    have h1 : times (n+1) f = plus (times n f) f := by
      funext s
      exact Nat.succ_mul n (f s)
    rw [h1, L.add, ih, h, ← L.add, Nat.succ_mul] <;> rfl

theorem scale_swap (m n : Nat) (f : Obs) :
    times m (times n f) = times n (times m f) := by
  funext s
  exact Nat.mul_left_comm m n (f s)

theorem mean_single (L : Law E) (M : Marginals E) (i : Site) :
    Mean E (single i) (311 * marg i) := by
  have h := scale_eq L (M i) 311
  have he : times 311 (times 311 (single i)) = times 96721 (single i) := by
    funext s
    exact (Nat.mul_assoc 311 311 (single i s)).symm
  rw [he] at h
  exact h

theorem mean_plus (L : Law E) {f g : Obs} {a b : Nat}
    (hf : Mean E f a) (hg : Mean E g b) : Mean E (plus f g) (a+b) := by
  have he : times 96721 (plus f g) = plus (times 96721 f) (times 96721 g) := by
    funext s
    exact Nat.mul_add _ (f s) (g s)
  unfold Mean at hf hg ⊢
  rw [he, L.add, hf, hg, ← L.add] <;> rfl

theorem mean_times (L : Law E) (k : Nat) {f : Obs} {a : Nat} (hf : Mean E f a) :
    Mean E (times k f) (k*a) := by
  unfold Mean
  rw [scale_swap]
  exact scale_eq L hf k

/- Moving the negative coefficients of the quadratic to the left gives
   2 f + AB + 3 Aw + 4 Bw ≤ 1 + 3 A + 5 B + 11 w + C(A,2) + C(B,2). -/
def positivePart : Obs :=
  plus (fixed 1)
    (plus (times 3 (plus (single .a) (plus (single .b) (single .c))))
      (plus (times 5 (plus (single .d) (single .e)))
        (plus (times 11 (single .w))
          (plus (plus (pair .a .b) (plus (pair .a .c) (pair .b .c))) (pair .d .e)))))

def negativePart : Obs :=
  plus (plus (plus (pair .a .d) (pair .a .e))
          (plus (plus (pair .b .d) (pair .b .e)) (plus (pair .c .d) (pair .c .e))))
    (plus (times 3 (plus (pair .a .w) (plus (pair .b .w) (pair .c .w))))
      (times 4 (plus (pair .d .w) (pair .e .w))))

theorem quadratic_bound (s : State) :
    2 * coverage s + negativePart s ≤ positivePart s := by
  have h : ∀ a b c d e w : Bool,
      2 * coverage (bits a b c d e w) + negativePart (bits a b c d e w) ≤
        positivePart (bits a b c d e w) := by
    intro a b c d e w
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases w <;> decide
  rw [← bits_id s]
  exact h _ _ _ _ _ _

theorem positive_mean (L : Law E) (M : Marginals E) (P : Pairwise E) :
    Mean E positivePart 1107957 := by
  have u := mean_plus L (mean_single L M .a) (mean_plus L (mean_single L M .b) (mean_single L M .c))
  have v := mean_plus L (mean_single L M .d) (mean_single L M .e)
  have uu := mean_plus L (P .a .b (by decide))
    (mean_plus L (P .a .c (by decide)) (P .b .c (by decide)))
  have one : Mean E (fixed 1) 96721 := rfl
  have h := mean_plus L one
    (mean_plus L (mean_times L 3 u)
      (mean_plus L (mean_times L 5 v)
        (mean_plus L (mean_times L 11 (mean_single L M .w))
          (mean_plus L uu (P .d .e (by decide))))))
  exact h

theorem negative_mean (L : Law E) (P : Pairwise E) :
    Mean E negativePart 249597 := by
  have uv := mean_plus L (mean_plus L (P .a .d (by decide)) (P .a .e (by decide)))
    (mean_plus L (mean_plus L (P .b .d (by decide)) (P .b .e (by decide)))
      (mean_plus L (P .c .d (by decide)) (P .c .e (by decide))))
  have uw := mean_plus L (P .a .w (by decide))
    (mean_plus L (P .b .w (by decide)) (P .c .w (by decide)))
  have vw := mean_plus L (P .d .w (by decide)) (P .e .w (by decide))
  have h := mean_plus L uv (mean_plus L (mean_times L 3 uw) (mean_times L 4 vw))
  exact h

theorem unrestricted_bound (L : Law E) : E coverage ≤ E (fixed 6) :=
  L.mono coverage_le

theorem scale_quadratic (f n p : Nat) (h : 2 * f + n ≤ p) :
    622 * (311 * f) + 96721 * n ≤ 96721 * p := by
  have k := Nat.mul_le_mul_left 96721 h
  rw [Nat.mul_add, ← Nat.mul_assoc 96721 2 f] at k
  rw [← Nat.mul_assoc 622 311 f]
  exact k

theorem dual_constant :
    plus (times 622 (fixed 1380)) (fixed 249597) = fixed 1107957 := by
  funext s
  change 622 * 1380 + 249597 = (1107957 : Nat)
  decide

theorem pairwise_bound (L : Law E) (M : Marginals E) (P : Pairwise E) :
    E (times 311 coverage) ≤ E (fixed 1380) := by
  have hp := positive_mean L M P
  have hn := negative_mean L P
  unfold Mean at hp hn
  have h : E (plus (times 622 (times 311 coverage)) (times 96721 negativePart)) ≤
      E (times 96721 positivePart) := by
    apply L.mono
    intro s
    exact scale_quadratic (coverage s) (negativePart s) (positivePart s) (quadratic_bound s)
  rw [L.add, hn, hp] at h
  apply L.unscale 622 _ _ (by decide)
  apply L.cancel _ _ (E (fixed 249597))
  rw [← L.add (times 622 (fixed 1380)) (fixed 249597), dual_constant]
  exact h

/-- A finite table stores the numerator of each atom's probability. -/
abbrev Table := List (Nat × State)

def total : Table → Obs → Nat
  | [], _ => 0
  | (n,s) :: xs, f => n * f s + total xs f

theorem total_add (xs : Table) (f g : Obs) :
    total xs (plus f g) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨n,s⟩
    simp only [total, ih]
    unfold plus
    rw [Nat.mul_add]
    omega

theorem total_mono (xs : Table) {f g : Obs} (h : ∀ s, f s ≤ g s) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rcases x with ⟨n,s⟩
    exact Nat.add_le_add (Nat.mul_le_mul_left n (h s)) ih

theorem total_times (xs : Table) (n : Nat) (f : Obs) :
    total xs (times n f) = n * total xs f := by
  induction xs with
  | nil => exact (Nat.mul_zero n).symm
  | cons x xs ih =>
    rcases x with ⟨m,s⟩
    simp only [total, ih]
    unfold times
    rw [Nat.mul_add, Nat.mul_left_comm m n]

theorem total_fixed (xs : Table) (n : Nat) :
    total xs (fixed n) = n * total xs (fixed 1) := by
  have he : fixed n = times n (fixed 1) := by
    funext s
    exact (Nat.mul_one n).symm
  rw [he, total_times]

theorem total_law (xs : Table) (h : 0 < total xs (fixed 1)) : Law (total xs) where
  add := total_add xs
  mono := total_mono xs
  cancel := fun _ _ _ hle => Nat.le_of_add_le_add_right hle
  unscale := by
    intro n f g hn hle
    rw [total_times, total_times] at hle
    exact Nat.le_of_mul_le_mul_left hle hn
  positive := by
    rw [total_fixed xs 0, Nat.zero_mul]
    exact Nat.not_le_of_gt h

/-- Denominator 6 · 311². The three whole blocks have probabilities
    99/311, 95/311 and 117/311. -/
def target : Table :=
  [(184734, bits true true true false false false),
   (177270, bits false false false true true false),
   (218322, bits false false false false false true)]

/-- The same denominator, with mass uniform within each block-count class.
    For w absent the total number selected is one or two. For w present
    the difference of the first two block counts is zero or one. -/
def optimizer : Table :=
  [(8576, bits true false false false false false),
   (8576, bits false true false false false false),
   (8576, bits false false true false false false),
   (65706, bits false false false true false false),
   (65706, bits false false false false true false),
   (38372, bits true true false false false false),
   (38372, bits true false true false false false),
   (38372, bits false true true false false false),
   (14958, bits true false false true false false),
   (14958, bits true false false false true false),
   (14958, bits false true false true false false),
   (14958, bits false true false false true false),
   (14958, bits false false true true false false),
   (14958, bits false false true false true false),
   (67554, bits false false false false false true),
   (23846, bits true false false false false true),
   (23846, bits false true false false false true),
   (23846, bits false false true false false true),
   (4180, bits true false false true false true),
   (4180, bits true false false false true true),
   (4180, bits false true false true false true),
   (4180, bits false true false false true true),
   (4180, bits false false true true false true),
   (4180, bits false false true false true true),
   (16858, bits true true false true true true),
   (16858, bits true false true true true true),
   (16858, bits false true true true true true),
   (3576, bits true true true true true true)]

theorem target_mass : total target (fixed 1) = 580326 := by decide

theorem target_marginals : Marginals (total target) := by
  intro i
  cases i <;> decide

theorem target_value : total target coverage = 6 * 580326 := by decide

theorem optimizer_mass : total optimizer (fixed 1) = 580326 := by decide

theorem optimizer_marginals : Marginals (total optimizer) := by
  intro i
  cases i <;> decide

theorem optimizer_pairwise : Pairwise (total optimizer) := by
  intro i j
  unfold Mean
  cases i <;> cases j <;> decide

theorem optimizer_value : 311 * total optimizer coverage = 1380 * 580326 := by decide

theorem exact_ratio :
    0 < total optimizer coverage ∧
    230 * total target coverage = 311 * total optimizer coverage := by
  rw [target_value, optimizer_value]
  decide

/-- The two tables attain the unrestricted and pairwise bounds respectively.
    They have the same positive total mass, so their ratio is unchanged by
    normalization. The two bounds hold for every positive linear expectation. -/
theorem gap_six_witness :
    Admissible coverage ∧
    Law (total target) ∧ Marginals (total target) ∧
    Law (total optimizer) ∧ Marginals (total optimizer) ∧ Pairwise (total optimizer) ∧
    total target (fixed 1) = total optimizer (fixed 1) ∧
    total target coverage = 6 * total target (fixed 1) ∧
    311 * total optimizer coverage = 1380 * total optimizer (fixed 1) ∧
    0 < total optimizer coverage ∧
    230 * total target coverage = 311 * total optimizer coverage ∧
    (∀ (T : Type) [Add T] [LE T] (F : Obs → T), Law F → F coverage ≤ F (fixed 6)) ∧
    (∀ (T : Type) [Add T] [LE T] (F : Obs → T), Law F → Marginals F → Pairwise F →
      F (times 311 coverage) ≤ F (fixed 1380)) := by
  refine ⟨coverage_admissible, total_law target ?_, target_marginals,
    total_law optimizer ?_, optimizer_marginals, optimizer_pairwise,
    target_mass.trans optimizer_mass.symm, ?_, ?_, exact_ratio.1, exact_ratio.2, ?_, ?_⟩
  · rw [target_mass]
    decide
  · rw [optimizer_mass]
    decide
  · rw [target_mass]
    exact target_value
  · rw [optimizer_mass]
    exact optimizer_value
  · intro T _ _ F L
    exact unrestricted_bound L
  · intro T _ _ F L M P
    exact pairwise_bound L M P

end GapSixSharp
