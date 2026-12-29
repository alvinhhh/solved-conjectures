import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Range

/-! Subgroups of the cyclic group of order n are represented by their indices.
The image in the quotient of order d consists of the residues of the list modulo d.
An edge d → e is strict precisely when e < d and e divides d. -/

namespace HallSeries

def Preserves (a : List ℕ) (d e : ℕ) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, x % e = y % e → x % d = y % d

def Period (a : List ℕ) (d h : ℕ) : Prop :=
  ∀ x ∈ a, ∃ y ∈ a, (x+h) % d = y % d

def Stabilizer (a : List ℕ) (d f : ℕ) : Prop :=
  ∀ h ∈ List.range d, Period a d h ↔ f ∣ h

def Full (a : List ℕ) (d : ℕ) : Prop :=
  ∀ h ∈ List.range d, ∃ y ∈ a, h = y % d

instance (a : List ℕ) (d e : ℕ) : Decidable (Preserves a d e) := by
  unfold Preserves
  infer_instance

instance (a : List ℕ) (d e : ℕ) : Decidable (Period a d e) := by
  unfold Period
  infer_instance

instance (a : List ℕ) (d f : ℕ) : Decidable (Stabilizer a d f) := by
  unfold Stabilizer
  infer_instance

instance (a : List ℕ) (d : ℕ) : Decidable (Full a d) := by
  unfold Full
  infer_instance

/-- A list omits its initial index. The final pair can end in 1,1.
Injection gives both the difference condition and the equality of image sizes. -/
inductive Series (a : List ℕ) : ℕ → List ℕ → Prop where
  | last {d e : ℕ} (lt : e < d) (dvd : e ∣ d) (pos : 0 < e)
      (inj : Preserves a d e) (per : Period a e 1) (full : Full a e) :
      Series a d [e,1]
  | more {d e f : ℕ} {l : List ℕ} (lt : e < d) (dvd : e ∣ d)
      (lt' : f < e) (dvd' : f ∣ e) (inj : Preserves a d e)
      (per : Period a e f) (rest : Series a f l) :
      Series a d (e :: f :: l)

def Gap (n k : ℕ) : Prop := n = 2^k ∨ 3 * 2^k ≤ 2*n

theorem next_gap {d e k : ℕ} (lt : e < d) (dvd : e ∣ d) (g : Gap e k) :
    Gap d (k+1) := by
  obtain ⟨r,rfl⟩ := dvd
  have hr : 2 ≤ r := by
    by_contra! hr
    have := Nat.mul_le_mul_left e (show r ≤ 1 by omega)
    rw [Nat.mul_one] at this
    omega
  have low := Nat.mul_le_mul_left e hr
  unfold Gap at *
  rw [Nat.pow_succ]
  rcases g with h | h
  · by_cases c : r = 2
    · left
      rw [c,h]
    · have := Nat.mul_le_mul_left e (show 3 ≤ r by omega)
      right
      omega
  · right
    omega

theorem last_proper {a : List ℕ} {d e : ℕ} (hz : 0 ∈ a) (ho : 1 ∈ a)
    (lt : e < d) (pos : 0 < e) (inj : Preserves a d e) : 1 < e := by
  by_contra! h
  have he : e = 1 := by omega
  subst e
  have hh := inj 0 hz 1 ho (by decide)
  rw [Nat.zero_mod,Nat.mod_eq_of_lt lt] at hh
  contradiction

theorem Series.gap {a : List ℕ} {n : ℕ} {l : List ℕ}
    (s : Series a n l) (hz : 0 ∈ a) (ho : 1 ∈ a) : Gap n l.length := by
  induction s with
  | last lt dvd pos inj _ _ =>
    exact next_gap lt dvd (next_gap (last_proper hz ho lt pos inj) (Nat.one_dvd _)
      (show Gap 1 0 from Or.inl rfl))
  | more lt dvd lt' dvd' _ _ _ ih =>
    exact next_gap lt dvd (next_gap lt' dvd' ih)

theorem Series.even_length {a : List ℕ} {n : ℕ} {l : List ℕ}
    (s : Series a n l) : l.length % 2 = 0 := by
  induction s with
  | last => simp
  | more _ _ _ _ _ _ _ ih =>
    simp only [List.length_cons]
    omega

theorem bound72 {a : List ℕ} {l : List ℕ} (s : Series a 72 l)
    (hz : 0 ∈ a) (ho : 1 ∈ a) : l.length ≤ 4 := by
  have h := s.even_length
  by_contra! h'
  have lo := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 6 ≤ l.length by omega)
  have hi := s.gap hz ho
  unfold Gap at hi
  change 64 ≤ 2^l.length at lo
  by_cases he : l.length = 6
  · rw [he] at hi
    revert hi
    decide
  · have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 7 ≤ l.length by omega)
    change 128 ≤ 2^l.length at hh
    omega

end HallSeries
