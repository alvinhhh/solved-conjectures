import WordCode

namespace WordsLower
open List

def z (d : ℕ) : Fin (d+1) := ⟨d, by omega⟩
def cell (d T i N : ℕ) : List (Fin (d+1)) :=
  (if i = 0 then replicate T 0 ++ [z d] else [⟨min i d, by omega⟩]) ++ replicate N (z d)

def out (d T N : ℕ) := asRun T ++ bs T (d + N*d)

def chunk (d T i : ℕ) (g : List ℕ) := g.flatMap (cell d T i)
def emit (d T : ℕ) (g : List ℕ) := g.flatMap (out d T)

@[simp] theorem code_z {d : ℕ} (hd : 0 < d) (T : ℕ) :
    code d T (z d) = bs T d := by simp [code, z, hd.ne']

theorem encode_z {d : ℕ} (hd : 0 < d) (T N : ℕ) :
    (replicate N (z d)).flatMap (code d T) = bs T (N*d) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [replicate_succ, flatMap_cons, code_z hd, ih, Nat.succ_mul, Nat.add_comm, bs_add]

theorem encode_x (d T N : ℕ) :
    (replicate N 0).flatMap (code d T) = asRun N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [replicate_succ, flatMap_cons, ih]
    simp [code, asRun, replicate_succ]

theorem encode_cell {d i : ℕ} (hd : 0 < d) (hi : i < d) (T N : ℕ) :
    (cell d T i N).flatMap (code d T) ++ bs T i = bs T i ++ out d T N := by
  unfold cell out
  rw [flatMap_append, encode_z hd]
  split
  · rename_i e
    subst i
    rw [flatMap_append, encode_x, bs_add T d]
    simp [code_z hd]
  · rename_i e
    simp only [flatMap_cons, flatMap_nil, append_nil, code, Nat.min_eq_left hi.le,
      ite_eq_right e, ite_eq_right hi.ne, append_assoc]
    have h1 : bs T (d-i) ++ (bs T (N*d) ++ bs T i) = bs T (d+N*d) := by
      rw [← bs_add, ← bs_add]
      congr 1
      omega
    rw [h1]

theorem encode_chunk {d i : ℕ} (hd : 0 < d) (hi : i < d) (T : ℕ) (g : List ℕ) :
    (chunk d T i g).flatMap (code d T) ++ bs T i = bs T i ++ emit d T g := by
  induction g with
  | nil => simp [chunk, emit]
  | cons n g ih =>
    change ((cell d T i n ++ chunk d T i g).flatMap (code d T)) ++ _ =
      _ ++ (out d T n ++ emit d T g)
    rw [flatMap_append, append_assoc, ih, ← append_assoc, encode_cell hd hi, append_assoc]

def power {α : Type} (L : List α) : ℕ → List α
  | 0 => []
  | n+1 => power L n ++ L

theorem power_add {α : Type} (L : List α) (a b : ℕ) :
    power L (a+b) = power L a ++ power L b := by
  induction b with
  | zero => simp [power]
  | succ b ih => rw [← Nat.add_assoc, power, ih, power, append_assoc]

@[simp] theorem power_length {α : Type} (L : List α) (a : ℕ) :
    (power L a).length = a*L.length := by
  induction a with
  | zero => simp [power]
  | succ a ih => simp [power, ih, Nat.succ_mul]

def rows (d T : ℕ) (g : List ℕ) : ℕ → List (Fin (d+1))
  | 0 => []
  | i+1 => rows d T g i ++ chunk d T (i+1) g

def cycleOut (d T : ℕ) (g : List ℕ) := bs T 1 ++ emit d T g

theorem encode_rows {d i : ℕ} (hd : 0 < d) (hi : i < d) (T : ℕ) (g : List ℕ) :
    (rows d T g i).flatMap (code d T) ++ bs T i = power (cycleOut d T g) i := by
  induction i with
  | zero => simp [rows, power]
  | succ i ih =>
    rw [rows, flatMap_append, append_assoc, encode_chunk hd hi, bs_add, ← append_assoc,
      ← append_assoc, ih (by omega), power]
    simp only [cycleOut, append_assoc]

def lap (d T : ℕ) (g f : List ℕ) :=
  rows d T g (d-1) ++ [z d] ++ chunk d T 0 f

theorem encode_lap {d : ℕ} (hd : 0 < d) (T : ℕ) (g f : List ℕ) :
    (lap d T g f).flatMap (code d T) =
    power (cycleOut d T g) (d-1) ++ cycleOut d T f := by
  have e := encode_chunk hd hd T f
  simp only [bs_zero, append_nil, nil_append] at e
  unfold lap cycleOut
  rw [flatMap_append, flatMap_append, e, flatMap_cons, flatMap_nil, append_nil, code_z hd]
  have h : bs T d = bs T (d-1) ++ bs T 1 := by rw [← bs_add, Nat.sub_add_cancel hd]
  rw [h, ← append_assoc, encode_rows hd (by omega), append_assoc]
  rfl

def stage (d T : ℕ) (P Q : List ℕ) :=
  lap d T (P++Q) (P++Q) ++ lap d T (P++Q) P

theorem encode_stage {d : ℕ} (hd : 0 < d) (T : ℕ) (P Q : List ℕ) :
    (stage d T P Q).flatMap (code d T) =
      power (cycleOut d T (P++Q)) (2*d-1) ++ cycleOut d T P := by
  unfold stage
  rw [flatMap_append, encode_lap hd, encode_lap hd, ← power,
    show (d-1).succ = d by omega, ← append_assoc, ← power_add, show d+(d-1) = 2*d-1 by omega]

end WordsLower
