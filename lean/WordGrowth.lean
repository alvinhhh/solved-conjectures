import WordBound
import WordGrid
namespace WordsLower
open List

def cost (K : ℕ) := 32*K^3
def cap (K : ℕ) := 2*cost K
def big (K j : ℕ) := 16*K^3 + 2*K*(j%2)
def little (K j : ℕ) := 2*K + 2*K*(j%2)
def pp (K j n : ℕ) := gaps K (big K j) n
def qq (K j n : ℕ) := gaps K (little K j) (K*n)

theorem cost_pos {K : ℕ} (hk : 0 < K) : 0 < cost K := Nat.mul_pos (by decide) (Nat.pow_pos hk)

theorem sizes {K : ℕ} (hk : 0 < K) (j i : ℕ) :
    2*K ≤ little K j ∧ little K j+2*K ≤ 6*K ∧
    16*K^3 ≤ big K j ∧ big K j+2*K ≤ 20*K^3 ∧
    6*K < 16*K^3 ∧
    width (cost K) i + big K j + 2*K ≤ cap K ∧
    width (cost K) i + little K j + 2*K ≤ cap K ∧
    (0 < i → K*(width (cost K) i + little K j + 2*K) ≤ cap K) := by
  have h1 : K ≤ K^2 := by simpa [sq] using Nat.mul_le_mul_left K hk
  have h2 : K^2 ≤ K^3 := by rw [show K^3=K^2*K by ring]; simpa using Nat.mul_le_mul_left (K^2) hk
  have h3 := Nat.mul_le_mul_left (2*K) (show j%2 ≤ 1 by omega)
  rw [Nat.mul_one] at h3
  unfold big little cap width cost
  have h4 : K*(1+(2*K+2*K*(j%2))+2*K) ≤ 7*K^2 := by
    calc
      _ ≤ K*(7*K) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  split <;> omega

theorem chunk_size (d T i K b n : ℕ) (hk : 0 < K) :
    n*(width T i+b) ≤ (chunk d T i (gaps K b n)).length ∧
    (chunk d T i (gaps K b n)).length ≤ n*(width T i+b+2*K) := by
  induction n with
  | zero => simp [chunk,gaps]
  | succ n ih =>
    have e : chunk d T i (gaps K b (n+1)) =
        chunk d T i (gaps K b n) ++ cell d T i (b+label K n) := by
      simp [chunk,gaps,range_succ]
    rw [e,length_append,cell_length,Nat.succ_mul n,Nat.succ_mul n]
    have := label_lt hk n
    omega

theorem chunk_limits {K : ℕ} (hk : 0 < K) (d i j n : ℕ) :
    (chunk d (cost K) i (pp K j n)).length ≤ n*cap K ∧
    (0 < i → (chunk d (cost K) i (qq K j n)).length ≤ n*cap K) ∧
    K*(n*cost K) ≤ (chunk d (cost K) 0 (qq K j n)).length := by
  obtain ⟨_,_,_,_,_,a,_,c⟩ := sizes hk j i
  refine ⟨(chunk_size _ _ _ _ _ _ hk).2.trans (Nat.mul_le_mul_left _ a),?_,?_⟩
  · intro hi
    apply (chunk_size _ _ _ _ _ _ hk).2.trans
    rw [Nat.mul_comm K n,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (c hi)
  · apply le_trans _ (chunk_size _ _ _ _ _ _ hk).1
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by simp [width]; omega)

theorem load_any {d K : ℕ} (hd : 0 < d) (hk : 0 < K) (N : ℕ → ℕ) (hn : ∀ j, j+1 ≤ N j) :
    Load d (cost K) K (fun j => pp K j (N j)) (fun j => qq K j (N j)) := by
  intro j
  obtain ⟨a,b,c,e,f,_⟩ := sizes hk j 0
  have g (m q : ℕ) : ∀ i ∈ gaps K m q, m ≤ i ∧ i ≤ m+2*K := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := mem_map.mp hi
    have := label_lt hk k
    omega
  have low := (emit_bound d (cost K) _ _ _ (g (big K j) (N j))).1
  have high := (emit_bound d (cost K) _ _ _ (g (little K j) (K*N j))).2
  have len (m q : ℕ) : (gaps K m q).length = q := by simp [gaps]
  rw [len] at low high
  dsimp only [cycleOut,pp,qq]
  rw [length_append]
  have l : N j*(16*K^3*d*cost K) ≤ (emit d (cost K) (gaps K (big K j) (N j))).length :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c))) low
  constructor
  · have h := Nat.mul_le_mul_left (N j)
      (show 1 ≤ 16*K^3*d*cost K from Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hk)) hd) (cost_pos hk))
    rw [Nat.mul_one] at h
    have := hn j; omega
  · have upper : d+(little K j+2*K)*d+1 ≤ (3*d+1)*(16*K) := by
      have := Nat.mul_le_mul_right d b
      have h1 : d ≤ K*d := by simpa using Nat.mul_le_mul_right d hk
      rw [show (3*d+1)*(16*K)=48*(K*d)+16*K by ring]
      rw [show 6*K*d=6*(K*d) by ring] at this
      omega
    calc
      _ ≤ d*K*(K*N j*((d+(little K j+2*K)*d+1)*cost K)) := Nat.mul_le_mul_left _ high
      _ ≤ d*K*(K*N j*(((3*d+1)*(16*K))*cost K)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ upper))
      _ = (3*d+1)*(N j*(16*K^3*d*cost K)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end WordsLower
