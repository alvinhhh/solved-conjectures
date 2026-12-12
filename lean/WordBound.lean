import WordOutput

namespace WordsLower
open List

theorem emit_bound (d T l u : ℕ) (g : List ℕ) (h : ∀ i ∈ g, l ≤ i ∧ i ≤ u) :
    g.length * ((l*d)*T) ≤ (emit d T g).length ∧
    (emit d T g).length ≤ g.length * ((d+u*d+1)*T) := by
  induction g with
  | nil => simp [emit]
  | cons i g ih =>
    obtain ⟨lo,hi⟩ := h i (by simp)
    obtain ⟨a,b⟩ := ih (fun j hj => h j (by simp [hj]))
    change _ ≤ (out d T i ++ emit d T g).length ∧ (out d T i ++ emit d T g).length ≤ _
    simp only [out, asRun, bs, length_append, length_replicate, length_cons, Nat.succ_mul]
    have low := Nat.mul_le_mul_right T (show l*d ≤ d+i*d by
      have := Nat.mul_le_mul_right d lo; omega)
    have high := Nat.mul_le_mul_right T (show d+i*d ≤ d+u*d by
      have := Nat.mul_le_mul_right d hi; omega)
    rw [Nat.add_mul (d+u*d), Nat.one_mul] at b
    omega

def Gaps (K : ℕ) (P Q : ℕ → List ℕ) : Prop :=
  ∀ j, (P j).length = j+1 ∧ (Q j).length = K*(j+1) ∧
    (∀ i ∈ P j, K*K ≤ i ∧ i ≤ K*K+1) ∧ (∀ i ∈ Q j, 1 ≤ i ∧ i ≤ 2)

theorem gaps_load {d T K : ℕ} (hd : 0 < d) (ht : 0 < T) (hk : 0 < K)
    {P Q : ℕ → List ℕ} (g : Gaps K P Q) : Load d T K P Q := by
  intro j
  obtain ⟨a,b,c,e⟩ := g j
  have pl := (emit_bound d T _ _ _ c).1
  have qu := (emit_bound d T _ _ _ e).2
  rw [a] at pl
  rw [b] at qu
  unfold cycleOut
  rw [length_append]
  constructor
  · have := Nat.mul_le_mul_left (j+1)
      (show 1 ≤ K*K*d*T from Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hk hk) hd) ht)
    rw [Nat.mul_one] at this
    omega
  · calc
      _ ≤ d*K*(K*(j+1)*((d+2*d+1)*T)) := Nat.mul_le_mul_left _ qu
      _ = (3*d+1)*((j+1)*(K*K*d*T)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

def bits (u : ℕ → Bool) (offset n base : ℕ) : List ℕ :=
  (range n).map (fun i => base + (u (offset+i)).toNat)

def sparse (u : ℕ → Bool) (K j : ℕ) := bits u (j*(j+1)/2) (j+1) (K*K)
def dense (u : ℕ → Bool) (K j : ℕ) := bits u (K*(j*(j+1)/2)) (K*(j+1)) 1

theorem bit_gaps (u : ℕ → Bool) (K : ℕ) : Gaps K (sparse u K) (dense u K) := by
  intro j
  simp only [sparse, dense, bits, length_map, length_range, true_and]
  constructor <;> intro i hi <;> obtain ⟨k,_,rfl⟩ := mem_map.mp hi <;>
    simp [Bool.toNat] <;> split <;> omega

theorem binary_output {d K : ℕ} (hd : 0 < d) (hk : 0 < K) (u : ℕ → Bool) :
    ∃ (w : ℕ → Fin (d+1)) (v : ℕ → Bool),
      (∀ n, At w 0 (accum (family d (K^3) (sparse u K) (dense u K)) n)) ∧
      Bifix (code d (K^3)) ∧ Function.Injective (List.flatMap (code d (K^3))) ∧
      Image (code d (K^3)) w v ∧ Lower v (2*d*(d*K)-(3*d+1)) (d*K) := by
  have ht : 0 < K^3 := Nat.pow_pos hk
  obtain ⟨w,v,h,e,l⟩ := realize hd hk (gaps_load hd ht hk (bit_gaps u K))
  exact ⟨w,v,h,code_bifix ht,code_inj hd ht,e,l⟩

end WordsLower
