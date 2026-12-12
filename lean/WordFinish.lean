import WordBound

namespace WordsLower

def Affine {α : Type} (w : ℕ → α) (K C : ℕ) : Prop :=
  ∃ D : ℕ, ∀ s p m, 0 < p → Match w s p m → K*m ≤ C*p + D

theorem affine_upper {α : Type} {w : ℕ → α} {K C : ℕ} (hk : 0 < K)
    (h : Affine w K C) : Upper w (K+C) K := by
  obtain ⟨D, h⟩ := h
  refine ⟨hk, ?_⟩
  intro k _
  refine ⟨(C+1)*(D*k)+D, ?_⟩
  intro s p m hp hl hm
  have a := h s p m hp hm
  have b : m ≤ C*p+D := le_trans (by simpa using Nat.mul_le_mul_right m hk) a
  have f : D*k ≤ p := by
    have e : (C+1)*(D*k) ≤ (C+1)*p := by rw [Nat.succ_mul C p]; omega
    exact Nat.le_of_mul_le_mul_left e (by omega)
  have g : D*k ≤ K*p := f.trans (by simpa using Nat.mul_le_mul_right p hk)
  calc
    _ = K*k*p + K*m*k := by ring
    _ ≤ K*k*p + (C*p+D)*k := Nat.add_le_add_left (Nat.mul_le_mul_right k a) _
    _ = (K+C)*k*p + D*k := by ring
    _ ≤ (K+C)*k*p + K*p := Nat.add_le_add_left g _
    _ = _ := by ring

def Source (d T K C : ℕ) (P Q : ℕ → List ℕ) : Prop :=
  ∀ w, (∀ n, At w 0 (accum (family d T P Q) n)) → Upper w (K+C) K

theorem lower_of_source {d C : ℕ} (hd : 0 < d)
    (h : ∀ K : ℕ, 3 ≤ K → ∃ T P Q, 0 < T ∧ Load d T K P Q ∧ Source d T K C P Q) :
    Goal d := by
  intro r t hr
  let K := r*C*d + t*(3*d+1) + 3
  have hk : 3 ≤ K := by unfold K; omega
  have hk' : 0 < K := by omega
  obtain ⟨T,P,Q,ht,hload,hs⟩ := h K hk
  obtain ⟨w,v,hw,hv,l⟩ := realize hd hk' hload
  refine ⟨w,code d T,v,K+C,K,_,_,code_bifix ht,code_inj hd ht,hv,hs w hw,l,?_⟩
  have hdk : K ≤ d*K := by simpa using Nat.mul_le_mul_right K hd
  have a := Nat.mul_le_mul_right (d*K) (show r+1 ≤ 2*d*t from hr)
  rw [Nat.succ_mul] at a
  have e : r*(K+C)*d + t*(3*d+1) < t*(2*d*(d*K)) := by
    rw [show r*(K+C)*d = r*(d*K)+r*C*d by ring,
        show t*(2*d*(d*K)) = 2*d*t*(d*K) by ring]
    have : r*C*d + t*(3*d+1) < K := by unfold K; omega
    omega
  rw [← Nat.mul_assoc, Nat.mul_sub]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hk'

theorem lower_of_binary_source {d : ℕ} (hd : 0 < d)
    (h : ∀ K : ℕ, 3 ≤ K → ∃ u : ℕ → Bool,
      Source d (K^3) K (200*d) (sparse u K) (dense u K)) : Goal d := by
  apply lower_of_source (C := 200*d) hd
  intro K hK
  obtain ⟨u,hu⟩ := h K hK
  have hk : 0 < K := by omega
  exact ⟨K^3,_,_,Nat.pow_pos hk,gaps_load hd (Nat.pow_pos hk) hk (bit_gaps u K),hu⟩

end WordsLower
