import WordStages
import WordStream
import Mathlib.Tactic.Linarith

namespace WordsLower
open List

theorem match_power {α : Type} {w : ℕ → α} {s n : ℕ} {A B : List α}
    (h : At w s (power (A++B) (n+1) ++ A)) :
    Match w s (A++B).length (n*(A++B).length + A.length) := by
  let L := A++B
  let R := power L n ++ A
  have hR : R.length = n*(A++B).length + A.length := by simp [R, L]
  have u : At w s (L ++ R) := by
    change At w s (power L (n+1) ++ A) at h
    rw [Nat.add_comm n, power_add, power, power, nil_append, append_assoc] at h
    exact h
  have v : At w s (R ++ (B ++ A)) := by
    rw [power] at h
    simpa only [R, L, append_assoc] using h
  intro i hi
  rw [← hR] at hi
  exact Option.some.inj ((v.split.1 i hi).symm.trans (u.split.2 i hi))

theorem cycle_append (d T : ℕ) (P Q : List ℕ) :
    cycleOut d T (P++Q) = cycleOut d T P ++ emit d T Q := by
  simp [cycleOut, emit]

def Load (d T K : ℕ) (P Q : ℕ → List ℕ) : Prop :=
  ∀ j, j+1 ≤ (cycleOut d T (P j)).length ∧
    d*K*(emit d T (Q j)).length ≤ (3*d+1)*(cycleOut d T (P j)).length

theorem image_lower {d T K : ℕ} (hd : 0 < d) (hk : 0 < K)
    {P Q : ℕ → List ℕ} (load : Load d T K P Q) {v : ℕ → Bool}
    (hv : ∀ j, ∃ s, At v s ((stage d T (P j) (Q j)).flatMap (code d T))) :
    Lower v (2*d*(d*K)-(3*d+1)) (d*K) := by
  refine ⟨Nat.mul_pos hd hk, ?_⟩
  intro j
  obtain ⟨s,h⟩ := hv j
  let A := cycleOut d T (P j)
  let B := emit d T (Q j)
  let p := (A++B).length
  let n := 2*d-2
  rw [encode_stage hd, cycle_append, show 2*d-1 = n+1 by unfold n; omega] at h
  have ha : j+1 ≤ A.length := (load j).1
  have hb : d*K*B.length ≤ (3*d+1)*A.length := (load j).2
  have ep : p = A.length + B.length := length_append
  refine ⟨s,p,n*p+A.length,by omega,by omega,match_power h,?_⟩
  rw [Nat.sub_mul]
  have en : 2*d = n+2 := by unfold n; omega
  have H : 2*d*(d*K)*p = d*K*(p+(n*p+A.length)) + d*K*B.length := by
    rw [en, ep]; ring
  have hh := Nat.mul_le_mul_left (3*d+1) (show A.length ≤ p by omega)
  omega

def family (d T : ℕ) (P Q : ℕ → List ℕ) (j : ℕ) := stage d T (P j) (Q j)

theorem realize {d T K : ℕ} (hd : 0 < d) (hk : 0 < K)
    {P Q : ℕ → List ℕ} (load : Load d T K P Q) :
    ∃ (w : ℕ → Fin (d+1)) (v : ℕ → Bool),
      (∀ n, At w 0 (accum (family d T P Q) n)) ∧ Image (code d T) w v ∧
      Lower v (2*d*(d*K)-(3*d+1)) (d*K) := by
  let f := family d T P Q
  let g := fun k => (f k).flatMap (code d T)
  have hg : ∀ n, 0 < (g n).length := by
    intro n
    unfold g f family
    rw [encode_stage hd, length_append]
    have := (load n).1
    omega
  have hf : ∀ n, 0 < (f n).length := by
    intro n
    by_contra bad
    have e : f n = [] := length_eq_zero_iff.mp (by omega)
    have := hg n
    simp [g, e] at this
  obtain ⟨w, hw⟩ := stream_exists f hf
  obtain ⟨v, hv⟩ := stream_exists g hg
  refine ⟨w, v, hw, streams hf hw hv, image_lower hd hk load ?_⟩
  intro j
  have h := hv (j+1)
  rw [accum] at h
  exact ⟨_, h.split.2⟩

end WordsLower
