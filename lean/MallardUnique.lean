import MallardBasic

namespace Mallard
open Finset
variable {n : ℕ} {q s : Vec n} {P F : ℕ}

def Normal (q : Vec n) (x : V n) : Prop :=
  x.2 ≤ 3 ∧ (2 ≤ x.2 → x.1 = 0) ∧ ∀ i : Fin n, 0 < i.val → x.1 i < q i

theorem old_mod (a : Base q s P F) (v : Vec n) (i : Fin n) :
    Nat.ModEq (q i) (old s v) (s i * v i) := by
  obtain ⟨_,_,_,_,_,hd,_,_⟩ := a
  have h : q i ∣ ∑ j ∈ univ.erase i, s j * v j := by
    apply Finset.dvd_sum
    intro j hj
    exact dvd_mul_of_dvd_left (hd i j (mem_erase.mp hj).1.symm) _
  unfold old
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  exact (Nat.left_modEq_add_iff.mpr h).symm

theorem gap (a : Base q s P F) (v : Vec n) : old s v ≠ F := by
  have h := old_mod a (v + fun _ => 1)
  obtain ⟨hn,hq,hp,he,hc,_,hf,_⟩ := a
  intro hv
  have hsum : old s (v+fun _ => 1) + P = n*P := by rw [old_add,hv];simpa [old] using hf
  have hle : ∀ i, P ≤ s i * (v i + 1) := by
    intro i
    have hd : q i ∣ P := by rw [← he i]; exact dvd_mul_left _ _
    have hadd : q i ∣ old s (v+fun _ => 1) + P := by
      rw [hsum];exact dvd_mul_of_dvd_right hd _
    have hz := (Nat.dvd_add_left hd).mp hadd
    have hdiv : q i ∣ s i * (v i + 1) :=
      Nat.modEq_zero_iff_dvd.mp ((h i).symm.trans hz.modEq_zero_nat)
    have hq := (hc i).dvd_of_dvd_mul_left hdiv
    rw [← he i]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by simp) hq)
  have hall := Finset.sum_le_sum (s := univ) (fun i _ => hle i)
  have hP : 0 < P := by
    let i : Fin n := ⟨0,by omega⟩
    rw [← he i]
    exact Nat.mul_pos (hp i) (lt_of_lt_of_le (by decide) (hq i))
  change old s (v+fun _ => 1) + P = n * P at hsum
  have : n*P ≤ old s (v+fun _ => 1) := by simpa [old] using hall
  omega

theorem old_unique (a : Base q s P F) {x y : V n} (hx : Normal q x)
    (hy : Normal q y) (h : old s x.1 = old s y.1) : x.1 = y.1 := by
  have hxy (i : Fin n) (hi : 0 < i.val) : x.1 i = y.1 i := by
    have ht := old_mod a x.1 i
    rw [h] at ht
    have hm := Nat.ModEq.cancel_left_of_coprime (a.2.2.2.2.1 i)
      (ht.symm.trans (old_mod a y.1 i))
    change x.1 i % q i = y.1 i % q i at hm
    rwa [Nat.mod_eq_of_lt (hx.2.2 _ hi), Nat.mod_eq_of_lt (hy.2.2 _ hi)] at hm
  funext i
  by_cases hi : 0 < i.val
  · exact hxy i hi
  have hs : ∑ j ∈ univ.erase i, s j*x.1 j = ∑ j ∈ univ.erase i, s j*y.1 j := by
    apply sum_congr rfl
    intro j hj
    have := (mem_erase.mp hj).1
    rw [hxy j (by omega)]
  unfold old at h
  rw [← Finset.add_sum_erase _ _ (mem_univ i),hs,← Finset.add_sum_erase _ (fun j => s j*y.1 j) (mem_univ i)] at h
  exact Nat.eq_of_mul_eq_mul_left (a.2.2.1 i) (by omega)

private theorem count_le (a : Base q s P F) {x y : V n} (hx : Normal q x)
    (_hy : Normal q y) (h : total s F x = total s F y) : x.2 ≤ y.2 := by
  by_contra! gt
  have hk := hx.1
  obtain ⟨r,hr⟩ := a.2.2.2.2.2.2.2
  unfold total at h
  have hodd (j : ℕ) : F*j = 2*(r*j)+j := by rw [hr];ring
  have eq : x.2 = y.2+2 := by
    rw [hodd,hodd] at h
    omega
  rw [hx.2.1 (by omega),eq,mul_add] at h
  have h0 : old s 0 = 0 := by simp [old]
  exact gap a y.1 (by omega)

theorem unique (a : Base q s P F) {x y : V n} (hx : Normal q x)
    (hy : Normal q y) (h : total s F x = total s F y) : x = y := by
  have hk := Nat.le_antisymm (count_le a hx hy h) (count_le a hy hx h.symm)
  unfold total at h
  rw [hk] at h
  exact Prod.ext (old_unique a hx hy (by omega)) hk

end Mallard
