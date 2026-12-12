import PowerCut
import PowerBasic

namespace RationalPower.Circuits

theorem windows {α : Type*} (X : ℕ → α) (j i : ℕ) :
    (block X i (j + 1)).take j = block X i j ∧
      (block X i (j + 1)).tail = block X (i + 1) j := by
  constructor
  · apply List.ext_getElem (by simp)
    intro d hd hd'
    rw [List.getElem_take]
    simp only [block, List.getElem_ofFn]
  · apply List.ext_getElem (by simp)
    intro d hd hd'
    simpa [block] using congrArg X (show i + (d + 1) = i + 1 + d by omega)

theorem graph {α : Type*} [DecidableEq α] (w : ℕ → α) (n j : ℕ) (hj : j ≤ n) :
    Cut (List.take j) List.tail (Fac w n j) (Fac w n (j + 1)) ∧
      Ends (List.take j) List.tail (Fac w n j) (Fac w n (j + 1)) ∧
        (Fac w n j).Nonempty := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro U ha hb
    by_contra hn
    have step (i : ℕ) (hi : i + (j + 1) ≤ n) :
        block w i j ∈ U ↔ block w (i + 1) j ∈ U := by
      have hm : block w i (j + 1) ∈ Fac w n (j + 1) :=
        (mem_fac w n (j + 1) _).mpr ⟨i, hi, rfl⟩
      have he : (block w i (j + 1)).take j ∈ U ↔ (block w i (j + 1)).tail ∈ U := by
        by_contra hc
        exact hn ⟨block w i (j + 1), hm, hc⟩
      rw [(windows w j i).1, (windows w j i).2] at he
      exact he
    have stay : ∀ i, i + j ≤ n → (block w i j ∈ U ↔ block w 0 j ∈ U) := by
      intro i
      induction i with
      | zero => intro hi; rfl
      | succ i ih =>
        intro hi
        exact (step i (by omega)).symm.trans (ih (by omega))
    obtain ⟨a, ha, hUa⟩ := ha
    obtain ⟨b, hb, hUb⟩ := hb
    obtain ⟨ia, hia, hiaeq⟩ := (mem_fac w n j a).mp ha
    obtain ⟨ib, hib, hibeq⟩ := (mem_fac w n j b).mp hb
    have hzero : block w 0 j ∈ U := (stay ia hia).mp (by rw [hiaeq]; exact hUa)
    apply hUb
    rw [← hibeq]
    exact (stay ib hib).mpr hzero
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (mem_fac w n (j + 1) a).mp ha
    rw [(windows w j i).1, (windows w j i).2]
    exact ⟨(mem_fac w n j _).mpr ⟨i, by omega, rfl⟩,
      (mem_fac w n j _).mpr ⟨i + 1, by omega, rfl⟩⟩
  · exact ⟨block w 0 j, (mem_fac w n j _).mpr ⟨0, by omega, rfl⟩⟩

end RationalPower.Circuits
