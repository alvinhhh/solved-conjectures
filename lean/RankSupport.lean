import RankLoss

/-! At a cutoff, enough unrepresented voters in the indicated regions
force a group with a common candidate. Pick its voters one region at a time. -/
set_option autoImplicit false

noncomputable section
namespace RankElection
open scoped Classical
open Finset RankCuts

def demand (s : ℕ) (r : Cut) (I : Finset Column) : Zone → ℕ
  | none => 29*s
  | some none => special s r
  | some (some i) => if i ∈ I then ordinary s r else 0

theorem sum_demand (s : ℕ) (r : Cut) (I : Finset Column) (hi : I.card = width r) :
    ∑ g, demand s r I g = support s r := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [demand, sum_ite_mem_eq I (fun _ => ordinary s r), sum_const, smul_eq_mul, hi,
    support]
  omega

theorem test_kind (s : ℕ) (r : Cut) (I : Finset Column) (hi : I.card = width r) :
    ∃ j : Kind, side j = r ∧ ∀ g, demand s r I g ≤ cap s j g := by
  cases r with
  | B =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp hi
    refine ⟨.inl i,rfl,?_⟩
    rintro (_|(_|k)) <;> simp [demand, cap, side, ordinary]
  | D =>
    refine ⟨.inr false,rfl,?_⟩
    rintro (_|(_|k)) <;> simp [demand, cap, side, ordinary]
    split <;> simp
  | E =>
    refine ⟨.inr true,rfl,?_⟩
    rintro (_|(_|k)) <;> simp [demand, cap, side, ordinary]
    split <;> simp

variable {s : ℕ} {P : Poll s} {α : ℝ}

theorem Layout.safe (h : Layout P) (W : Finset (Name s)) (hw : JR P (quota s) α W) :
    Safe s α (unused category W) (actual P W) := by
  intro r hf
  obtain ⟨hp,hz,I,_,hi,hcol⟩ := hf
  have hsize : ∀ g, demand s r I g ≤ (leftAt P W r g).card := by
    rintro (_|(_|i))
    · exact hp
    · exact hz
    · rw [demand]
      split
      · exact hcol i (by assumption)
      · exact Nat.zero_le _
  choose S hS hcard using fun g => exists_subset_card_eq (hsize g)
  obtain ⟨j,hj,hl⟩ := test_kind s r I hi
  let t : Test s := (j,S)
  have pick (g : Zone) (v : Voter s) (hv : v ∈ S g) :
      zone v = g ∧ ∀ c ∈ W, ¬ Top P v (limit s r) c :=
    (leftAt_iff P W r g v).mp (hS g hv)
  have hd : (↑(univ : Finset Zone) : Set Zone).PairwiseDisjoint S := by
    intro a _ b _ hab
    apply disjoint_left.mpr
    intro v hva hvb
    exact hab ((pick a v hva).1.symm.trans (pick b v hvb).1)
  have htot : (univ.biUnion S).card = support s r := by
    rw [card_biUnion hd]
    simp only [hcard]
    exact sum_demand s r I hi
  rw [← htot]
  apply hw (limit s r) (univ.biUnion S) (testName t)
  · intro v hv
    obtain ⟨g,_,hvg⟩ := mem_biUnion.mp hv
    apply (h.test_cut t v r).mpr
    have hc : (t.2 g).card ≤ cap s t.1 g := (hcard g).le.trans (hl g)
    refine ⟨?_,by change stage (side j) ≤ stage r; rw [hj]⟩
    rw [early, (pick g v hvg).1, fans, ite_eq_left hc]
    exact hvg
  · intro v hv
    obtain ⟨g,_,hvg⟩ := mem_biUnion.mp hv
    exact (pick g v hvg).2

theorem Layout.valid (h : Layout P) (hs : 1 ≤ s) {W : Finset (Name s)}
    (hw : W.card = seats s) (hj : JR P (quota s) α W) :
    CommitteeValid s α category W :=
  fun _ => ⟨actual P W, h.coverage hs W hw, h.safe W hj⟩

end RankElection
