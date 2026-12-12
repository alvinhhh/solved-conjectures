import CubicProfile
import CubicBridge
import CubicSplit
import CubicEqual
import CubicDifferent

/-! Split just after the central one. Swapping the right pieces splices
the rank functions at the same point. -/
namespace BinomialRows.Cubic

variable {B N : ℕ} {a b : Param}

private theorem fits (ha : Valid B a) (hn : 64*B+2 ≤ N) :
    Fits (16*B+1) N (profile B a a) := by
  obtain ⟨hb,hg⟩ := profile_spaced ha ha hn
  exact ⟨fun i hi => (hb i hi).2.le, fun i hi => (Nat.le_add_right _ 3).trans (hg i hi)⟩

theorem self_single (ha : Valid B a) {w : Bits}
    (hw : Ranks w (16*B+1) N (profile B a a)) : Single w := by
  have hd : (0 : ℤ) < a.h := by exact_mod_cast ha.1.trans ha.2.1
  let s : ℤ := 3*(a.h : ℤ) + a.u
  let t : ℤ := (32*(B : ℤ)+1)*a.h - 8*(B : ℤ)*s + 2*a.v
  apply single_of_linear (s := s) (t := t) hw hd
  intro i hi
  rw [profile_cast ha ha i hi]
  simp only [blend, ite_self, level]
  let z : ℤ := (a.u : ℤ)*((i : ℤ)-8*(B : ℤ)) + 2*a.v
  have h := Int.emod_add_mul_ediv z (a.h : ℤ)
  have hl := Int.emod_nonneg z hd.ne'
  have hu := Int.emod_lt_of_pos z hd
  dsimp [z] at h hl hu
  dsimp [s,t]
  constructor <;> linarith only [h,hl,hu]

theorem higher_reject (ha : Valid B a) (hb : Valid B b) (hn : 64*B+2 ≤ N)
    (ho : Higher a b) {w : Bits} (hw : Ranks w (16*B+1) N (profile B a b)) :
    ¬ Least 3 w := by
  have hjump : Jump B a b := by
    rcases ho with h | ⟨hu,hh,hv⟩
    · exact jump_different ha hb h
    · exact jump_equal ha hb hu hh hv
  obtain ⟨i,j,e,hi,he,hij,hj,hgap⟩ := hjump
  let I := (i + 8*(B : ℤ)).toNat
  let J := (j + 8*(B : ℤ)).toNat
  let E := e.toNat
  have epos : 0 < E := by omega
  have h1 : I + E < J := by omega
  have h2 : J + E < 16*B+1 := by omega
  apply reject_of_jump hw (profile_spaced ha hb hn) epos h1 h2
  have c1 := profile_cast ha hb I (by omega)
  have c2 := profile_cast ha hb (I+E) (by omega)
  have c3 := profile_cast ha hb J (by omega)
  have c4 := profile_cast ha hb (J+E) h2
  rw [show (I : ℤ) - 8*B = i by omega] at c1
  rw [show ((I + E : ℕ) : ℤ) - 8*B = i + e by omega] at c2
  rw [show (J : ℤ) - 8*B = j by omega] at c3
  rw [show ((J + E : ℕ) : ℤ) - 8*B = j + e by omega] at c4
  omega

def Pieces (B N : ℕ) (a : Param) (x y : Bits) : Prop :=
  Ranks x (8*B+1) (32*B+1) (profile B a a) ∧
  Ranks y (16*B+1-(8*B+1)) (N-(32*B+1))
    (fun i => profile B a a (i+(8*B+1)) - (32*B+1))

theorem pieces_exist (ha : Valid B a) (hn : 64*B+2 ≤ N) :
    ∃ x y, Pieces B N a x y :=
  split_ranks (fits ha hn) (by omega) (center ha)

theorem splice (hb : Valid B b) (hn : 64*B+2 ≤ N) {x x' y y' : Bits}
    (hp : Pieces B N a x y) (hq : Pieces B N b x' y') :
    Ranks (x ++ y') (16*B+1) N (profile B a b) := by
  have hc := cross_ranks (fits hb hn) (by omega) (center hb) hp.1 hq.2
  refine ⟨hc.1, hc.2.1, fun i hi => ?_⟩
  rw [hc.2.2 i hi]
  by_cases h : i ≤ 8*B
  · have hz : (i : ℤ) - 8*B ≤ 0 := by omega
    simp only [h, ite_true, profile, blend, hz]
  · have hz : ¬ ((i : ℤ) - 8*B ≤ 0) := by omega
    simp only [h, ite_false, profile, blend, hz]

end BinomialRows.Cubic
