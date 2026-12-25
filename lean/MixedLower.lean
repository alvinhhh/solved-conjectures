import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
Lower-bound comparisons for the formula with singletons and pairs,
as integer inequalities between the aggregate counts of a play.

Notation (all `Int`): `X` singletons used by Alice, `e` her eats, `c` her 2s,
`ST = Σ_T t`, `SQ2 = Σ_Q (r-2)`, `oT = #odd(T)`, `w = #odd(Q)`,
`nT = |T|`, `nQ = |Q|`, `GT = Σ_T g`, `GQ = Σ_Q g`, `GJ = Σ_{i≤J} g(s_i)`.
The pool identities (1), (2), (3) and the two-size lemma are hypotheses.
-/

namespace MixedLower

/-- `g(s) = s - 4 + [s odd]`. -/
def g (s : Int) : Int := s - 4 + s % 2

/-- `q = ⌈(R + 1 - A)^+ / 2⌉`. -/
def q (R A : Int) : Int := if R + 1 - A ≤ 0 then 0 else (R + 2 - A) / 2

/-- `F_j = 2K - 2j - 3 + q_j`. -/
def F (K j qj : Int) : Int := 2 * K - 2 * j - 3 + qj

/-- `ε = 1` if `A ≡ ω (mod 2)`, else `0`. -/
def eps (A ω : Int) : Int := 1 - (A - ω) % 2

theorem g_nonneg (s : Int) (h : 3 ≤ s) : 0 ≤ g s := by
  unfold g; omega

theorem g_mono (s t : Int) (h : s ≤ t) : g s ≤ g t := by
  unfold g; omega

theorem g_le (r : Int) : g r ≤ r - 2 - r % 2 := by
  unfold g; omega

theorem g_even (s : Int) : g s % 2 = 0 := by
  unfold g; omega

theorem q_nonneg (R A : Int) : 0 ≤ q R A := by
  unfold q; split <;> omega

theorem two_q (R A : Int) (hpar : (R - (A - 1)) % 2 = 0) (hge : A - 1 ≤ R) :
    2 * q R A = R - A + 1 := by
  unfold q; split <;> omega

/-! ### Aggregation over lists of part sizes -/

theorem sum_g_eq (l : List Int) :
    (l.map g).sum = l.sum - 4 * (l.length : Int) + (l.map (fun s => s % 2)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hg : g a = a - 4 + a % 2 := rfl
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem sum_g_nonneg (l : List Int) (h : ∀ s ∈ l, 3 ≤ s) : 0 ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 3 ≤ a := h a (by simp)
    have ht : 0 ≤ (t.map g).sum := ih (fun s hs => h s (by simp [hs]))
    have hg := g_nonneg a ha
    simp only [List.map_cons, List.sum_cons]
    omega

/-- `Σ_{T∪Q} g ≥ Σ_{i≤J} g(s_i)` once the `J` largest parts are placed in `T∪Q`. -/
theorem sum_g_append_ge (top rest : List Int) (h : ∀ s ∈ rest, 3 ≤ s) :
    (top.map g).sum ≤ ((top ++ rest).map g).sum := by
  have hr := sum_g_nonneg rest h
  simp only [List.map_append, List.sum_append]
  omega

/-! ### Case I -/

/-- Sub-case `o_j < A`: from (3) and `Σ_T t + Σ_Q (r-2) ≥ R_j`, `e ≥ q_j`. -/
theorem caseI_small_e (A X e S R : Int)
    (h3 : 1 - X + S ≤ 2 * e) (hX : X ≤ A) (hS : R ≤ S) (he : 0 ≤ e) :
    q R A ≤ e := by
  unfold q; split <;> omega

/-- Sub-case `o_j < A`: `K + β ≥ F_j`. -/
theorem caseI_small (K β b A X e S R j : Int)
    (hβ : K - 2 * b - 1 + e ≤ β) (hb : b = j + 1)
    (h3 : 1 - X + S ≤ 2 * e) (hX : X ≤ A) (hS : R ≤ S) (he : 0 ≤ e) :
    F K j (q R A) ≤ K + β := by
  have hq := caseI_small_e A X e S R h3 hX hS he
  unfold F; omega

/-- Sub-case `o_j ≥ A`, core comparison `e - 2j ≥ q_J - 2J`. -/
theorem caseI_large_e (A X e j J w ST SQ2 GT GQ GJ oT RJ qJ : Int)
    (h3 : 1 - X + ST + SQ2 ≤ 2 * e)
    (hT : ST = GT + 4 * j - oT)
    (hQ : GQ ≤ SQ2 - w)
    (h2 : oT ≤ X + w - 1)
    (hX : X ≤ A)
    (hdom : GJ ≤ GT + GQ)
    (hRJ : RJ = GJ + 4 * J - (A - 1))
    (hq : 2 * qJ = RJ - A + 1) :
    qJ - 2 * J ≤ e - 2 * j := by
  omega

/-- Sub-case `o_j ≥ A`: `K + β ≥ F_J` with `o_J = A - 1`. -/
theorem caseI_large (K β b A X e j J w ST SQ2 GT GQ GJ oT RJ : Int)
    (hβ : K - 2 * b - 1 + e ≤ β) (hb : b = j + 1)
    (h3 : 1 - X + ST + SQ2 ≤ 2 * e)
    (hT : ST = GT + 4 * j - oT)
    (hQ : GQ ≤ SQ2 - w)
    (h2 : oT ≤ X + w - 1)
    (hX : X ≤ A)
    (hdom : GJ ≤ GT + GQ)
    (hRJ : RJ = GJ + 4 * J - (A - 1))
    (hpar : (RJ - (A - 1)) % 2 = 0) (hge : A - 1 ≤ RJ) :
    F K J (q RJ A) ≤ K + β := by
  have hq := two_q RJ A hpar hge
  have hc := caseI_large_e A X e j J w ST SQ2 GT GQ GJ oT RJ (q RJ A)
    h3 hT hQ h2 hX hdom hRJ hq
  unfold F; omega

/-! ### Case II -/

/-- Bob's eats up to the first empty pool with only parts `≤ 2` left: `E ≥ H + c`. -/
theorem caseII_eats (X c e nT nQ w oT ST SQ2 H E : Int)
    (h1 : 2 * e = 1 - X + ST + SQ2)
    (hH : 2 * H = ST - 2 * nT + oT + SQ2 + w)
    (hw : w ≤ nQ) (h2 : oT ≤ X + w - 1)
    (hE : E = X + c + nQ + e - 1 - nT) :
    H + c ≤ E := by
  omega

/-- Parity: `X ≡ 1 + ω`, so `A - X` is odd iff `ε = 1`. -/
theorem caseII_parity (A X e nT w oT ST SQ2 H ω : Int)
    (h1 : 2 * e = 1 - X + ST + SQ2)
    (hH : 2 * H = ST - 2 * nT + oT + SQ2 + w)
    (hω : ω = oT + w) :
    (A - X) % 2 = eps A ω := by
  unfold eps; omega

/-- Case II: `β ≥ H + ε(B-1)`. -/
theorem caseII (A B X c e nT nQ w oT ST SQ2 H E ω more β : Int)
    (h1 : 2 * e = 1 - X + ST + SQ2)
    (hH : 2 * H = ST - 2 * nT + oT + SQ2 + w)
    (hw : w ≤ nQ) (h2 : oT ≤ X + w - 1)
    (hω : ω = oT + w)
    (hc : 0 ≤ c)
    (hE : E = X + c + nQ + e - 1 - nT)
    (hmore0 : 0 ≤ more)
    (hmore : (A - X) % 2 = 1 → B - c - 1 ≤ more)
    (hβ : E + more ≤ β) :
    H + eps A ω * (B - 1) ≤ β := by
  have hEc := caseII_eats X c e nT nQ w oT ST SQ2 H E h1 hH hw h2 hE
  have hpar := caseII_parity A X e nT w oT ST SQ2 H ω h1 hH hω
  have hε : eps A ω = 0 ∨ eps A ω = 1 := by unfold eps; omega
  rcases hε with h0 | h1'
  · rw [h0]; omega
  · have hm := hmore (by omega)
    rw [h1']; omega

/-- Case II in the theorem's form: `K + β ≥ P + ε(B-1)` with `P = K + H`. -/
theorem caseII_total (K P A B X c e nT nQ w oT ST SQ2 H E ω more β : Int)
    (hP : P = K + H)
    (h1 : 2 * e = 1 - X + ST + SQ2)
    (hH : 2 * H = ST - 2 * nT + oT + SQ2 + w)
    (hw : w ≤ nQ) (h2 : oT ≤ X + w - 1)
    (hω : ω = oT + w)
    (hc : 0 ≤ c)
    (hE : E = X + c + nQ + e - 1 - nT)
    (hmore0 : 0 ≤ more)
    (hmore : (A - X) % 2 = 1 → B - c - 1 ≤ more)
    (hβ : E + more ≤ β) :
    P + eps A ω * (B - 1) ≤ K + β := by
  have h := caseII A B X c e nT nQ w oT ST SQ2 H E ω more β
    h1 hH hw h2 hω hc hE hmore0 hmore hβ
  omega

end MixedLower

#print axioms MixedLower.g
#print axioms MixedLower.q
#print axioms MixedLower.F
#print axioms MixedLower.eps
#print axioms MixedLower.g_nonneg
#print axioms MixedLower.g_mono
#print axioms MixedLower.g_le
#print axioms MixedLower.g_even
#print axioms MixedLower.q_nonneg
#print axioms MixedLower.two_q
#print axioms MixedLower.sum_g_eq
#print axioms MixedLower.sum_g_nonneg
#print axioms MixedLower.sum_g_append_ge
#print axioms MixedLower.caseI_small_e
#print axioms MixedLower.caseI_small
#print axioms MixedLower.caseI_large_e
#print axioms MixedLower.caseI_large
#print axioms MixedLower.caseII_eats
#print axioms MixedLower.caseII_parity
#print axioms MixedLower.caseII
#print axioms MixedLower.caseII_total
