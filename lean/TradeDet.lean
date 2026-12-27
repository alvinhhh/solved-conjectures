import Std

namespace TradeDet

abbrev Row := Int × Int × Int

def det (f g w : Row) : Int :=
  f.1 * (g.2.1 * w.2.2 - g.2.2 * w.2.1) -
  f.2.1 * (g.1 * w.2.2 - g.2.2 * w.1) +
  f.2.2 * (g.1 * w.2.1 - g.2.1 * w.1)


/- Coordinates are relative to O in the basis (u,v,P-Z).
   The inverse planar change of basis gives a = t u - s v, b = -r' u + r v.
   Thus Z = a + b - u - v, P = Z + (P-Z), Q = a + b + (P-Z). -/
def a (s t : Int) (w : Row) : Int := t * w.1 - s * w.2.1

def b (r r' : Int) (w : Row) : Int := r * w.2.1 - r' * w.1

def z (r r' s t : Int) (w : Row) : Int :=
  a s t w + b r r' w - w.1 - w.2.1

def lower (r r' s t : Int) : Prop :=
  0 ≤ s ∧ s < r ∧ 1 ≤ t ∧ t ≤ r' ∧ r * t - r' * s = 1

/-- P+v strictly exceeds P, Q and O+b on f. -/
def cutsV (r r' s t : Int) (f : Row) : Prop :=
  let P := z r r' s t f + f.2.2
  let Q := P + f.1 + f.2.1
  P < P + f.2.1 ∧ Q < P + f.2.1 ∧ b r r' f < P + f.2.1

/-- P+u strictly exceeds P, Q and O+a on g. -/
def cutsU (r r' s t : Int) (g : Row) : Prop :=
  let P := z r r' s t g + g.2.2
  let Q := P + g.1 + g.2.1
  P < P + g.1 ∧ Q < P + g.1 ∧ a s t g < P + g.1

/-- O+a+b strictly exceeds O+a, O+b and Q on h. -/
def cutsAB (r r' s t : Int) (h : Row) : Prop :=
  let L := a s t h + b r r' h
  a s t h < L ∧ b r r' h < L ∧ L + h.2.2 < L

/-- Z strictly exceeds O, O+b and P on k. -/
def cutsZ (r r' s t : Int) (k : Row) : Prop :=
  let Z := z r r' s t k
  0 < Z ∧ b r r' k < Z ∧ Z + k.2.2 < Z

theorem fg_bounds {r r' s t : Int} (base : lower r r' s t)
    {f g : Row} (fv : cutsV r r' s t f) (gu : cutsU r r' s t g) :
    f.1 < 0 ∧ 0 < f.2.1 ∧ 0 < g.1 ∧ g.2.1 < 0 ∧
    s + t ≤ f.2.2 ∧ r + r' ≤ g.2.2 := by
  obtain ⟨hs, hr, ht, ht', _⟩ := base
  unfold cutsV z a at fv
  unfold cutsU z b at gu
  have hf : f.1 < 0 ∧ 0 < f.2.1 := by omega
  have hg : 0 < g.1 ∧ g.2.1 < 0 := by omega
  have ef : (t - 1) * (-f.1) + s * f.2.1 < f.2.2 := by grind
  have eg : r' * g.1 + (r - 1) * (-g.2.1) < g.2.2 := by grind
  have l₁ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ -f.1 by omega) (show 0 ≤ t - 1 by omega)
  have l₂ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ f.2.1 by omega) hs
  have l₃ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ g.1 by omega) (show 0 ≤ r' by omega)
  have l₄ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ -g.2.1 by omega) (show 0 ≤ r - 1 by omega)
  omega

theorem h_signs {r r' s t : Int} (base : lower r r' s t)
    {h : Row} (hab : cutsAB r r' s t h) :
    0 < h.1 ∧ 0 < h.2.1 ∧ h.2.2 < 0 := by
  obtain ⟨hs, hr, ht, ht', bez⟩ := base
  unfold cutsAB at hab
  have ha : 0 < a s t h := by omega
  have hb : 0 < b r r' h := by omega
  have hu : h.1 = r * a s t h + s * b r r' h := by
    unfold a b
    have he := congrArg (fun d => d * h.1) bez
    grind
  have hv : h.2.1 = r' * a s t h + t * b r r' h := by
    unfold a b
    have he := congrArg (fun d => d * h.2.1) bez
    grind
  have pu := Int.mul_pos (show 0 < r by omega) ha
  have qu := Int.mul_nonneg hs (show 0 ≤ b r r' h by omega)
  have pv := Int.mul_pos (show 0 < r' by omega) ha
  have qv := Int.mul_pos (show 0 < t by omega) hb
  omega

/-- Eliminate V by taking (s+1) times the first comparison and
    (r-s-1) times the second. The coefficient of U is p-1. -/
theorem k_planar {r r' s t U V : Int} (base : lower r r' s t)
    (ko : (r' + 1 - t) * U < (r - s - 1) * V)
    (kb : (s + 1) * V < (t - 1) * U) : U < 0 ∧ V < 0 := by
  obtain ⟨hs, hr, ht, ht', bez⟩ := base
  have coeff : (r' + 1 - t) * (s + 1) - (r - s - 1) * (t - 1) = r + r' - 1 := by
    grind
  have first := Int.mul_lt_mul_of_pos_left ko (show 0 < s + 1 by omega)
  have second := Int.mul_le_mul_of_nonneg_left
    (Int.le_of_lt kb) (show 0 ≤ r - s - 1 by omega)
  have cancel : (r + r' - 1) * U < 0 := by
    rw [← coeff]
    grind
  have negU : U < 0 := by
    apply Int.lt_of_not_ge
    intro hn
    have prod := Int.mul_nonneg (show 0 ≤ r + r' - 1 by omega) (show 0 ≤ U by omega)
    omega
  refine ⟨negU, ?_⟩
  apply Int.lt_of_not_ge
  intro hn
  have left := Int.mul_nonneg (show 0 ≤ s + 1 by omega) (show 0 ≤ V by omega)
  have right := Int.mul_nonneg (show 0 ≤ t - 1 by omega) (show 0 ≤ -U by omega)
  grind

theorem k_signs {r r' s t : Int} (base : lower r r' s t)
    {k : Row} (kz : cutsZ r r' s t k) :
    k.1 < 0 ∧ k.2.1 < 0 ∧ k.2.2 < 0 := by
  unfold cutsZ z a b at kz
  have ko : (r' + 1 - t) * k.1 < (r - s - 1) * k.2.1 := by grind
  have kb : (s + 1) * k.2.1 < (t - 1) * k.1 := by grind
  have both := k_planar base ko kb
  omega

theorem expansion (A B C D F G X Y T : Int) :
    det (-A,B,F) (C,-D,G) (X,Y,T) =
      (A*D-B*C)*T + (A*Y+B*X)*G + (C*Y+D*X)*F := by
  unfold det
  grind

theorem positive_det {A B C D F G X Y T : Int}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (hf : 0 < F) (hg : 0 < G) (hx : 0 < X) (hy : 0 < Y)
    (hm : 0 ≤ (A*D-B*C)*T) :
    2 * (F+G) ≤ det (-A,B,F) (C,-D,G) (X,Y,T) := by
  rw [expansion]
  have ay := Int.mul_pos ha hy
  have bx := Int.mul_pos hb hx
  have cy := Int.mul_pos hc hy
  have dx := Int.mul_pos hd hx
  have lg := Int.mul_le_mul_of_nonneg_right (show 2 ≤ A*Y+B*X by omega) (Int.le_of_lt hg)
  have lf := Int.mul_le_mul_of_nonneg_right (show 2 ≤ C*Y+D*X by omega) (Int.le_of_lt hf)
  omega

theorem signed_det {A B C D F G : Int} {h k : Row}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (hf : 0 < F) (hg : 0 < G)
    (hh : 0 < h.1 ∧ 0 < h.2.1 ∧ h.2.2 < 0)
    (hk : k.1 < 0 ∧ k.2.1 < 0 ∧ k.2.2 < 0) :
    2 * (F+G) ≤ det (-A,B,F) (C,-D,G) h ∨
    det (-A,B,F) (C,-D,G) k ≤ -(2 * (F+G)) := by
  by_cases hm : A*D-B*C ≤ 0
  · have prod := Int.mul_nonneg (show 0 ≤ -(A*D-B*C) by omega) (show 0 ≤ -h.2.2 by omega)
    rw [Int.neg_mul_neg] at prod
    exact Or.inl (positive_det ha hb hc hd hf hg hh.1 hh.2.1 prod)
  · have prod := Int.mul_nonneg (show 0 ≤ A*D-B*C by omega) (show 0 ≤ -k.2.2 by omega)
    have lowerBound := positive_det ha hb hc hd hf hg
      (show 0 < -k.1 by omega) (show 0 < -k.2.1 by omega) prod
    have flip : det (-A,B,F) (C,-D,G) (-k.1,-k.2.1,-k.2.2) =
        -det (-A,B,F) (C,-D,G) k := by
      unfold det
      grind
    rw [flip] at lowerBound
    exact Or.inr (by omega)

theorem large_det {r r' s t : Int} (base : lower r r' s t)
    {f g h k : Row} (fv : cutsV r r' s t f) (gu : cutsU r r' s t g)
    (hab : cutsAB r r' s t h) (kz : cutsZ r r' s t k) :
    6 ≤ det f g h ∨ det f g k ≤ -6 := by
  obtain ⟨fa, fb, gc, gd, hf, hg⟩ := fg_bounds base fv gu
  have hh := h_signs base hab
  have hk := k_signs base kz
  obtain ⟨_, _, _, _, _⟩ := base
  have bounds := signed_det (show 0 < -f.1 by omega) fb gc (show 0 < -g.2.1 by omega)
    (show 0 < f.2.2 by omega) (show 0 < g.2.2 by omega) hh hk
  rw [Int.neg_neg, Int.neg_neg] at bounds
  change 2 * (f.2.2 + g.2.2) ≤ det f g h ∨ det f g k ≤ -(2 * (f.2.2 + g.2.2)) at bounds
  omega

theorem obstruction {r r' s t : Int} (base : lower r r' s t)
    {f g h k : Row} (fv : cutsV r r' s t f) (gu : cutsU r r' s t g)
    (hab : cutsAB r r' s t h) (kz : cutsZ r r' s t k)
    (bh : det f g h * det f g h ≤ 27) (bk : det f g k * det f g k ≤ 27) : False := by
  rcases large_det base fv gu hab kz with high | low
  · have := Int.mul_le_mul high high (by decide) (by omega)
    omega
  · have neg : 6 ≤ -det f g k := by omega
    have := Int.mul_le_mul neg neg (by decide) (by omega)
    rw [Int.neg_mul_neg] at this
    omega

def dot (x y : Row) : Int := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def cross (x y : Row) : Row :=
  (x.2.1*y.2.2-x.2.2*y.2.1, x.2.2*y.1-x.1*y.2.2, x.1*y.2.1-x.2.1*y.1)

def ternary (x : Row) : Prop :=
  (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ (-1 ≤ x.2.1 ∧ x.2.1 ≤ 1) ∧ (-1 ≤ x.2.2 ∧ x.2.2 ≤ 1)

theorem square_nonneg (x : Int) : 0 ≤ x*x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    have nn := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at nn
    exact nn

theorem norm_nonneg (x : Row) : 0 ≤ dot x x := by
  unfold dot
  exact Int.add_nonneg (Int.add_nonneg (square_nonneg _) (square_nonneg _)) (square_nonneg _)

theorem norm_bound {x : Row} (hx : ternary x) : dot x x ≤ 3 := by
  have small : ∀ i : Int, (-1 ≤ i ∧ i ≤ 1) → i*i ≤ 1 := by
    intro i hi
    have cases : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    rcases cases with e | e | e <;> rw [e] <;> decide
  have h₁ := small _ hx.1
  have h₂ := small _ hx.2.1
  have h₃ := small _ hx.2.2
  unfold dot
  omega

theorem lagrange (x y : Row) :
    dot (cross x y) (cross x y) + dot x y * dot x y = dot x x * dot y y := by
  unfold cross dot
  grind

theorem ternary_bound {x y w : Row} (hx : ternary x) (hy : ternary y) (hw : ternary w) :
    det x y w * det x y w ≤ 27 := by
  have de : det x y w = dot (cross x y) w := by
    unfold det cross dot
    grind
  rw [de]
  have xy := Int.mul_le_mul (norm_bound hx) (norm_bound hy) (norm_nonneg y) (by decide)
  have xy' : dot (cross x y) (cross x y) ≤ 9 := by
    have := lagrange x y
    have := square_nonneg (dot x y)
    omega
  have xyz := Int.mul_le_mul xy' (norm_bound hw) (norm_nonneg w) (by decide)
  have := lagrange (cross x y) w
  have := norm_nonneg (cross (cross x y) w)
  omega

def onBasis (u v e x : Row) : Row := (dot x u, dot x v, dot x e)

theorem change_basis (u v e x y w : Row) :
    det (onBasis u v e x) (onBasis u v e y) (onBasis u v e w) =
      det x y w * det u v e := by
  unfold onBasis dot det
  grind

theorem basis_bound {u v e x y w : Row} (unit : det u v e = 1 ∨ det u v e = -1)
    (hx : ternary x) (hy : ternary y) (hw : ternary w) :
    let d := det (onBasis u v e x) (onBasis u v e y) (onBasis u v e w)
    d*d ≤ 27 := by
  dsimp only
  rw [change_basis]
  have bound := ternary_bound hx hy hw
  rcases unit with one | neg
  · rw [one, Int.mul_one]
    exact bound
  · rw [neg, Int.mul_neg, Int.mul_one, Int.neg_mul_neg]
    exact bound

/-- The four strict cutoffs cannot occur for ternary normals on a common
    unimodular basis. Here e is the third basis vector P-Z. -/
theorem impossible {r r' s t : Int} (base : lower r r' s t)
    {u v e f g h k : Row} (unit : det u v e = 1 ∨ det u v e = -1)
    (tf : ternary f) (tg : ternary g) (th : ternary h) (tk : ternary k)
    (fv : cutsV r r' s t (onBasis u v e f)) (gu : cutsU r r' s t (onBasis u v e g))
    (hab : cutsAB r r' s t (onBasis u v e h)) (kz : cutsZ r r' s t (onBasis u v e k)) : False :=
  obstruction base fv gu hab kz (basis_bound unit tf tg th) (basis_bound unit tf tg tk)

end TradeDet
