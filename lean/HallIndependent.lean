import HallPacking
import HallTranslations

/-! For a factor of a coprime direct product, one may scale the projected
steps by a unit and scale the remaining coordinates arbitrarily. -/

namespace HallShift

variable {I P Q : Type} [Fintype I] [AddCommGroup P] [AddCommGroup Q]
    [Fintype P] [Fintype Q] {a : I → P × Q} {B : Set (P × Q)}

theorem Code.scale (h : Code a B)
    (cop : (Fintype.card P).Coprime (Fintype.card Q))
    (size : Fintype.card I ∣ Fintype.card P)
    {k : ℕ} (hk : k.Coprime (Fintype.card P)) (l : ℕ) :
    Code (fun i => (k • (a i).1,l • (a i).2)) B := by
  obtain ⟨n,hp,hq⟩ := Nat.chineseRemainder cop k l
  let m := n + Fintype.card P * Fintype.card Q
  have hm : 0 < m := Nat.add_pos_right n (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  have ep : m ≡ k [MOD Fintype.card P] := by
    change m % Fintype.card P = _
    rw [show m = n + Fintype.card P * Fintype.card Q from rfl,Nat.add_mul_mod_self_left]
    exact hp
  have eq : m ≡ l [MOD Fintype.card Q] := by
    change m % Fintype.card Q = _
    rw [show m = n + Fintype.card P * Fintype.card Q from rfl,Nat.add_mul_mod_self_right]
    exact hq
  have hc : m.Coprime (Fintype.card P) := ep.gcd_eq.trans hk
  have e (i : I) : m • a i = (k • (a i).1,l • (a i).2) :=
    Prod.ext (nsmul_congr ep _) (nsmul_congr eq _)
  simpa only [e] using h.multiplier m hm (hc.of_dvd_right size)

theorem Code.cross (h : Code a B)
    (cop : (Fintype.card P).Coprime (Fintype.card Q))
    (size : Fintype.card I ∣ Fintype.card P)
    {k l : ℕ} (hk : k.Coprime (Fintype.card P))
    {i j : I} {x y : P × Q} (hx : x ∈ B) (hy : y ∈ B)
    (e : k • ((a i).1 - (a j).1) = x.1 - y.1)
    (f : l • ((a i).2 - (a j).2) = x.2 - y.2) : i = j := by
  apply (h.scale cop size hk l).no_overlap hx hy
  rw [smul_sub] at e f
  exact Prod.ext e f

theorem Code.erase (h : Code a B)
    (cop : (Fintype.card P).Coprime (Fintype.card Q))
    (size : Fintype.card I ∣ Fintype.card P) :
    Function.Injective (fun i => (a i).1) := by
  intro i j e
  apply (h.scale cop size (Nat.coprime_one_left _) 0).injective
  simp only [one_smul,zero_smul]
  exact Prod.ext e rfl

end HallShift
