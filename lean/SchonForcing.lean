import SchonDefs

noncomputable section
open Classical
namespace RankKernel.Schon
variable {F J : Type} [Field F] [Fintype F] [Fintype J]

private def parityLinear : Free F J →ₗ[F] F where
  toFun := parity
  map_add' x y := by simp [parity, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [parity, Finset.mul_sum, mul_left_comm]

private def totalLinear : Free F J →ₗ[F] (J → F) where
  toFun := total
  map_add' x y := by funext j; simp [total, Finset.sum_add_distrib]
  map_smul' c x := by funext j; simp [total, Finset.mul_sum]

private def formLinear (a : J → F) : (J → F) →ₗ[F] F where
  toFun b := ∑ j, a j * b j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

private theorem parity_single (j : J) (a : Fˣ) (t : F) :
    parity (Pi.single (j, a) t) = (a : F) * t := by
  simp [parity, Pi.single_apply, mul_ite]

omit [Fintype J] in
private theorem total_single (j : J) (a : Fˣ) (t : F) :
    total (Pi.single (j, a) t) = Pi.single j t := by
  funext i
  by_cases hi : i = j <;> simp [total, Pi.single_apply, hi]

private def permute {I : Type} (p : I → Equiv.Perm F) (x : I → F) : I → F :=
  fun i => p i (x i)

omit [Fintype F] in
private theorem permute_single {I : Type} [DecidableEq I] (p : I → Equiv.Perm F) (hp : ∀ i, p i 0 = 0)
    (i : I) (t : F) : permute p (Pi.single i t) = Pi.single i (p i t) := by
  funext k
  by_cases hk : k = i <;> simp [permute, hk, hp]

omit [Fintype F] in
private theorem permute_pair {I : Type} [DecidableEq I] (p : I → Equiv.Perm F) (hp : ∀ i, p i 0 = 0)
    {i j : I} (hij : i ≠ j) (s t : F) :
    permute p (Pi.single i s + Pi.single j t) =
      permute p (Pi.single i s) + permute p (Pi.single j t) := by
  funext k
  by_cases hk : k = i <;> simp [permute, Pi.single_apply, hk, hij, hp]

omit [Fintype F] in
private theorem eval_single {I : Type} [DecidableEq I] (l : (I → F) →ₗ[F] F) (i : I) (t : F) :
    l (Pi.single i t) = t * l (Pi.single i 1) := by
  have e : (Pi.single i t : I → F) = t • Pi.single i (1 : F) := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [e, map_smul, smul_eq_mul]

private theorem additive_on_pairs [Nontrivial J]
    (u : J × Fˣ → Equiv.Perm F) (v : J → Equiv.Perm F) (g : Equiv.Perm F)
    (hu : ∀ i, u i 0 = 0) (hv : ∀ i, v i 0 = 0)
    (L : Free F J →ₗ[F] F) (M : (J → F) →ₗ[F] F)
    (h : ∀ x, g (parity x) = L (permute u x) + M (permute v (total x))) :
    ∀ s t, g (s + t) = g s + g t := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne J
  intro s t
  let x : Free F J := Pi.single (i, 1) s
  let y : Free F J := Pi.single (j, 1) t
  have hx : parity x = s := by simp [x, parity_single]
  have hy : parity y = t := by simp [y, parity_single]
  have hxy : parity (x + y) = parity x + parity y := map_add parityLinear x y
  have htot : total (x + y) = total x + total y := map_add totalLinear x y
  have hu' : permute u (x + y) = permute u x + permute u y :=
    permute_pair u hu (i := (i, 1)) (j := (j, 1)) (by simp [hij]) s t
  have hv' : permute v (total (x + y)) = permute v (total x) + permute v (total y) := by
    rw [htot, show total x = Pi.single i s from total_single i 1 s,
      show total y = Pi.single j t from total_single j 1 t, permute_pair v hv hij]
  rw [← hx, ← hy, ← hxy, h, hu', hv', map_add, map_add, h, h, add_add_add_comm]

private theorem recover_coefficients
    (u : J × Fˣ → Equiv.Perm F) (v : J → Equiv.Perm F) (g : Equiv.Perm F)
    (hu : ∀ i, u i 0 = 0) (hv : ∀ i, v i 0 = 0) (hg : g 0 = 0)
    (L : Free F J →ₗ[F] F) (M : (J → F) →ₗ[F] F)
    (h : ∀ x, g (parity x) = L (permute u x) + M (permute v (total x))) :
    ∀ j : J, ∃ a : F, ∀ t : F, M (Pi.single j (v j t)) = g (a * t) := by
  intro j
  by_cases hM : M (Pi.single j 1) = 0
  · exact ⟨0, fun t => by rw [eval_single, hM, mul_zero, zero_mul, hg]⟩
  have hne : M (Pi.single j (v j 1)) ≠ 0 := by
    rw [eval_single]
    exact mul_ne_zero (fun h' => one_ne_zero ((v j).injective (h'.trans (hv j).symm))) hM
  let a : Fˣ := Units.mk0 (g.symm (M (Pi.single j (v j 1)))) (by
    intro h'
    apply hne
    rw [← g.apply_symm_apply (M (Pi.single j (v j 1))), h', hg])
  have ha : g a = M (Pi.single j (v j 1)) := g.apply_symm_apply _
  have hsingle (t : F) :
      g ((a : F) * t) = u (j, a) t * L (Pi.single (j, a) 1) + M (Pi.single j (v j t)) := by
    have e := h (Pi.single (j, a) t)
    rw [parity_single, total_single, permute_single u hu, permute_single v hv, eval_single L] at e
    exact e
  have e := hsingle 1
  rw [mul_one, ha, eq_comm, add_eq_right] at e
  have hL : L (Pi.single (j, a) 1) = 0 := (mul_eq_zero.mp e).resolve_left
    (fun h' => one_ne_zero ((u (j, a)).injective (h'.trans (hu _).symm)))
  exact ⟨a, fun t => by rw [hsingle, hL, mul_zero, zero_add]⟩

/-- A linear graph after coordinatewise permutations fixing zero was already linear
on the ensemble. Two different blocks suffice to force additivity of the output. -/
theorem force_graph [Nontrivial J] (B : Set (J → F)) (f : (J → F) → F)
    (hz : 0 ∈ B) (hf : f 0 = 0)
    (u : J × Fˣ → Equiv.Perm F) (v : J → Equiv.Perm F) (g : Equiv.Perm F)
    (hu : ∀ i, u i 0 = 0) (hv : ∀ i, v i 0 = 0) (hg : g 0 = 0)
    (h : ∃ l : (Free F J × (J → F)) →ₗ[F] F,
      ∀ w ∈ change u v g '' ensemble B f, w.2 = l w.1) :
    ∃ l : (Free F J × (J → F)) →ₗ[F] F, ∀ w ∈ ensemble B f, w.2 = l w.1 := by
  obtain ⟨l, hl⟩ := h
  let L := l.comp (LinearMap.inl F (Free F J) (J → F))
  let M := l.comp (LinearMap.inr F (Free F J) (J → F))
  have he (x : Free F J) (b : J → F) (hb : b ∈ B) :
      g (parity x + f b) = L (permute u x) + M (permute v (b + total x)) := by
    change g _ = l (permute u x, 0) + l (0, permute v (b + total x))
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact hl _ ⟨word x b (f b), ⟨x, b, hb, rfl⟩, rfl⟩
  have hbase (x : Free F J) :
      g (parity x) = L (permute u x) + M (permute v (total x)) := by
    simpa only [hf, add_zero, zero_add] using he x 0 hz
  let G : F →+ F := ⟨⟨g, hg⟩, additive_on_pairs u v g hu hv L M hbase⟩
  choose a ha using recover_coefficients u v g hu hv hg L M hbase
  have hform (b : J → F) (hb : b ∈ B) : f b = formLinear a b := by
    apply g.injective
    have hu0 : permute u 0 = 0 := funext hu
    have hp0 : parity (0 : Free F J) = 0 := map_zero parityLinear
    have ht0 : total (0 : Free F J) = 0 := map_zero totalLinear
    have e := he 0 b hb
    rw [hp0, ht0, zero_add, add_zero, hu0, map_zero, zero_add] at e
    rw [e, ← Finset.univ_sum_single (permute v b), map_sum]
    change (∑ j, M (Pi.single j (v j (b j)))) = G (∑ j, a j * b j)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => ha j (b j))
  let p := LinearMap.fst F (Free F J) (J → F)
  let q := LinearMap.snd F (Free F J) (J → F)
  refine ⟨parityLinear.comp p + (formLinear a).comp (q - totalLinear.comp p), ?_⟩
  rintro _ ⟨x, b, hb, rfl⟩
  change parity x + f b = parity x + formLinear a (b + total x - total x)
  rw [add_sub_cancel_right, hform b hb]

end RankKernel.Schon
