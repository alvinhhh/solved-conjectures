import PeakCorner

/-! Constancy on the translated fiber propagates to the whole larger fiber. -/
namespace PeakChain
variable {ι : Type*} [Fintype ι] [Nontrivial ι] {a : ι → ℕ}
  {p n h t : ℕ} {C : (ι → ℕ) → Prop}

def Attached (a : ι → ℕ) (n t : ℕ) (C : (ι → ℕ) → Prop) (v : ι → ℕ) :=
  ∀ z, mass a z = n → (C v ↔ C (shift t z))

private theorem wide (ha : ∀ i, 0 < a i) (ht : total a * t = p) (hc : Connected a n h)
    (he : ConstantEdges a (n+p) h C) {v : ι → ℕ} (hv : mass a v = n+p)
    {i j : ι} (hij : j ≠ i) (hi : 2*p ≤ v i) (hj : 2*p ≤ v j) :
    Attached a n t C v := by
  classical
  obtain ⟨r,hr⟩ := at_peak v
  obtain ⟨s,hs,hvs⟩ : ∃ s, s ≠ r ∧ 2*p ≤ v s := by
    by_cases e : i = r
    · exact ⟨j,e ▸ hij,hj⟩
    · exact ⟨i,e,hi⟩
  obtain ⟨w,hw,hw',e⟩ := fill (h := h) ha ht r s hs hvs hr
  let u := fun k => w k - t
  have eq : shift t u = w := funext fun k => Nat.sub_add_cancel (hw' k)
  have sm : ∀ x, mass a (shift t x) = mass a x + p := fun x => by rw [shift_mass,ht]
  have hu : mass a u = n := by
    have := sm u
    rw [eq,hw,hv] at this
    omega
  intro z hz
  have const : ConstantEdges a n h (fun x => C (shift t x)) := by
    intro x y hx hy ed
    exact he _ _ (by rw [sm,hx]) (by rw [sm,hy])
      (link_iff.mp (shift_link (link_iff.mpr ed) t))
  have q : C (shift t u) ↔ C (shift t z) := hc _ const u z hu hz
  rw [eq] at q
  exact (he _ _ hv (hw.trans hv) (link_iff.mp e)).trans q

private theorem raised [DecidableEq ι] (ha : ∀ i, 0 < a i) (ht : total a * t = p)
    (hn : total a * (3*p + 2*p*total a) < n) (hc : Connected a n h)
    (he : ConstantEdges a (n+p) h C) (i : ι) (d : ℕ) (hd : a i * d = p)
    {u : ι → ℕ} (hu : mass a u = n) (hi : narrow p i u) :
    Attached a n t C (raiseAt i d u) := by
  have bm : ∀ x, mass a x = n → mass a (raiseAt i d x) = n+p :=
    fun x hx => by rw [raise_mass,hd,hx]
  let D := fun x => narrow p i x → Attached a n t C (raiseAt i d x)
  have follow : ∀ x y, mass a x = n → mass a y = n → Link h x y → D y → D x := by
    intro x y hx hy edge dy thin
    have hb := corner_height hn hx thin
    by_cases hh : h < p
    · obtain ⟨hyi,e⟩ := boost hh thin (by omega) edge d
      have next : Attached a n t C (raiseAt i d y) := by
        by_cases ty : narrow p i y
        · exact dy ty
        · unfold narrow at ty
          push Not at ty
          obtain ⟨j,hj,hyj⟩ := ty
          exact wide ha ht hc he (bm y hy) hj (by simp only [raiseAt,↓reduceIte]; omega)
            (by simpa [raiseAt,hj] using hyj)
      exact fun z hz => (he _ _ (bm x hx) (bm y hy) (link_iff.mp e)).trans (next z hz)
    · have hd' := Nat.le_mul_of_pos_left d (ha i)
      have ht' := Nat.le_mul_of_pos_left t ((ha i).trans_le (small_term a i))
      obtain ⟨r,hr⟩ := at_peak x
      have em (x : ι → ℕ) (hx : mass a x = n) : mass a (shift t x) = n+p := by
        rw [shift_mass,hx,ht]
      have const : ConstantEdges a n h (fun x => C (shift t x)) := by
        intro z v hz hv ed
        exact he _ _ (em z hz) (em v hv) (link_iff.mp (shift_link (link_iff.mpr ed) t))
      intro z hz
      exact (he _ _ (bm x hx) (em x hx) (link_iff.mp (large_edge x i
        (d:=d) (h:=h) (t:=t) (by omega) (by omega) r hr))).trans (hc _ const x z hx hz)
  have hD : ConstantEdges a n h D := by
    intro x y hx hy e
    refine ⟨follow y x hy hx ?_,follow x y hx hy (link_iff.mpr e)⟩
    obtain ⟨r,hr⟩ := link_iff.mpr e
    exact ⟨r,fun j => by have := hr j; omega⟩
  obtain ⟨z,hz,off⟩ := turn ha hn i hu
  exact (hc _ hD z u hz hu).mp (fun e => (off e).elim) hi

theorem propagate (ha : ∀ i, 0 < a i) (ht : total a * t = p) (hd : ∀ i, a i ∣ p)
    (hn : total a * (3*p + 2*p*total a) < n) (hc : Connected a n h) :
    Connected a (n+p) h := by
  classical
  intro C he
  have attach : ∀ v, mass a v = n+p → Attached a n t C v ∧ ∃ z, mass a z = n := by
    intro v hv
    obtain ⟨i,hi⟩ := at_peak v
    obtain ⟨k,hk⟩ := big_peak (a:=a) (v:=v) (b:=3*p+2*p*total a) (by omega)
    obtain ⟨d,hd'⟩ := hd i
    have hvd := Nat.le_mul_of_pos_left d (ha i)
    obtain ⟨u,hu⟩ := remove_mass v i d (by have := hi k; omega)
    have hm := raise_mass a u i d
    rw [hu,hv,← hd'] at hm
    have hold : mass a u = n := by omega
    refine ⟨?_,u,hold⟩
    by_cases e : narrow p i u
    · rw [← hu]
      exact raised ha ht hn hc he i d hd'.symm hold e
    · unfold narrow at e
      push Not at e
      obtain ⟨j,hj,ej⟩ := e
      have h' : v j = u j := by rw [← hu]; simp [raiseAt,hj]
      exact wide ha ht hc he hv hj (by have := hi k; omega) (by omega)
  intro u v hu hv
  obtain ⟨a₁,z,hz⟩ := attach u hu
  exact (a₁ z hz).trans ((attach v hv).1 z hz).symm

end PeakChain
