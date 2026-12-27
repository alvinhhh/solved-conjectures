import TrGame

/-!
# Exact spectrum of balanced profile lists

A tally records the number of winner-loser pairs and the four differences
of their aggregate class counts. A step inserts any positive integral
number of copies of one pair. In particular, all lists are permitted.
-/

namespace TradeSpectrum

inductive Tally (h : ℤ) : ℤ → ℤ → ℤ → ℤ → ℤ → Prop where
  | empty : Tally h 0 0 0 0 0
  | step {m i j k l : ℤ} {p q : Row} {r : ℤ} :
      Tally h m i j k l → box h p → wins h p → box h q → ¬wins h q → 0 < r →
      Tally h (m+r) (i+r*(p.i-q.i)) (j+r*(p.j-q.j)) (k+r*(p.k-q.k)) (l+r*(p.l-q.l))

def trade (h m : ℤ) : Prop := 0 < m ∧ Tally h m 0 0 0 0

private def amount (h i j k l : ℤ) : ℤ := d h*i + a h*j + b h*k + |c h| * l

private def digit (h i l : ℤ) : ℤ := -(h+2)*i + (if h = 1 then -l else l)

private def ticket (h : ℤ) (p : Row) : ℤ :=
  digit h p.i p.l + (h+2)*h + (if h = 1 then h+2 else -1)

private theorem good {h : ℤ} (hh : 1 ≤ h) {p : Row} (hp : wins h p) :
    quota h ≤ score h p := by
  rcases hp with hlt|rfl|rfl
  · exact hlt.le
  · exact le_rfl
  · exact ((ties hh (rowE h)).mpr (by simp)).2.ge

private theorem good_ticket {h : ℤ} {p : Row} (hp : wins h p) (eq : score h p = quota h) :
    ticket h p = 0 ∨ ticket h p = (h+1)*(h+2) := by
  rcases hp with hlt|rfl|rfl
  · omega
  · left
    by_cases e : h = 1 <;> simp [ticket, digit, rowA, image, fromPlane, last, e]
    all_goals ring
  · right
    by_cases e : h = 1 <;> simp [ticket, digit, rowE, image, fromPlane, last, e]
    all_goals ring

private theorem bad_ticket {h : ℤ} (hh : 1 ≤ h) {q : Row}
    (hq : box h q) (loss : ¬wins h q) (eq : score h q = quota h) :
    ticket h q = h+1 := by
  rcases (ties hh q).mp ⟨hq,eq⟩ with rfl|rfl|rfl|rfl|rfl
  · exact (loss (decisions hh).1).elim
  · exact (loss (decisions hh).2.1).elim
  all_goals
    by_cases e : h = 1 <;> simp [ticket, digit, rowB, rowC, rowD, image, fromPlane, last, e]
  all_goals ring

private theorem invariant {h : ℤ} (hh : 1 ≤ h) {m i j k l : ℤ} (t : Tally h m i j k l) :
    0 ≤ amount h i j k l ∧
    (amount h i j k l = 0 → ∃ u : ℤ, 0 ≤ u ∧ digit h i l + (h+1)*m = (h+1)*(h+2)*u) := by
  induction t with
  | empty =>
    refine ⟨by simp [amount],fun _ => ⟨0,by omega,?_⟩⟩
    simp [digit]
  | @step m i j k l p q r _ _ hp hq hl hr ih =>
    have lo := good hh hp
    have hi : score h q ≤ quota h := le_of_not_gt (fun lt => hl (Or.inl lt))
    have add : amount h (i+r*(p.i-q.i)) (j+r*(p.j-q.j)) (k+r*(p.k-q.k)) (l+r*(p.l-q.l)) =
        amount h i j k l + r*(score h p - score h q) := by
      unfold amount score
      ring
    rw [add]
    have ep := mul_nonneg hr.le (sub_nonneg.mpr (hi.trans lo))
    refine ⟨add_nonneg ih.1 ep, fun eq => ?_⟩
    have prev : amount h i j k l = 0 := by linarith [ih.1]
    have same : score h p = score h q :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show r*(score h p - score h q) = 0 by omega)).resolve_left hr.ne')
    obtain ⟨u,hu,card⟩ := ih.2 prev
    have tq := bad_ticket hh hq hl (by omega)
    have count : digit h (i+r*(p.i-q.i)) (l+r*(p.l-q.l)) + (h+1)*(m+r) =
        (h+1)*(h+2)*u + r*ticket h p := by
      rw [← card]
      unfold ticket digit at tq ⊢
      split <;> split_ifs at tq ⊢ <;> linear_combination -r * tq
    rw [count]
    rcases good_ticket hp (by omega) with a0|a1
    · exact ⟨u, hu, by rw [a0,mul_zero,add_zero]⟩
    · exact ⟨u+r,by omega,by rw [a1]; ring⟩

theorem necessary {h m : ℤ} (hh : 1 ≤ h) (t : trade h m) :
    ∃ u : ℤ, 0 < u ∧ m = (h+2)*u := by
  obtain ⟨u,hu,he⟩ := (invariant hh t.2).2 (by simp [amount])
  have eq : m = (h+2)*u := by
    apply mul_left_cancel₀ (show h+1 ≠ 0 by omega)
    rw [← mul_assoc, ← he]
    simp [digit]
  exact ⟨u,lt_of_le_of_ne hu (by intro e; rw [← e,mul_zero] at eq; exact t.1.ne eq.symm),eq⟩

theorem realizable {h u : ℤ} (hh : 1 ≤ h) (hu : 0 < u) : trade h ((h+2)*u) := by
  obtain ⟨ha,he,hb,hc,hd⟩ := decisions hh
  have ba := ((ties hh (rowA h)).mpr (by simp)).1
  have be := ((ties hh (rowE h)).mpr (by simp)).1
  have bb := ((ties hh (rowB h)).mpr (by simp)).1
  have bc := ((ties hh (rowC h)).mpr (by simp)).1
  have bd := ((ties hh (rowD h)).mpr (by simp)).1
  have t1 := Tally.step Tally.empty ba ha bd hd (mul_pos (show 0 < h by omega) hu)
  have t2 := Tally.step t1 ba ha bb hb hu
  have t3 := Tally.step t2 be he bc hc hu
  refine ⟨mul_pos (by omega) hu,?_⟩
  unfold rowA rowB rowC rowD rowE image fromPlane last at t3
  split_ifs at t3 <;> convert t3 using 1 <;> ring

theorem profile_spectrum {h m : ℤ} (hh : 1 ≤ h) :
    trade h m ↔ ∃ u : ℤ, 0 < u ∧ m = (h+2)*u := by
  constructor
  · exact necessary hh
  · rintro ⟨u,hu,rfl⟩
    exact realizable hh hu

end TradeSpectrum

#print axioms TradeSpectrum.necessary
#print axioms TradeSpectrum.realizable
#print axioms TradeSpectrum.profile_spectrum
