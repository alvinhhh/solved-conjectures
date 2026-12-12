import ParikhAssemble
import ParikhOrder
import ParikhInner
import ParikhShape

/-! Equality in the numerical constraints forces one of the two words. -/
namespace ParikhDistance
open Letter

theorem unique_forms {u : ℕ} (hu : 1 ≤ u) {w : Word} (h : Target u (2*u+5) w) :
    w = form u (2*u+5) 1 2 ∨ w = form u (2*u+5) 2 1 := by
  obtain ⟨L,R,M,T,U,hL,hR,hM,hT,hU,hw⟩ :=
    decompose w h.na h.nd (earliest h) (latest h)
  rcases hw with rfl | rfl
  · obtain ⟨hl,hr,hm,hx,hy,hp⟩ := shape hu L R M T U hL hR hM hT hU h
    have he := assemble L R M T U hL hR hM hT hU h hl hr hm hx hy hp
    rcases hp with ⟨ha,hc⟩ | ⟨ha,hc⟩
    · rw [ha,hc] at he
      exact .inl he
    · rw [ha,hc] at he
      exact .inr he
  · exact (impossible hu L R M T U hL hR hM hT hU h).elim

end ParikhDistance
