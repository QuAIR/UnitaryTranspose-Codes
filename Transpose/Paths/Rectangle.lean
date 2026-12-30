module

public import Transpose.Paths.RectangleTrace
public import Transpose.Paths.RectanglePhase

@[expose] public section

/-! A single legal history ending in a rectangle has rank one, has just
the first empty column as its mark, and carries a determinant character.
The rank statement concerns an individual history before equal shapes
are merged. The scalar action applies to the merged sector as well. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Cells Compiler
variable {d k : ℕ} {l : List ℕ} {T : Theory d}

theorem Sector.reset_det (p : Sector T) (he : p.h = rect d k) (hk : 1 ≤ k) :
    EqOn (p.mark k) (phase (fun U => U.det^(k-1))) := by
  rw [Sector.mark, p.full he]
  exact route_reset (lt_of_lt_of_le (by decide : 0 < 2) p.dim)
    p.proj p.nz (fun _ hu => p.det_rect he hk hu)

namespace Rectangle

def history (hd : 2 ≤ d) (l : List ℕ) : State d :=
  (tower hd).run (tower hd).origin l

theorem history_line (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hl : Growth d (rect d k) (seed d) l) : Line (history hd l).p.P := by
  let s := history hd l
  have eq : s.Same ((tower hd).rep (rect d k)) :=
    (tower hd).order_independent hl (Tower.order_valid (Tower.rect_valid hk)) (tower hd).first
  have hm : (trace s.p.P).re = 1 := eq.size.trans (mass_rect hd hk)
  refine ⟨s.p.proj, ?_⟩
  change trace s.p.P = 1
  rw [← s.p.proj.real_trace, hm, Complex.ofReal_one]

/-- A rectangular parent in the concrete tensor tower, for any legal
order of additions. The terminal kernel uses the same determinant phase. -/
theorem single_history (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hl : Growth d (rect d k) (seed d) l) :
    let s := history hd l
    s.p.P.rank = 1 ∧ s.p.cell k = up (Fin d) s.p.P ∧
      (∀ U : Op d, Iso U → s.T.R U * s.p.P = U.det^(k-1) • s.p.P) ∧
      EqOn (s.p.mark k) (phase (fun U => U.det^(k-1))) := by
  let s := history hd l
  have he : s.p.h = rect d k := (tower hd).run_shape hl (tower hd).first
  exact ⟨(history_line hd hk hl).rank_one, s.p.full he,
    fun _ hu => s.p.det_rect he hk hu, s.p.reset_det he hk⟩

end Rectangle
end Transpose.Paths
