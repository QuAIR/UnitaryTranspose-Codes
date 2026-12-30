module

public import Transpose.Paths.Route.Basic
public import Transpose.Paths.OriginLaw

@[expose] public section

/-! The marked origin is the analytical conjugate input. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Compiler Matrix Finset
variable {d : ℕ}

theorem origin_projector (hd : 0 < d) (s : Split (originA d)) :
    s.p (1-(d:ℝ)) = (d:ℝ)⁻¹ • ent d := by
  rw [← seed_content hd, origin_p hd]

theorem ent_contraction (d : ℕ) : bare bar (ent d) = Compiler.start d := by
  funext U V
  ext i j
  rw [bare_apply,Compiler.start,bar_mul,bar_adj]
  simp [ent_apply, mul_ite]

theorem route_start (hd : 0 < d) (s : Split (originA d)) :
    EqOn (edge bar (s.p (1-(d:ℝ)))) (Compiler.start d) := by
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have htr : (trace (ent d)).re = (d:ℝ) := by
    rw [← trace_last,last_ent]
    simp
  have hs : (trace ((d:ℝ)⁻¹ • ent d)).re = 1 := by
    rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul, htr,inv_mul_cancel₀ hn]
  rw [origin_projector hd s, edge, hs, div_one, bare_smul, smul_smul,
    mul_inv_cancel₀ hn, one_smul,ent_contraction]
  exact EqOn.refl _

end Transpose.Paths
