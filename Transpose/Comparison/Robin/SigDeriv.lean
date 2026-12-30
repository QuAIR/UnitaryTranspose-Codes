module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Transpose.Comparison.Robin.SigPair

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Real

variable (a b z : ℝ)

theorem axis_pair : axis a b z = (p a z+p b z)/2 - p a z * p b z := by
  have h := Mean.ident (eps_nonneg a b) (p_pos (mid a b) z) (p_lt _ _)
  change A (L _ _) = axis a b z - Mean.ρ _ * axis a b z ^ 2 at h
  rw [← p_spread, ← p_mean,A] at h
  linarith only [h]

theorem g_times_c : 4*c a b ^ 2*g a b z = p a z+p b z-2*p a z*p b z := by
  linarith only [axis_pair a b z,axis_eq a b z]

theorem g_has : HasDerivAt (g a b) (-T a b z/4) z := by
  have hd := ((p_has a z).mul ((p_has b z).const_sub 1)).div_const
    (1+exp ((b-a)/2))
  convert hd using 1
  · ext t
    exact g_pair a b t
  rw [T,g_pair,q,q]
  ring

theorem g_cont : Continuous (g a b) :=
  continuous_iff_continuousAt.mpr fun u => (g_has _ _ u).continuousAt

theorem axis_has :
    HasDerivAt (axis a b) (axis a b z * (1-p a z-p b z)/2) z := by
  convert (g_has a b z).const_mul (2*c a b ^ 2) using 1
  · ext t
    exact axis_eq a b t
  rw [axis_eq,T]
  ring

theorem axis_cont : Continuous (axis a b) :=
  continuous_iff_continuousAt.mpr fun u => (axis_has _ _ u).continuousAt

def baseSlope (a b z : ℝ) := 1-4*(q a z+q b z)

theorem T_has :
    HasDerivAt (T a b) (4*q a z*q b z - g a b z*baseSlope a b z) z := by
  convert ((g_has a b z).const_mul 2).mul
    (((p_has a z).add (p_has b z)).sub_const 1) using 1
  · rfl
  rw [mul_assoc, q_pair, baseSlope,T,q,q,Pi.add_apply]
  linarith only [congrArg (fun t => t*g a b z) (g_times_c a b z)]

theorem T_cont : Continuous (T a b) :=
  continuous_iff_continuousAt.mpr fun u => (T_has _ _ u).continuousAt

theorem T_abs : |T a b z| ≤ 2*g a b z := by
  rw [T,abs_mul,abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (g_pos _ _ _))]
  apply mul_le_of_le_one_right (by have := g_pos a b z; positivity)
  exact abs_le.mpr ⟨by linarith [p_pos a z,p_pos b z],by linarith [p_lt a z,p_lt b z]⟩

theorem JT_has : HasDerivAt (fun t => J a b t + 2*T a b t)
    (-(T a b z)*baseSlope a b z) z := by
  have ha := p_has a z
  have hb := p_has b z
  have hd := g_has a b z
  have hj := (hd.const_mul 8).mul
    (((((ha.add hb).div_const 2).const_sub 1).pow 2).add (((ha.sub hb).pow 2).div_const 12))
  have ht := ((hd.const_mul 2).mul ((ha.add hb).sub_const 1)).const_mul 2
  convert hj.add ht using 1
  · rfl
  simp only [baseSlope, T, q, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  ring

theorem J_has : HasDerivAt (J a b)
    (-T a b z*baseSlope a b z - 2*(4*q a z*q b z - g a b z*baseSlope a b z)) z := by
  convert (JT_has a b z).sub ((T_has a b z).const_mul 2) using 1
  ext t
  simp

theorem J_cont : Continuous (J a b) :=
  continuous_iff_continuousAt.mpr fun u => (J_has _ _ u).continuousAt

end Transpose.Robin.Sig
