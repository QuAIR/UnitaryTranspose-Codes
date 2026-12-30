module

public import Transpose.Comparison.Robin.SigDeriv
public import Transpose.Comparison.Robin.Factor
public import Transpose.Comparison.Robin.Coarse

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Real MeasureTheory
variable {a b x y : ℝ}

def area (a b x y : ℝ) := ∫ z in x..y, (axis a b z)^2

theorem axis_ge (a b z : ℝ) : A (p (mid a b) z) ≤ axis a b z := by
  have he := eps_nonneg a b
  have ha := Mean.Apos (p_pos (mid a b) z) (p_lt _ _)
  have hl := Mean.Ale (p (mid a b) z)
  rw [axis, Mean.R,le_div_iff₀ (Mean.Bpos he (p_pos _ _) (p_lt _ _))]
  apply le_trans (b := A (p (mid a b) z)*(1+eps a b)) _ (le_of_eq (mul_comm _ _))
  apply mul_le_mul_of_nonneg_left _ ha.le
  unfold B
  linarith only [he,mul_le_mul_of_nonneg_left hl he]

theorem mass_eq (a b x y : ℝ) :
    c a b ^ 2 * (∫ z in x..y, g a b z) =
      L (eps a b) (p (mid a b) y) - L (eps a b) (p (mid a b) x) +
      Mean.ρ (eps a b) * area a b x y := by
  have he (z : ℝ) :
      c a b^2 * g a b z = (q a z + q b z)/2 + Mean.ρ (eps a b) * axis a b z ^ 2 := by
    rw [← p_spread,q,q]
    linarith only [g_times_c a b z]
  have hi : Continuous (fun t => q a t + q b t) := (q_cont a).add (q_cont b)
  have ha : Continuous (fun t => Mean.ρ (eps a b) * axis a b t ^ 2) :=
    continuous_const.mul ((axis_cont a b).pow 2)
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_add ((hi.div_const 2).intervalIntegrable _ _)
    (ha.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,← p_mean,← p_mean]
  congr 1
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => (p a z+p b z)/2)
    (fun z _ => ((p_has a z).add (p_has b z)).div_const 2)
    ((hi.div_const 2).intervalIntegrable _ _)

theorem mass_ge (a b : ℝ) (hxy : x ≤ y) :
    p (mid a b) y - p (mid a b) x ≤ c a b ^ 2 * (∫ z in x..y, g a b z) := by
  have hi := (q_cont (mid a b)).intervalIntegrable (μ := volume) x y
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := p (mid a b)) (f' := q (mid a b)) (fun z _ => p_has _ z) hi,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hxy hi
    ((continuous_const.mul (g_cont a b)).intervalIntegrable _ _)
  intro z _
  have hr := axis_ge a b z
  rw [axis_eq,A] at hr
  simp only [q, Pi.mul_apply]
  linarith only [hr]

theorem area_ge (a b : ℝ) (hxy : x ≤ y) :
    Mean.massLB (p (mid a b) x) (1-p (mid a b) y) ≤ area a b x y := by
  have hd (z : ℝ) : HasDerivAt (fun t => Mean.area (p (mid a b) t))
      (A (p (mid a b) z) ^ 2) z := by
    have hv := p_has (mid a b) z
    convert (hv.pow 2).sub ((hv.pow 3).const_mul (2/3)) using 1
    · rfl
    simp only [A,q];ring
  have hp := p_cont (mid a b)
  have hc : Continuous (fun z => A (p (mid a b) z)^2) :=
    (hp.mul (continuous_const.sub hp)).pow 2
  have hi := hc.intervalIntegrable (μ := volume) x y
  rw [Mean.area_eq,sub_sub_cancel,← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hd z) hi,area]
  apply intervalIntegral.integral_mono_on hxy hi (((axis_cont a b).pow 2).intervalIntegrable _ _)
  exact fun z _ => pow_le_pow_left₀ (Mean.Apos (p_pos _ _) (p_lt _ _)).le (axis_ge a b z) 2

theorem area_slope (a b : ℝ) (hxy : x ≤ y) :
    axis a b x ^ 2 - axis a b y ^ 2 ≤ area a b x y := by
  have hd (z : ℝ) : HasDerivAt (fun t => -(axis a b t)^2)
      ((axis a b z)^2*(p a z + p b z - 1)) z := by
    convert ((axis_has a b z).pow 2).neg using 1
    ring
  have hc : Continuous (fun z => axis a b z ^ 2 * (p a z + p b z - 1)) :=
    ((axis_cont a b).pow 2).mul (((p_cont a).add (p_cont b)).sub continuous_const)
  have hi := hc.intervalIntegrable (μ := volume) x y
  rw [show axis a b x ^ 2 - axis a b y ^ 2 = -(axis a b y)^2 - (-(axis a b x)^2) by ring,
    ← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hi,area]
  apply intervalIntegral.integral_mono_on hxy hi (((axis_cont a b).pow 2).intervalIntegrable _ _)
  intro z _
  exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [p_lt a z, p_lt b z])

end Transpose.Robin.Sig
