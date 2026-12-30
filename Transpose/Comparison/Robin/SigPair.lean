module

public import Transpose.Comparison.Robin.Sig

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Real

def mid (a b : ℝ) := (a+b)/2
def eps (a b : ℝ) := c a b - 1
def axis (a b z : ℝ) := Mean.R (eps a b) (p (mid a b) z)

theorem eps_nonneg (a b : ℝ) : 0 ≤ eps a b := sub_nonneg.mpr (c_ge _ _)
theorem eps_eq (a b : ℝ) : 1 + eps a b = c a b := by unfold eps;ring
theorem axis_pos (a b z : ℝ) : 0 < axis a b z :=
  Mean.Rpos (eps_nonneg _ _) (p_pos _ _) (p_lt _ _)

private def U (a b z : ℝ) := exp ((mid a b - z)/2)
private def V (a b : ℝ) := exp ((b-a)/4)
private theorem U_pos (a b z : ℝ) : 0 < U a b z := exp_pos _
private theorem V_pos (a b : ℝ) : 0 < V a b := exp_pos _

variable (a b z : ℝ)

private theorem v2 : exp ((b-a)/2) = V a b ^ 2 := by
  unfold V
  rw [sq,← Real.exp_add]
  congr 1;ring

private theorem pa : p a z = V a b / (V a b + U a b z) := by
  have h : exp ((a-z)/2) = U a b z / V a b := by
    unfold U V mid
    rw [← Real.exp_sub];congr 1;ring
  have hv := V_pos a b
  have hu := U_pos a b z
  rw [p,h];field_simp

private theorem pb : p b z = 1 / (1 + U a b z * V a b) := by
  unfold p U V mid
  rw [← Real.exp_add]
  congr 3;ring

private theorem pm : p (mid a b) z = 1/(1+U a b z) := rfl

private theorem cv : c a b = (1 + V a b ^ 2)/(2*V a b) := by
  rw [c,Real.cosh_eq,Real.exp_neg]
  unfold V
  field_simp
  ring

private theorem gv : g a b z = U a b z * V a b ^ 2 /
    ((1+V a b^2)*(V a b+U a b z)*(1+U a b z*V a b)) := by
  have hh : cosh ((z-(a+b)/2)/2) = (1+U a b z ^ 2)/(2*U a b z) := by
    rw [show (z-(a+b)/2)/2 = -((mid a b-z)/2) by unfold mid;ring,
      Real.cosh_neg, Real.cosh_eq, Real.exp_neg]
    unfold U
    field_simp
    ring
  have hv := V_pos a b
  have hu := U_pos a b z
  rw [g,cv,hh];field_simp;ring

private theorem bv :
    B (eps a b) (p (mid a b) z) =
      (V a b + U a b z)*(1+U a b z * V a b) / (V a b*(1+U a b z)^2) := by
  have hv := V_pos a b
  have hu := U_pos a b z
  unfold B A eps
  rw [pm,cv];field_simp;ring

theorem p_mean :
    (p a z+p b z)/2 = L (eps a b) (p (mid a b) z) := by
  have hv := V_pos a b
  have hu := U_pos a b z
  rw [L,bv,pm,pa a b,pb a b,eps,cv,A]
  field_simp;ring

theorem axis_eq : axis a b z = 2*c a b ^ 2*g a b z := by
  have hv := V_pos a b
  have hu := U_pos a b z
  rw [axis,Mean.R,bv,eps_eq,pm,gv,cv,A]
  field_simp;ring

theorem g_pair : g a b z = p a z * (1-p b z) / (1+exp ((b-a)/2)) := by
  have hv := V_pos a b
  have hu := U_pos a b z
  rw [pa a b,pb a b,gv,v2]
  field_simp;ring

theorem p_gap : p a z-p b z =
    (exp ((b-a)/2) - exp (-((b-a)/2))) * g a b z := by
  have hv := V_pos a b
  have hu := U_pos a b z
  rw [pa a b,pb a b,gv,Real.exp_neg,v2]
  field_simp;ring

theorem q_pair : q a z * q b z = c a b ^ 2 * g a b z ^ 2 := by
  have hv := V_pos a b
  have hu := U_pos a b z
  rw [q,q,pa a b,pb a b,gv,cv]
  field_simp;ring

theorem p_spread :
    (p a z - p b z)^2 / 4 = Mean.ρ (eps a b) * axis a b z ^ 2 := by
  have hv := V_pos a b
  have hu := U_pos a b z
  rw [Mean.ρ,eps_eq,axis_eq,eps,pa a b,pb a b,gv,cv]
  field_simp;ring

theorem J_eq :
    J a b z = 8*g a b z*((1-L (eps a b) (p (mid a b) z))^2 +
      Mean.ρ (eps a b) * axis a b z ^ 2/3) := by
  rw [J,p_mean,← p_spread]
  ring

end Transpose.Robin.Sig
