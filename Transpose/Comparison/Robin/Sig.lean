module

public import Transpose.Comparison.Robin.Mean
public import Transpose.Comparison.GlobalSmooth
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Logistic coordinates for the pressure profile and its two-mark comparison. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Real Finset

def p (a z : ℝ) := 1 / (1 + exp ((a-z)/2))
def q (a z : ℝ) := p a z * (1-p a z) / 2
def h (n : ℕ) (r : Marks) (z : ℝ) :=
  z - 4 * ∑ i ∈ range (n+1), p (r i) z
def c (a b : ℝ) := cosh ((b-a)/4)
def g (a b z : ℝ) := 1 / (4 * c a b * (c a b + cosh ((z - (a+b)/2)/2)))
def T (a b z : ℝ) := 2 * g a b z * (p a z + p b z - 1)
def J (a b z : ℝ) :=
  8 * g a b z * ((1 - (p a z + p b z)/2)^2 + (p a z - p b z)^2/12)

variable {a b x y z : ℝ}

theorem p_pos (a z : ℝ) : 0 < p a z := by unfold p; positivity
theorem p_lt (a z : ℝ) : p a z < 1 := by
  unfold p
  exact (div_lt_one (by positivity : 0 < 1 + exp ((a-z)/2))).mpr (lt_add_of_pos_right _ (exp_pos _))
theorem q_pos (a z : ℝ) : 0 < q a z :=
  div_pos (mul_pos (p_pos _ _) (sub_pos.mpr (p_lt _ _))) (by norm_num)
theorem q_le (a z : ℝ) : q a z ≤ 1/8 := by
  unfold q
  nlinarith only [sq_nonneg (p a z - 1/2)]
theorem c_ge (a b : ℝ) : 1 ≤ c a b := by
  rw [c, Real.cosh_eq]
  linarith only [Real.add_one_le_exp ((b-a)/4), Real.add_one_le_exp (-((b-a)/4))]
theorem c_pos (a b : ℝ) : 0 < c a b := Real.cosh_pos _
theorem g_pos (a b z : ℝ) : 0 < g a b z :=
  div_pos one_pos (mul_pos (mul_pos (by norm_num) (c_pos _ _))
    (add_pos (c_pos _ _) (Real.cosh_pos _)))
theorem c_swap (a b : ℝ) : c a b = c b a := by
  unfold c
  rw [show (a-b)/4 = -((b-a)/4) by ring, Real.cosh_neg]
theorem g_swap (a b z : ℝ) : g a b z = g b a z := by
  unfold g
  rw [c_swap a b,add_comm a b]

theorem p_strict (a : ℝ) : StrictMono (p a) := by
  intro x y hxy
  unfold p
  exact one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (by linarith)) _)

theorem p_has (a z : ℝ) : HasDerivAt (p a) (q a z) z := by
  have he := (((hasDerivAt_id' z).const_sub a).div_const 2).exp
  have hv := (he.const_add 1).inv (by positivity)
  convert hv using 1
  · ext u; simp [p]
  unfold q p
  field_simp
  ring

theorem q_has (a z : ℝ) :
    HasDerivAt (q a) (q a z * (1-2*p a z)/2) z := by
  unfold q
  convert ((p_has a z).mul ((p_has a z).const_sub 1)).div_const 2 using 1
  unfold q
  ring

theorem p_cont (a : ℝ) : Continuous (p a) :=
  continuous_iff_continuousAt.mpr fun z => (p_has a z).continuousAt
theorem q_cont (a : ℝ) : Continuous (q a) :=
  continuous_iff_continuousAt.mpr fun z => (q_has a z).continuousAt

end Transpose.Robin.Sig
