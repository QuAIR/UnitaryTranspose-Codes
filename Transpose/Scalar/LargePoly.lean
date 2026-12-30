module

public import Transpose.Scalar.LargeAtanh

@[expose] public section

/-! The two rational probes for the large range and the second denominator. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace Transpose.Robin.Large
variable {x : ℝ}

def probe0 (x : ℝ) := x^2*(x+3/10)/((1+x)*(1+3/10))
def probe1 (x : ℝ) := x^3*(x+3/10)/(2*x+3/10-x^3)
def slope1 (x : ℝ) := 2*x*(x+3/10)/(2*x+3/10-x^3)
def loss0 (x : ℝ) := ((e x + e (3/10)) + (x+3/10)/(6*(1+x)*(1+3/10))) * (x+3/10)/2
def loss1 (x : ℝ) := ((e x + e (3/10)) + slope1 x*(1-x^2)*(3*x^2-1)/2)*(x+3/10)/2

theorem probeDen (hx : 0 < x) (h1 : x ≤ 43/50) : 0 < 2*x+3/10-x^3 := by
  nlinarith [mul_pos hx (show 0 < 1-x^2 by nlinarith)]

end Transpose.Robin.Large
