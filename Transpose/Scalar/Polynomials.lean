module

public import Transpose.Scalar.LargeProbe
public import Transpose.Scalar.Interval

@[expose] public section

/-!
Polynomial sign checks for the two moment bounds. To include all four edges
and all corners, the upper endpoint in each variable is enlarged by a millionth.
The rational substitution then has a finite nonnegative parameter everywhere.
The clearing factors used by `field_simp` have positive sign. Normalization and
`positivity` check the resulting coefficient signs in the kernel.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Transpose.Robin.Large.Box

/-- Cleared gap for the test locating the probe. -/
noncomputable def gap (a r : ℝ) : ℝ :=
  let h := (1-r+r^2)
  let d := 1-a^2
  let D := 5/3-5*a^2*h/9-a+a*r
  let N := (1-r)*(2*r-a*(1+r^2))
  d*D - N/6 - (1+a)*(1+a*r)*((5-2*a^2)*D*h/15 + N*(1-a^2*h)/2)

/-- The Boolean selects the second row of the probe table. -/
noncomputable def J (i : Bool) (a : ℝ) := if i then 2*a+3/10-a^3 else 1+a
noncomputable def Y (i : Bool) (a : ℝ) :=
  if i then a^3*(a+3/10) else a^2*(a+3/10)/(1+3/10)
noncomputable def L (i : Bool) (a : ℝ) :=
  if i then a*(a+3/10)*(1-a^2)*(3*a^2-1) else (a+3/10)/(6*(1+3/10))
noncomputable def U (i : Bool) (a : ℝ) :=
  (a+3/10)/2 * (Y i a * den a - J i a * (num a/21 + den a/100))
noncomputable def V (i : Bool) (a : ℝ) :=
  (a+3/10)/2 * (L i a + J i a * (e a + e (3/10)))
noncomputable def toll (a r : ℝ) := a^3*(1-r^2)*(2*r-a*(1+r^2))/4
noncomputable def margin (i : Bool) (a r : ℝ) :=
  (1-a^2)*U i a - toll a r * den a * J i a
noncomputable def tilt (i : Bool) (a r : ℝ) :=
  credit a (a*r)*(1-a^2)*U i a - toll a r * den a * V i a

end Transpose.Robin.Large.Box
