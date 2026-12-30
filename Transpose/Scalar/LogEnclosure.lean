module

public import Transpose.Scalar.Data
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Odd powers through degree 23. The geometric tail is bounded by integrating
the derivative remainder on the interval from zero to one third. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Transpose.Robin.Mid
open Real Finset

def series (x : ℝ) : ℝ := ∑ i ∈ range 12, x ^ (2*i+1) / (2*i+1)
def radius : ℝ := 9/(8*25*3^25)

theorem odd_tail {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/3) :
    |1/2 * log ((1+x)/(1-x)) - series x| ≤ radius := by
  let g := fun z : ℝ => 9*z^25/(8*25) - (1/2*log ((1+z)/(1-z)) - series z)
  have gd : ∀ z ∈ Set.Icc (0:ℝ) (1/3),
      HasDerivAt g (9*z^24/8 - z^24/(1-z^2)) z := by
    intro z hz
    have h := Real.hasDerivAt_half_log_one_add_div_one_sub_sub_sum_range
      12 (show -1 < z by linarith [hz.1]) (by linarith [hz.2])
    convert ((((hasDerivAt_id' z).pow 25).const_mul 9).div_const (8*25)).sub h using 1
    · funext y
      rfl
    · norm_num
      ring
  have hm : MonotoneOn g (Set.Icc (0:ℝ) (1/3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz => (gd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (gd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have hi : z ∈ Set.Icc (0:ℝ) (1/3) := interior_subset hz
    have h₀ := hi.1
    have h₁ := hi.2
    rw [(gd z hi).deriv,sub_nonneg]
    have hp : 0 < 1-z^2 := by nlinarith
    apply (div_le_iff₀ hp).mpr
    linarith only [mul_nonneg (pow_nonneg h₀ 24) (show 0 ≤ 1-9*z^2 by nlinarith)]
  have h₀ : g 0 = 0 := by simp [g,series,zero_pow]
  have ht := hm (show (0:ℝ) ∈ Set.Icc 0 (1/3) by norm_num) ⟨hx,hu⟩ hx
  rw [h₀] at ht
  have ha := Real.sum_range_le_log_div hx (show x < 1 by linarith) 12
  change series x ≤ _ at ha
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  refine (sub_nonneg.mp ht).trans ?_
  unfold radius
  linarith only [pow_le_pow_left₀ hx hu 25]

/-- Normalize the odds ratio by a power of two before using the common tail.
At most one exponent is nonzero at each sample site. -/
theorem enclosed (p x : ℝ) (j k : ℕ) (hx : 0 ≤ x) (hu : x < 1/3)
    (he : p/(1-p) = (1+x)/(1-x)*2^k/2^j) :
    |F 0 p - (1-2*p + series x + ((k:ℝ)-j)*series (1/3))| ≤
      (1+(j:ℝ)+k)*radius := by
  have h := abs_le.mp (odd_tail hx hu.le)
  have h2 := abs_le.mp (odd_tail (x := 1/3) (by norm_num) le_rfl)
  rw [show (1+(1:ℝ)/3)/(1-1/3) = 2 by norm_num] at h2
  have h1 : 0 < 1-x := by linarith
  unfold F B
  rw [he,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  simp only [mul_zero,zero_mul,add_zero,div_one]
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,
    mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg (α := ℝ) k)]

end Transpose.Robin.Mid
