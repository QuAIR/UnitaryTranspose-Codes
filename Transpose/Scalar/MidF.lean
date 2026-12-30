module

public import Transpose.Scalar.Data
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Mid
open Real
variable {δ u m : ℝ}

theorem apos (hu : 0 < u) (hu' : u < 1) : 0 < A u :=
  mul_pos hu (sub_pos.mpr hu')

theorem tangent (hu : 0 < u) (hm : 0 < m) (hle : u + 2*m ≤ 1) :
    F 0 u ≤ F 0 m + (1 / (2*A m) - 2)*(u-m) := by
  have u0 : 0 < 1-u := by linarith
  have m0 : 0 < 1-m := by linarith
  have au := log_le_sub_one_of_pos (show 0 < u*(1-u)/(m*(1-m)) by positivity)
  have bm := log_le_sub_one_of_pos (show 0 < (1-m)/(1-u) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul hu.ne' u0.ne',
    log_mul hm.ne' m0.ne'] at au
  rw [log_div m0.ne' u0.ne'] at bm
  have hh : u*(1-u)/(m*(1-m)) - 1 + 2*((1-m)/(1-u)-1) ≤
      1/(2*A m)*2*(u-m) := by
    unfold A
    field_simp
    linarith only [mul_nonneg (sq_nonneg (u-m)) (sub_nonneg.mpr hle)]
  simp only [F, B, zero_mul, mul_zero, add_zero, div_one, log_div hu.ne' u0.ne',
    log_div hm.ne' m0.ne']
  linarith only [au, bm, hh]

def drift (u : ℝ) := 2*A u*(2*u-1)

theorem tilted (hd : 0 ≤ δ) (hu : 0 < u) (hu' : u < 1) :
    F δ u = F 0 u + δ * (drift u / B δ u) := by
  have := apos hu hu'
  have : 0 < B δ u := by unfold B; positivity
  simp only [F, B, drift, zero_mul, mul_zero, add_zero, div_one]
  field_simp
  ring

theorem down (hd : 0 ≤ δ) (hu : 0 < u) (hu' : u ≤ 1/2) :
    F 0 u + δ * drift u ≤ F δ u ∧ F δ u ≤ F 0 u := by
  have ha := apos hu (by linarith)
  have b : 1 ≤ B δ u := le_add_of_nonneg_right (by positivity)
  have dp : drift u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [tilted hd hu (by linarith)]
  constructor
  · gcongr
    rw [le_div_iff₀ (by linarith : 0 < B δ u)]
    simpa using mul_le_mul_of_nonpos_left b dp
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hd
    (div_nonpos_of_nonpos_of_nonneg dp (by linarith)))

theorem up (hd : 0 ≤ δ) (hd' : δ ≤ 1/8) (hu : 1/2 ≤ u) (hu' : u < 1) :
    F 0 u + δ * (drift u / (1+A u/4)) ≤ F δ u ∧
    F δ u ≤ F 0 u + δ * drift u := by
  have u0 : 0 < u := by linarith
  have ha := apos u0 hu'
  have b : 1 ≤ B δ u := le_add_of_nonneg_right (by positivity)
  have c : B δ u ≤ 1 + A u/4 := by
    unfold B
    linarith only [mul_le_mul_of_nonneg_right hd' ha.le]
  have dp : 0 ≤ drift u := mul_nonneg (by positivity) (by linarith)
  rw [tilted hd u0 hu']
  have bp : 0 < B δ u := by linarith
  constructor
  · gcongr
  gcongr
  exact div_le_self dp b

theorem mass_upper (hd : 0 ≤ δ) (hd' : δ ≤ 1/8) (hu : 0 < u) (hu' : u ≤ 7/100) :
    P δ u ≤ 1/2 - 2*A u := by
  have ha := apos hu (by linarith)
  have hb : A u ≤ 7/100 := by unfold A; nlinarith
  have hc : 1-6*A u - 4*δ*A u^2 ≥ 0 := by
    have h₁ := mul_le_mul_of_nonneg_right hd' (sq_nonneg (A u))
    nlinarith only [hb, ha, h₁]
  unfold P
  rw [sub_le_sub_iff_left, le_div_iff₀ (by unfold B; positivity)]
  unfold B
  linarith only [mul_nonneg (mul_nonneg hd ha.le) hc]

end Transpose.Robin.Mid
