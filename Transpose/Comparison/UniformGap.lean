module

public import Transpose.Comparison.Weak.BridgeNorm
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Uniform continuity of the normalized score gap.

Separate the dependence on the two selected coordinates from the fitted
profile. Moving only the kernel costs at most twice the displacement, since
each spatial difference quotient of the profile lies in [0,1]. Moving only
the profile costs at most half the displacement by the dual integral formula.
Neither argument uses the number of positions or divides by their separation. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig Weak
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u a b x y : ℝ}

/-- The logarithmic mean is at most the arithmetic mean. -/
private theorem log_mean (hb : 0 < b) (hab : b ≤ a) :
    2 * (a - b) ≤ (a + b) * (log a - log b) := by
  let F := fun z : ℝ => (z + b) * (log z - log b) - 2 * (z - b)
  have hd (z : ℝ) (hz : z ∈ Ici b) :
      HasDerivAt F (log z - log b + (z+b) * z⁻¹ - 2) z := by
    have hp := hb.trans_le hz
    have hi := hasDerivAt_id' z
    simpa only [F, one_mul, mul_one] using!
      (((hi.add_const b).mul ((Real.hasDerivAt_log hp.ne').sub_const (log b))).sub
        ((hi.sub_const b).const_mul 2))
  have hm : MonotoneOn F (Ici b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici b)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : z ∈ Ici b := interior_subset hz
    have hp := hb.trans_le hz'
    rw [(hd z hz').deriv]
    have he := Real.log_le_sub_one_of_pos (div_pos hb hp)
    rw [Real.log_div hb.ne' hp.ne', div_eq_mul_inv] at he
    rw [add_mul, mul_inv_cancel₀ hp.ne']
    linarith only [he]
  have h := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hab) hab
  simpa only [F, sub_self, mul_zero, zero_sub, neg_zero, sub_nonneg] using h

private theorem log_dist (ha : 0 < a) (hb : 0 < b)
    (h : |log a - log b| ≤ 2 * u) : |a-b| ≤ u * (a+b) := by
  rcases le_total b a with he | he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    linarith only [log_mean hb he,
      mul_le_mul_of_nonneg_left (abs_le.mp h).2 (add_pos ha hb).le]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he)]
  rw [abs_sub_comm] at h
  linarith only [log_mean ha he,
    mul_le_mul_of_nonneg_left (abs_le.mp h).2 (add_pos ha hb).le]

/-- Vary the kernel and profile independently in the dual expression for W. -/
private def paired (n : ℕ) (r : Marks) (a b : ℝ) :=
  (∫ z, g a b z) + ∫ z, Sig.T a b z / 4 * D n r z

private theorem paired_limit (n : ℕ) (r : Marks) (a b : ℝ) :
    Tendsto (fun m => ∫ z, g a b z * deltaH n r (inc m) z)
      atTop (𝓝 (paired n r a b)) := by
  refine ((diff_integral n r a b).const_add _).congr' (Eventually.of_forall ?_)
  intro m
  exact (delta_dual n r a b (inc_pos m)).symm

private theorem kernel_displacement (n : ℕ) (r : Marks) (ha : |a-x| ≤ u) (hb : |b-y| ≤ u) :
    |paired n r a b - paired n r x y| ≤ 2*u := by
  have hu := (abs_nonneg _).trans ha
  apply le_of_tendsto ((paired_limit n r a b).sub (paired_limit n r x y)).abs
  apply Eventually.of_forall
  intro m
  have hp := deltaH_int n r a b (inc_pos m)
  have hq := deltaH_int n r x y (inc_pos m)
  have hg := Pay.g_int a b
  have hk := Pay.g_int x y
  have hi := integral_mono (hp.sub hq).norm ((hg.add hk).const_mul u) (fun z => by
    simp only [Pi.sub_apply, Pi.add_apply, norm_eq_abs, ← sub_mul, abs_mul,
      abs_of_nonneg (deltaH_bounds n r (inc_pos m) z).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (deltaH_bounds n r (inc_pos m) z).2).trans
      (log_dist (g_pos _ _ _) (g_pos _ _ _) (log_g_lip ha hb z)))
  simp only [Pi.add_apply, integral_const_mul, integral_add hg hk] at hi
  rw [← integral_sub hp hq, ← norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (hi.trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (g_mass a b) (g_mass x y)) hu]

private theorem profile_displacement (a b : ℝ) (he : Near n r s u) :
    |paired n r a b - paired n s a b| ≤ u/2 := by
  have hp := mul_D ((Pay.T_int a b).div_const 4) n r
  have hq := mul_D ((Pay.T_int a b).div_const 4) n s
  have hi := integral_mono (hp.sub hq).norm ((Pay.g_int a b).const_mul (u/2)) (fun z => by
    simp only [Pi.sub_apply, norm_eq_abs, ← mul_sub, abs_mul]
    have ht : |Sig.T a b z / 4| ≤ g a b z / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      linarith only [T_abs a b z]
    exact (mul_le_mul ht (D_lip he z) (abs_nonneg _) (half_pos (g_pos a b z)).le).trans
      (le_of_eq (by ring)))
  rw [paired, paired, add_sub_add_left_eq_sub, ← integral_sub hp hq, ← norm_eq_abs]
  rw [integral_const_mul] at hi
  exact (norm_integral_le_integral_norm _).trans
    (hi.trans (mul_le_of_le_one_right (div_nonneg he.nonneg (by norm_num)) (g_mass a b)))

/-- The constant 5/2 is uniform in n and remains valid at coincident marks. -/
theorem W_uniform (hi : i ≤ n) (hj : j ≤ n) (he : Near n r s u) :
    |W n r i j - W n s i j| ≤ (5/2)*u := by
  rw [w_decomp, w_decomp]
  refine (abs_sub_le _ (paired n r (s i) (s j)) _).trans ?_
  have hk := kernel_displacement n r (he i hi) (he j hj)
  have hp := profile_displacement (s i) (s j) he
  exact (add_le_add hk hp).trans (le_of_eq (by ring))

end Transpose.Robin.Bridge
