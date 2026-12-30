module

public import Transpose.Comparison.Weak.BridgeW
public import Transpose.Comparison.Weak.BridgeLog
public import Transpose.Comparison.Weak.Integral

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

open Weak

def deltaG (a b t z : ℝ) := (g a b (z-t)-g a b z)/t
def deltaH (n : ℕ) (r : Marks) (t z : ℝ) := (H n r (z+t)-H n r z)/t

theorem deltaG_int (a b t : ℝ) : Integrable (deltaG a b t) :=
  (((Pay.g_int a b).comp_sub_right t).sub (Pay.g_int a b)).div_const t

theorem deltaG_lim (a b z : ℝ) :
    Tendsto (fun m => deltaG a b (inc m) z) atTop (𝓝 (Sig.T a b z / 4)) := by
  have hd : HasDerivAt (fun t => g a b (z-t)) (Sig.T a b z / 4) 0 := by
    convert (g_has a b (z-0)).comp 0 ((hasDerivAt_id' 0).const_sub z) using 1
    · rfl
    simp
    ring
  simpa only [Function.comp_def,deltaG,sub_zero,zero_add,smul_eq_mul,div_eq_inv_mul] using
    hd.tendsto_slope_zero_right.comp inc_lim

theorem deltaH_cont (n : ℕ) (r : Marks) (t : ℝ) : Continuous (deltaH n r t) :=
  (((H_lip_z n r).continuous.comp (continuous_id.add continuous_const)).sub
    (H_lip_z n r).continuous).div_const _

theorem deltaH_bounds (n : ℕ) (r : Marks) (ht : 0 < u) (z : ℝ) :
    0 ≤ deltaH n r u z ∧ deltaH n r u z ≤ 1 := by
  have he := le_add_of_nonneg_right (a := z) ht.le
  refine ⟨div_nonneg (sub_nonneg.mpr (H_mono_z n r he)) ht.le,
    (div_le_one ht).mpr ?_⟩
  linarith only [H_shift_z n r he]

theorem deltaH_int (n : ℕ) (r : Marks) (a b : ℝ) (ht : 0 < u) :
    Integrable (fun z => g a b z * deltaH n r u z) := by
  apply (Pay.g_int a b).mul_bdd (c := 1) (deltaH_cont n r u).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (deltaH_bounds n r ht z).1]
    exact (deltaH_bounds n r ht z).2

theorem delta_dual (n : ℕ) (r : Marks) (a b : ℝ) (ht : 0 < u) :
    (∫ z, g a b z * deltaH n r u z) =
      (∫ z, g a b z) + ∫ z, deltaG a b u z * D n r z := by
  have hi := mul_D ((Pay.g_int a b).comp_sub_right u) n r
  have hi' : Integrable (fun z => g a b z * D n r (z+u)) := by
    simpa only [add_sub_cancel_right] using hi.comp_add_right u
  have he : (∫ z, g a b z * D n r (z+u)) = ∫ z, g a b (z-u) * D n r z := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self (μ := volume) (fun z => g a b (z-u) * D n r z) u
  have h₁ (z : ℝ) : g a b z * deltaH n r u z =
      g a b z + (g a b z * D n r (z+u) - g a b z * D n r z) / u := by
    rw [deltaH,D,D]
    field_simp
    ring
  have h₂ (z : ℝ) : deltaG a b u z * D n r z =
      (g a b (z-u) * D n r z - g a b z * D n r z) / u := by
    rw [deltaG]
    ring
  have hd := mul_D (Pay.g_int a b) n r
  have ht' : Integrable (fun z => (g a b z * D n r (z+u) - g a b z * D n r z) / u) :=
    (hi'.sub hd).div_const _
  simp only [h₁,h₂]
  rw [integral_add (Pay.g_int _ _) ht',
    integral_div,integral_div,integral_sub hi' hd,integral_sub hi hd,he]

end Transpose.Robin.Bridge
