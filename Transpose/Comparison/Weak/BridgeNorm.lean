module

public import Transpose.Comparison.Weak.BridgeShift

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

open Weak

theorem inc_le (m : ℕ) : inc m ≤ 1 := by
  rw [inc]
  exact (div_le_one (by positivity)).mpr (by simp)

theorem diff_integral (n : ℕ) (r : Marks) (a b : ℝ) :
    Tendsto (fun m => ∫ z, deltaG a b (inc m) z * D n r z)
      atTop (𝓝 (∫ z, Sig.T a b z / 4 * D n r z)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => g a b z * (4*((n:ℝ)+1)))
  · exact fun m => (mul_D (deltaG_int a b (inc m)) n r).aestronglyMeasurable
  · exact (Pay.g_int a b).mul_const _
  · intro m
    apply Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (g_move a b z (inc_pos m) (inc_le m)) (D_bound n r z) (abs_nonneg _)
      (g_pos _ _ _).le
  exact Eventually.of_forall fun z => (deltaG_lim a b z).mul_const _

theorem W_limit (n : ℕ) (r : Marks) (i j : ℕ) :
    Tendsto (fun m => ∫ z, g (r i) (r j) z * deltaH n r (inc m) z)
      atTop (𝓝 (W n r i j)) := by
  rw [w_decomp]
  refine ((diff_integral n r (r i) (r j)).const_add _).congr' (Eventually.of_forall ?_)
  intro m
  exact (delta_dual n r (r i) (r j) (inc_pos m)).symm

theorem g_delta (n : ℕ) (r : Marks) (a b : ℝ) (m : ℕ) (z : ℝ) :
    0 ≤ g a b z * deltaH n r (inc m) z ∧ g a b z * deltaH n r (inc m) z ≤ g a b z :=
  ⟨mul_nonneg (g_pos _ _ _).le (deltaH_bounds n r (inc_pos m) z).1,
    mul_le_of_le_one_right (g_pos _ _ _).le (deltaH_bounds n r (inc_pos m) z).2⟩

theorem W_unit (n : ℕ) (r : Marks) (i j : ℕ) : 0 ≤ W n r i j ∧ W n r i j ≤ 1 := by
  have hl := W_limit n r i j
  refine ⟨ge_of_tendsto hl (Eventually.of_forall ?_),le_of_tendsto hl (Eventually.of_forall ?_)⟩
  · exact fun m => integral_nonneg (fun z => (g_delta n r (r i) (r j) m z).1)
  intro m
  exact (integral_mono (deltaH_int n r _ _ (inc_pos m)) (Pay.g_int (r i) (r j))
    (fun z => (g_delta n r (r i) (r j) m z).2)).trans (g_mass _ _)

theorem W_pay {I K : Type} [Fintype I] [Fintype K] {U : Pay.Family I} {V : Pay.Family K}
    (h₁ : ∀ᵐ z : ℝ, HasDerivAt (H n r)
      (Pay.weight U V (h n r) z * deriv (h n r) z) z) (i j : ℕ) :
    W n r i j = Pay.gap U V (h n r) (r i) (r j) := by
  apply tendsto_nhds_unique (W_limit n r i j)
  rw [Pay.gap]
  apply tendsto_integral_of_dominated_convergence (g (r i) (r j))
  · exact fun m => (deltaH_int n r _ _ (inc_pos m)).aestronglyMeasurable
  · exact Pay.g_int _ _
  · intro m
    apply Eventually.of_forall
    intro z
    have h₀ := g_delta n r (r i) (r j) m z
    rw [Real.norm_eq_abs,abs_of_nonneg h₀.1]
    exact h₀.2
  filter_upwards [h₁] with z hz
  rw [mul_assoc]
  simpa only [Function.comp_def,deltaH,smul_eq_mul,div_eq_inv_mul] using
    (hz.tendsto_slope_zero_right.comp inc_lim).const_mul (g (r i) (r j) z)

end Transpose.Robin.Bridge
