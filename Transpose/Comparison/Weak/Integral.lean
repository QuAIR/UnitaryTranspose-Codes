module

public import Transpose.Comparison.Weak.Geo
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

open Filter
open scoped Topology

/-- Finite differences truncated at the derivative converge everywhere
for increasing functions, including at nondifferentiability points where
Lean uses derivative zero. -/
def inc (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

theorem inc_pos (k : ℕ) : 0 < inc k := by unfold inc; positivity

theorem inc_lim : Tendsto inc atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall (fun k => inc_pos k)⟩

def quotient (F : ℝ → ℝ) (k : ℕ) (x : ℝ) :=
  (inc k)⁻¹*(F (x+inc k)-F x)

theorem quotient_pos {F : ℝ → ℝ} (h : Monotone F) (k : ℕ) (x : ℝ) :
    0 ≤ quotient F k x :=
  mul_nonneg (inv_nonneg.mpr (inc_pos _).le)
    (sub_nonneg.mpr (h (le_add_of_nonneg_right (inc_pos k).le)))

theorem quotient_lim {F : ℝ → ℝ} (h : Monotone F) (x : ℝ) :
    Tendsto (fun k => min (quotient F k x) (deriv F x)) atTop (𝓝 (deriv F x)) := by
  by_cases ht : DifferentiableAt ℝ F x
  · have hh : Tendsto (fun k => quotient F k x) atTop (𝓝 (deriv F x)) :=
      ht.hasDerivAt.tendsto_slope_zero_right.comp inc_lim
    simpa only [min_self] using hh.min (tendsto_const_nhds (x := deriv F x))
  simp only [deriv_zero_of_not_differentiableAt ht,min_eq_right (quotient_pos h _ _)]
  exact tendsto_const_nhds

theorem quotient_int {F : ℝ → ℝ} (h : Continuous F) (δ : ℝ) :
    Tendsto (fun k => ∫ x in (0:ℝ)..δ, quotient F k x) atTop (𝓝 (F δ-F 0)) := by
  let I := fun b : ℝ => ∫ x in (0:ℝ)..b, F x
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := h.intervalIntegrable _ _
  have hh (z : ℝ) : HasDerivAt I (F z) z :=
    intervalIntegral.integral_hasDerivAt_right (hi 0 z)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have ht := (((hh δ).tendsto_slope_zero_right.comp inc_lim).sub
    ((hh 0).tendsto_slope_zero_right.comp inc_lim))
  refine ht.congr' (Eventually.of_forall ?_)
  intro k
  simp only [Function.comp_apply,I,smul_eq_mul,quotient]
  have hc : Continuous (fun x => F (x+inc k)) := h.comp (continuous_id.add continuous_const)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (hc.intervalIntegrable _ _) (hi _ _),
    intervalIntegral.integral_comp_add_right]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (0+inc k))
    (hi (0+inc k) (δ+inc k)), intervalIntegral.integral_same]
  ring

theorem derivative_le {F : ℝ → ℝ} (hm : Monotone F) (hl : LipschitzWith 1 F)
    (hd : 0 < δ) :
    (∫ x in Set.Ioc (0:ℝ) δ, deriv F x) ≤ F δ - F 0 := by
  let μ := volume.restrict (Set.Ioc (0:ℝ) δ)
  have hc (k : ℕ) : Continuous (quotient F k) :=
    continuous_const.mul ((hl.continuous.comp (continuous_id.add continuous_const)).sub
      hl.continuous)
  have hh : Tendsto (fun k => ∫ x, min (quotient F k x) (deriv F x) ∂μ)
      atTop (𝓝 (∫ x, deriv F x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun k => ((hc k).measurable.min (measurable_deriv F)).aestronglyMeasurable
    · exact integrable_const _
    · intro k
      apply Eventually.of_forall
      intro x
      have hh : ‖deriv F x‖ ≤ 1 := by
        simpa using (norm_deriv_le_of_lipschitz (x₀ := x) hl)
      rw [Real.norm_eq_abs] at hh
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (quotient_pos hm k x) hm.deriv_nonneg)]
      exact (min_le_right _ _).trans (abs_le.mp hh).2
    · exact Eventually.of_forall (quotient_lim hm)
  apply le_of_tendsto_of_tendsto hh (quotient_int hl.continuous δ)
  apply Eventually.of_forall
  intro k
  dsimp only
  rw [intervalIntegral.integral_of_le hd.le]
  exact integral_mono_of_nonneg
    (Eventually.of_forall (fun x => le_min (quotient_pos hm k x) hm.deriv_nonneg))
    ((hc k).intervalIntegrable (μ := volume) 0 δ).1
    (Eventually.of_forall (fun x => min_le_left _ _))

end Transpose.Weak
