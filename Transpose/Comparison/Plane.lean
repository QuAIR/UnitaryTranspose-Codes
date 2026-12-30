module

public import Transpose.Comparison.PlaneDeriv

@[expose] public section

/-! The coordinate plane estimate with a varying normalized gap.

Keep the gap inside the integral. Replacing it by a constant before averaging
would charge an extra error at two different stages of the smoothing. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
open Real MeasureTheory Filter Set Weak Robin.Bridge
variable {n i j : ℕ} {δ : ℝ}

/-- Integral Cauchy-Schwarz, allowing independent upper bounds for the
two integrated rates. The proof also covers zero on either side. -/
theorem integral_root_bound {F G U : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf : Integrable F (area δ)) (hg : Integrable G (area δ))
    (hu : Integrable U (area δ)) (hx : ∀ z, 0 ≤ F z) (hy : ∀ z, 0 ≤ G z)
    (ha : (∫ z, F z ∂area δ) ≤ a) (hb : (∫ z, G z ∂area δ) ≤ b)
    (hh : ∀ᵐ z ∂area δ, U z ≤ √(F z * G z)) :
    (∫ z, U z ∂area δ) ≤ √(a*b) := by
  apply gm_bound ((integral_nonneg hx).trans ha) ((integral_nonneg hy).trans hb)
  intro p q hp hq
  have he := integral_mono_ae (μ := area δ) (hu.const_mul (2*p*q))
    ((hf.const_mul (p^2)).add (hg.const_mul (q^2)))
    (hh.mono (fun z hz => gm_lin (hx z) (hy z) hz hp hq))
  simp only [Pi.add_apply,integral_add (hf.const_mul (p^2)) (hg.const_mul (q^2)),
    integral_const_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_left ha (sq_nonneg p),
    mul_le_mul_of_nonneg_left hb (sq_nonneg q)]

theorem gap_area_integrable (r : Marks) (hi : i ≤ n) (hj : j ≤ n) (δ : ℝ) :
    Integrable (fun z : ℝ × ℝ => gapAt n i j (shift (shift r i z.1) j z.2))
      (area δ) := by
  apply Integrable.of_bound
    ((gap_lipschitz hi hj).cont₂ r i j).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro z
  rw [norm_eq_abs,abs_of_nonneg (W_unit n _ i j).1]
  exact (W_unit n _ i j).2

private theorem rate_le_one {f : Marks → ℝ} (hf : Nice n f)
    (r : Marks) (i j : ℕ) (z : ℝ × ℝ) : rate f r i j z ≤ 1 := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact norm_deriv_le_of_lipschitz (hf.axis_lip r i j z.1)

def rootRate (n : ℕ) (r : Marks) (i j : ℕ) (z : ℝ × ℝ) :=
  √(rate (scoreAt n i) r i j z * rate (scoreAt n j) r j i z.swap)

theorem rootRate_integrable (r : Marks) (hi : i ≤ n) (hj : j ≤ n) (δ : ℝ) :
    Integrable (rootRate n r i j) (area δ) := by
  have h₁ := P_nice hi
  have h₂ := P_nice hj
  apply Integrable.of_bound (((h₁.rate_measurable r i j).mul
    ((h₂.rate_measurable r j i).comp measurable_swap)).sqrt).aestronglyMeasurable 1
  apply Eventually.of_forall
  intro z
  rw [norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_one.mpr
  exact (mul_le_of_le_one_right (h₁.rate_nonneg r i j z)
    (rate_le_one h₂ r j i z.swap)).trans (rate_le_one h₁ r i j z)

/-- Fubini and Cauchy-Schwarz on the selected plane. The second comparison
uses the two exact face differences from absolute continuity. -/
theorem plane_integrals (r : Marks) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (hd : 0 < δ) :
    (∫ z, gapAt n i j (shift (shift r i z.1) j z.2) ∂area δ) ≤
      (∫ z, rootRate n r i j z ∂area δ) ∧
    (∫ z, rootRate n r i j z ∂area δ) ≤
      √(edge (scoreAt n i) r i j δ * edge (scoreAt n j) r j i δ) := by
  have ha := (P_nice hi).rate_int r i j δ
  have hb := (P_nice hj).rate_int r j i δ
  have hu := gap_area_integrable r hi hj δ
  have hv := rootRate_integrable r hi hj δ
  have hb' : (∫ z, (rate (scoreAt n j) r j i ∘ Prod.swap) z ∂area δ) =
      edge (scoreAt n j) r j i δ := by
    rw [integral_prod_symm _ hb.swap]
    have ht := rate_edge_eq (P_nice hj) r j i hd
    rwa [integral_prod _ hb] at ht
  constructor
  · apply integral_mono_ae hu hv
    rw [area,side,Measure.prod_restrict]
    exact ae_restrict_of_ae <| (weak_cross r hi hj hij).mono fun _ hz =>
      Real.le_sqrt_of_sq_le hz
  exact integral_root_bound ha hb.swap hv ((P_nice hi).rate_nonneg r i j)
    (fun z => (P_nice hj).rate_nonneg r j i z.swap) (rate_edge_eq (P_nice hi) r i j hd).le
    hb'.le (Eventually.of_forall (fun _ => le_rfl))

theorem mean_plane (r : Marks) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (hd : 0 < δ) :
    one δ i (one δ j (gapAt n i j)) r ≤
      √(one δ i (jump δ j (scoreAt n i)) r * one δ j (jump δ i (scoreAt n j)) r) := by
  have hu := gap_area_integrable r hi hj δ
  obtain ⟨hl,hr⟩ := plane_integrals r hi hj hij hd
  have he := hl.trans hr
  have havg :
      (∫ z, gapAt n i j (shift (shift r i z.1) j z.2) ∂area δ) =
        δ^2 * one δ i (one δ j (gapAt n i j)) r := by
    rw [integral_prod _ hu]
    unfold one avg side
    simp_rw [intervalIntegral.integral_of_le hd.le,integral_div]
    field_simp
  rw [havg,edge_one,edge_one,mul_mul_mul_comm,Real.sqrt_mul (by positivity),
    Real.sqrt_mul_self (sq_nonneg _)] at he
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hd)).mp he

end Transpose.Paper
