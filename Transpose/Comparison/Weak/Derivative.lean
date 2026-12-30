module

public import Transpose.Comparison.Weak.Partial

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

open Filter

theorem side_area (hd : 0 < δ) : (area δ).real Set.univ = δ^2 := by
  rw [show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
    area,measureReal_prod_prod,side,measureReal_restrict_apply_univ,
    Real.volume_real_Ioc_of_le hd.le,sub_zero,sq]

theorem area_gm {F G : ℝ × ℝ → ℝ} (hd : 0 < δ) (hf : Integrable F (area δ))
    (hg : Integrable G (area δ)) (hx : ∀ z, 0 ≤ F z) (hy : ∀ z, 0 ≤ G z)
    (ha : (∫ z, F z ∂area δ) ≤ a) (hb : (∫ z, G z ∂area δ) ≤ b)
    (hh : ∀ᵐ z ∂area δ, u ≤ √(F z * G z)) :
    δ^2*u ≤ √(a*b) := by
  apply gm_bound ((integral_nonneg hx).trans ha) ((integral_nonneg hy).trans hb)
  intro p q hp hq
  have he := integral_mono_ae (μ := area δ) (integrable_const (2*p*q*u))
    ((hf.const_mul (p^2)).add (hg.const_mul (q^2)))
    (hh.mono (fun z hz => gm_lin (hx z) (hy z) hz hp hq))
  simp only [Pi.add_apply,integral_const,smul_eq_mul,side_area hd,
    integral_add (hf.const_mul (p^2)) (hg.const_mul (q^2)),integral_const_mul] at he
  linarith only [he,mul_le_mul_of_nonneg_left ha (sq_nonneg p),
    mul_le_mul_of_nonneg_left hb (sq_nonneg q)]

theorem sq_near (n : ℕ) (r : Marks) (hij : i ≠ j)
    (ha : a ∈ Set.Ioc (0:ℝ) δ) (hb : b ∈ Set.Ioc (0:ℝ) δ) :
    Near n r (shift (shift r i a) j b) δ := by
  intro k _
  have hδ : 0 ≤ δ := ha.1.le.trans ha.2
  by_cases hi : k=i
  · subst k
    simpa [shift,hij,abs_of_pos ha.1] using ha.2
  by_cases hj : k=j
  · subst k
    simpa [shift,hi,abs_of_pos hb.1] using hb.2
  simpa [shift,hi,hj] using hδ

/-- An almost-everywhere local inequality on each coordinate plane gives
the edge estimate without assumptions on the exceptional set in the full
space. The order of the two one-dimensional "almost everywhere" quantifiers
is immaterial for the conclusion. -/
theorem square_of_ae {W : Marks → ℝ} {L : ℝ}
    (hf : Nice n f) (hg : Nice n g) (hW : Lip n L W)
    (hd : 0 < δ) (hij : i ≠ j)
    (h : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, Local f g i j W (shift (shift r i x) j y)) :
    δ^2*(W r - L*δ) ≤ √(edge f r i j δ * edge g r j i δ) := by
  have ha := hf.rate_int r i j δ
  have hb := hg.rate_int r j i δ
  have hb' : (∫ z, (rate g r j i ∘ Prod.swap) z ∂area δ) ≤ edge g r j i δ := by
    rw [integral_prod_symm _ hb.swap]
    have ht := hg.rate_edge r j i hd
    rwa [integral_prod _ hb] at ht
  refine area_gm hd ha hb.swap (hf.rate_nonneg r i j)
    (fun z => hg.rate_nonneg r j i z.swap) (hf.rate_edge r i j hd) hb' ?_
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_le measurable_const
      (((hf.rate_measurable r i j).mul
        ((hg.rate_measurable r j i).comp measurable_swap)).sqrt))).mpr
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioc] with x hx hdx
  filter_upwards [ae_restrict_of_ae hx,ae_restrict_mem measurableSet_Ioc] with y hy hdy
  refine le_trans ?_ hy.rates
  have hh := hW (sq_near n r hij hdx hdy)
  linarith only [(abs_le.mp hh).2]

end Transpose.Weak
