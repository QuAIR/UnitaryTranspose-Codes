module

public import Transpose.Comparison.Robin.Coarse
public import Transpose.Comparison.Robin.Factor

@[expose] public section

/-! Exact endpoint reduction, valid for all distances between the two marks. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Mean
variable {δ u s m : ℝ}

theorem mass_nonneg (hu : 0 < u) (hs : 0 < s) (h : u < 1-s) : 0 ≤ massLB u s := by
  rw [area_eq]
  exact sub_nonneg.mpr (area_mono hu.le h.le (by linarith))

theorem hs_kappa (hu : 0 < u) (hus : u < s) (hs : s < 1/2) : 0 ≤ κ u s := by
  have hc := correction hu.le (hu.trans hus).le (by linarith) hs.le
  unfold κ
  exact mul_nonneg (by linarith) (by linarith)

theorem tight (hd : 0 ≤ δ) (hd' : δ ≤ 1/8) (hu : 0 < u) (hus : u < s)
    (hs : s < 1/2) (he : 0 < bracket δ u s) (hm : massLB u s ≤ m) :
    cost δ u s m ≤ T u s - δ * κ u s := by
  have hs0 := hu.trans hus
  have hu' : u < 1 := by linarith
  have hs' : s < 1 := by linarith
  have ha : 0 ≤ A s - A u := by
    unfold A
    linarith only [mul_nonneg (sub_nonneg.mpr hus.le) (show 0 ≤ 1-u-s by linarith)]
  have hl := pow_le_pow_left₀ hs0.le (Lge hd hs0 hs) 2
  have hc : bracket δ u s ≤ (1+δ)*A u - s^2 := by
    unfold bracket
    linarith only [hl,Rle hd hu hu',
       mul_nonneg (rhoPos hd) (sq_nonneg (2*R δ u + R δ s))]
  have hb : (A s-A u)/(A u * B δ s) ≤ (A s-A u)/A u :=
    div_le_div_of_nonneg_left ha (Apos hu hu')
      (le_mul_of_one_le_right (Apos hu hu').le (Bge hd hs0 hs'))
  have hm' := mul_le_mul (rho_lb hd hd') hm (mass_nonneg hu hs0 (by linarith)) (rhoPos hd)
  unfold cost
  rw [Rratio hd hu hu' hs0 hs']
  apply (sub_le_sub (mul_le_mul hb hc he.le (div_nonneg ha (Apos hu hu').le)) hm').trans
  apply le_of_eq
  unfold κ T massLB
  have hau := Apos hu hu'
  field_simp
  unfold A;ring

theorem reduction (hd : 0 ≤ δ) (hu : 0 < u) (hs : 0 < s) (h : u < 1-s)
    (he : R δ u < R δ s) (hm : massLB u s ≤ m) (ht : 0 < cost δ u s m) :
    δ ≤ 1/8 ∧ u < s ∧ s^2 < A u ∧ cost δ u s m ≤ T u s - δ * κ u s := by
  obtain ⟨hus,hs',hb⟩ := first_half hd hu hs h ((mass_nonneg hu hs h).trans hm) he ht
  have hδ := delta_small hd (rho_small hd hu hus hs' he hm ht)
  have hc := tight hd hδ hu hus hs' hb hm
  refine ⟨hδ,hus,?_,hc⟩
  have ht' : 0 < T u s := by
    linarith only [ht,hc,mul_nonneg hd (hs_kappa hu hus hs')]
  have ha : 0 ≤ A s - A u := by
    unfold A
    linarith only [mul_nonneg (sub_nonneg.mpr hus.le) (show 0 ≤ 1-u-s by linarith)]
  unfold T at ht'
  rw [lt_div_iff₀ (Apos hu (by linarith)),zero_mul] at ht'
  exact sub_pos.mp (pos_of_mul_pos_left ht' ha)
end Transpose.Robin.Mean
