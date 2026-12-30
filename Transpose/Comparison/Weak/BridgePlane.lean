module

public import Transpose.Comparison.Weak.BridgeRate

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

open Weak

/-- A product inequality for lower directional rates on each coordinate
plane yields the edge comparison. No ambient differentiability is needed. -/
theorem square_of_rates {f g W : Marks → ℝ} {L : ℝ}
    (hf : Nice n f) (hg : Nice n g) (hW : Lip n L W)
    (hd : 0 < δ) (hij : i ≠ j)
    (h : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ,
      let s := shift (shift r i x) j y
      W s ≤ √(speed f j s * speed g i s)) :
    δ^2*(W r - L*δ) ≤ √(edge f r i j δ * edge g r j i δ) := by
  have ha := plane_int hf r i j δ
  have hb := plane_int hg r j i δ
  have hb' : (∫ z, (plane g r j i ∘ Prod.swap) z ∂area δ) ≤ edge g r j i δ := by
    rw [integral_prod_symm _ hb.swap]
    have ht := plane_edge hg r j i hd
    rwa [integral_prod _ hb] at ht
  refine area_gm hd ha hb.swap (plane_nonneg hf r i j)
    (fun z => plane_nonneg hg r j i z.swap) (plane_edge hf r i j hd) hb' ?_
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_le measurable_const
      (((plane_meas hf r i j).mul
        ((plane_meas hg r j i).comp measurable_swap)).sqrt))).mpr
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem measurableSet_Ioc] with x hx hdx
  filter_upwards [ae_restrict_of_ae hx,ae_restrict_mem measurableSet_Ioc] with y hy hdy
  change W r - L*δ ≤ √(speed f j (shift (shift r i x) j y) * speed g i (shift (shift r j y) i x))
  rw [shift_comm r j i y x]
  refine le_trans ?_ hy
  have hh := hW (sq_near n r hij hdx hdy)
  linarith only [(abs_le.mp hh).2]

end Transpose.Robin.Bridge
