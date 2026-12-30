module

public import Transpose.Comparison.Robin.SigTie
public import Transpose.Comparison.Robin.SigHills

@[expose] public section

/-! A uniform lower bound on pressure increments around a fixed spatial site. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Set Filter
open scoped Topology

variable {n j : ℕ} (r : Marks) (hj : j ≤ n) {s t a : ℝ}

include hj in
theorem pressure_difference (ht : 0 < t) (x : ℝ) :
    ∃ u ∈ Ioo 0 t, h n (Weak.shift r j t) x = h n r x + t*(4*q (r j+u) x) := by
  have D := pressure_param n r j hj x
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun v => h n (Weak.shift r j v) x)
    (fun v => 4*q (r j+v) x) ht
    (continuous_iff_continuousAt.mpr (fun v => (D v).continuousAt)).continuousOn
    (fun v _ => D v)
  rw [show Weak.shift r j 0 = r by ext; simp [Weak.shift],sub_zero,eq_div_iff ht.ne'] at he
  exact ⟨u,hu,by linarith only [he]⟩

include hj in
theorem pressure_rise (ht : 0 < t) (x : ℝ) : h n r x < h n (Weak.shift r j t) x := by
  obtain ⟨u,_,he⟩ := pressure_difference r hj ht x
  rw [he]
  exact lt_add_of_pos_right _ (mul_pos ht (mul_pos (by norm_num) (q_pos _ _)))

theorem lower_near {g : ℝ × ℝ → ℝ} (hc : Continuous g) (ha : a < g (0,s)) :
    ∃ U ∈ 𝓝 s, ∃ b > (0:ℝ), ∀ x ∈ U, ∀ u ∈ Ioo 0 b, a < g (u,x) := by
  have H : {v | a < g v} ∈ 𝓝 ((0:ℝ),s) := hc.continuousAt.eventually (lt_mem_nhds ha)
  obtain ⟨V,hV,U,hU,h⟩ := mem_nhds_prod_iff.mp H
  obtain ⟨b,hb,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (mem_nhdsWithin_of_mem_nhds hV)
  exact ⟨U,hU,b,hb,fun x hx u hu => h (show (u,x) ∈ V ×ˢ U from ⟨hsub hu,hx⟩)⟩

include hj in
theorem pressure_local (ha : a < 4*q (r j) s) :
    ∃ U ∈ 𝓝 s, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ U,
      h n r x + t*a ≤ h n (Weak.shift r j t) x := by
  have hc : Continuous (fun v : ℝ × ℝ => 4*q (r j + v.1) v.2) :=
    continuous_const.mul (q_param_cont (r j))
  obtain ⟨U,hU,b,hb,h⟩ := lower_near (s := s) (a := a) hc (by simp only [add_zero]; exact ha)
  refine ⟨U,hU,?_⟩
  apply (nhdsGT_basis (0:ℝ)).eventually_iff.mpr
  refine ⟨b,hb,?_⟩
  intro t ht x hx
  obtain ⟨u,hu,he⟩ := pressure_difference r hj (show 0 < t from ht.1) x
  have hl : a < 4*q (r j+u) x := h x hx u ⟨hu.1,hu.2.trans ht.2⟩
  rw [he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl.le ht.1.le)

end Transpose.Robin.Sig
