module

public import Transpose.Comparison.Robin.SigCost
public import Transpose.Comparison.Robin.SigData

@[expose] public section

/-! The witness for an upper excursion. In the no-deficit case the left
endpoint itself suffices. Otherwise a positive depth probe pays the loss. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig

theorem upper_exit_of_pays
    (pays : ∀ {I : Finset ℕ} {v : ℕ → ℝ} {δ u s : ℝ}, Data I v δ u s → Pays I v δ u s)
    (n : ℕ) (r : Marks) (i j : ℕ) (x y : ℝ)
    (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (hxy : x < y) (he : h n r x = h n r y)
    (hb : ∀ z ∈ Set.Icc x y, h n r z ≤ h n r x) (hx : IsLocalMax (h n r) x) :
    ∃ w ∈ Set.Icc x y, 0 ≤ J (r i) (r j) y - J (r i) (r j) x +
      8*c (r i) (r j)^2*g (r i) (r j) x * (∫ z in x..y, g (r i) (r j) z) +
      2*c (r i) (r j)^2*g (r i) (r j) x * (h n r x - h n r w) *
        (∫ z in x..w, g (r i) (r j) z) := by
  have gx := g_pos (r i) (r j) x
  rcases le_or_gt (charge (r i) (r j) x y) 0 with e|e
  · refine ⟨x,Set.left_mem_Icc.mpr hxy.le,?_⟩
    rw [charge_eq,sub_self,mul_zero,zero_mul,add_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) e
  obtain ⟨hd,hs,hs',hc⟩ := on_loss hxy e
  have data := toData hi hj hij hxy he hb hx hd hs hs'
  obtain ⟨t,ht,ht',hg⟩ := pays data
  rw [sub_sub_cancel] at ht'
  obtain ⟨w,hw,rfl⟩ := probe hxy ht ht'
  rw [depth_eq hi hj hij hw.1] at hg
  have hw' : w ∈ Set.Icc x y := Set.Ioc_subset_Icc_self hw
  refine ⟨w,hw',?_⟩
  have hp := div_nonneg (sub_nonneg.mpr (hb w hw')) (by norm_num : (0:ℝ) ≤ 4)
  have hl := hc.trans (hg.trans (mul_le_mul_of_nonneg_right (mass_ge (r i) (r j) hw.1.le) hp))
  rw [charge_eq]
  linarith only [mul_le_mul_of_nonneg_left hl gx.le]

end Transpose.Robin.Sig
