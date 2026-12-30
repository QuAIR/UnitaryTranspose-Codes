module

public import Transpose.Comparison.Robin.PayInt
public import Transpose.Comparison.Robin.SigExit

@[expose] public section

/-! The lower endpoint witness by reflection of the pressure and the marks. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Transpose.Robin.Pay
open MeasureTheory Real Filter Set
open Transpose.Robin.Sig
open scoped Topology
variable {I K : Type} [Fintype I] [Fintype K]
variable {n i j : ℕ} {r : Marks} {a b x y z : ℝ}

def mirror (r : Marks) : Marks := fun i => -r i

theorem h_mirror (n : ℕ) (r : Marks) (z : ℝ) :
    h n (mirror r) (-z) = -h n r z - 4*((n:ℝ)+1) := by
  simp only [h,mirror,p_mirror,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem c_mirror (a b : ℝ) : c (-a) (-b) = c a b := by
  rw [c,c,show (-b - -a)/4 = -((b-a)/4) by ring,cosh_neg]

theorem g_mirror (a b z : ℝ) : g (-a) (-b) (-z) = g a b z := by
  rw [g,g,c_mirror,show (-z - (-a + -b)/2)/2 = -((z-(a+b)/2)/2) by ring,cosh_neg]

theorem J_mirror (a b z : ℝ) : J (-a) (-b) (-z) = Jr a b z := by
  rw [J,Jr,J,Sig.T,g_mirror,p_mirror,p_mirror]
  ring

theorem g_interval_flip (a b x y : ℝ) :
    (∫ z in -y..-x, g (-a) (-b) z) = ∫ z in x..y, g a b z := by
  rw [← intervalIntegral.integral_comp_neg]
  simp only [g_mirror]

theorem lower_exit (n : ℕ) (r : Marks) (i j : ℕ) (x y : ℝ)
    (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (hxy : x < y) (he : h n r x = h n r y)
    (hb : ∀ z ∈ Set.Icc x y, h n r y ≤ h n r z) (hy : IsLocalMin (h n r) y) :
    ∃ w ∈ Set.Icc x y, 0 ≤ Jr (r i) (r j) x - Jr (r i) (r j) y +
      8*c (r i) (r j)^2*g (r i) (r j) y * (∫ z in x..y, g (r i) (r j) z) +
      2*c (r i) (r j)^2*g (r i) (r j) y * (h n r w - h n r y) *
        (∫ z in w..y, g (r i) (r j) z) := by
  have hm : IsLocalMax (h n (mirror r)) (-y) := by
    have ht : Tendsto (fun z : ℝ => -z) (𝓝 (-y)) (𝓝 y) := by
      simpa only [neg_neg] using (continuous_neg.tendsto (-y))
    have hf : ∀ᶠ z in 𝓝 y, h n r y ≤ h n r z := hy
    change ∀ᶠ z in 𝓝 (-y), h n (mirror r) z ≤ h n (mirror r) (-y)
    filter_upwards [ht.eventually hf] with z hz
    have heq := h_mirror n r (-z)
    rw [neg_neg] at heq
    rw [heq,h_mirror]
    linarith
  have hh : h n (mirror r) (-y) = h n (mirror r) (-x) := by
    rw [h_mirror,h_mirror,he]
  have hd : ∀ z ∈ Icc (-y) (-x), h n (mirror r) z ≤ h n (mirror r) (-y) := by
    rintro z ⟨hy',hx'⟩
    have heq := h_mirror n r (-z)
    rw [neg_neg] at heq
    rw [heq,h_mirror]
    linarith [hb (-z) ⟨by linarith,by linarith⟩]
  obtain ⟨w,⟨hw,hw'⟩,hval⟩ :=
    upper_exit n (mirror r) i j (-y) (-x) hi hj hij (neg_lt_neg hxy) hh hd hm
  refine ⟨-w,⟨by linarith,by linarith⟩,?_⟩
  have hf : (∫ z in -y..w, g (-(r i)) (-(r j)) z) = ∫ z in -w..y, g (r i) (r j) z := by
    simpa only [neg_neg] using g_interval_flip (r i) (r j) (-w) y
  have heq := h_mirror n r (-w)
  rw [neg_neg] at heq
  rw [heq,h_mirror] at hval
  simp only [mirror,J_mirror,c_mirror,g_mirror,g_interval_flip,hf] at hval
  linarith only [hval]

end Transpose.Robin.Pay
