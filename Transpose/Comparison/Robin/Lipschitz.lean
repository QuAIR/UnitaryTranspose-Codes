module

public import Transpose.Comparison.Robin.Spatial

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills

def straight (v : ℝ) : Hills Empty where
  h x := x-v
  a := Empty.elim
  b := Empty.elim
  span i := i.elim
  sep {i} := i.elim
  fall i := i.elim
  cut {x y t} he hx hy := by linarith

theorem straight_H (v x : ℝ) : (straight v).H x = x-v := by
  have h₀ : ∀ S : Finset Empty, S = ∅ := fun S =>
    Finset.eq_empty_of_forall_notMem fun i => i.elim
  simp only [H,upper,h₀,Finset.sum_empty,sub_zero,add_zero]
  rfl

variable {I : Type} [Fintype I] (d : Hills I)
theorem H_bounds {C : ℝ} (low : ∀ x, x-C ≤ d.h x) (high : ∀ x, d.h x ≤ x)
    (x : ℝ) : x-C ≤ d.H x ∧ d.H x ≤ x := by
  have h1 : (straight C).h ≤ d.h := low
  have h2 : d.h ≤ (straight 0).h := fun t => (high t).trans (sub_zero t).symm.le
  simpa only [straight_H,sub_zero] using And.intro (H_mono h1 x) (H_mono h2 x)

theorem H_shift (h : ∀ x y, x ≤ y → d.h y - d.h x ≤ y-x)
    {x y : ℝ} (he : x ≤ y) : d.H y - d.H x ≤ y-x := by
  have hp : (d.move (y-x) (x-y)).h ≤ d.h := by
    intro t
    change d.h (t+(y-x))+(x-y) ≤ d.h t
    linarith only [h t (t+(y-x)) (by linarith)]
  have hr := H_mono hp x
  rw [move_H,show x+(y-x)=y by ring] at hr
  linarith

end Transpose.Robin.Fit.Hills
