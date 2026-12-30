module

public import Transpose.Comparison.Robin.SigWitness
public import Transpose.Scalar.Cases

@[expose] public section

/-! The witness for an upper excursion. In the no-deficit case the left
endpoint itself suffices. Otherwise a positive depth probe pays the loss. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig

theorem upper_exit (n : ℕ) (r : Marks) (i j : ℕ) (x y : ℝ)
    (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (hxy : x < y) (he : h n r x = h n r y)
    (hb : ∀ z ∈ Set.Icc x y, h n r z ≤ h n r x) (hx : IsLocalMax (h n r) x) :
    ∃ w ∈ Set.Icc x y, 0 ≤ J (r i) (r j) y - J (r i) (r j) x +
      8*c (r i) (r j)^2*g (r i) (r j) x * (∫ z in x..y, g (r i) (r j) z) +
      2*c (r i) (r j)^2*g (r i) (r j) x * (h n r x - h n r w) *
        (∫ z in x..w, g (r i) (r j) z) :=
  upper_exit_of_pays cases_all n r i j x y hi hj hij hxy he hb hx

end Transpose.Robin.Sig
