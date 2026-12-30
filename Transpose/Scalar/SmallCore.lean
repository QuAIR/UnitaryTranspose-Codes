module

public import Transpose.Scalar.Data
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A five-node inequality for sums of shifted logistic functions. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Small
open Real
variable {I : Finset ℕ} {v : ℕ → ℝ} {u δ s t : ℝ}

def lin (Y : ℝ → ℝ) :=
  -(4:ℝ)*Y (1/33)+85*Y (1/9)-357*Y (1/3)+340*Y (2/3)-64*Y (8/9)

theorem rational (ht : 0 < t) : 0 ≤ lin (fun p => p/(p+(1-p)*t)) := by
  have he : lin (fun p => p/(p+(1-p)*t)) =
      1445850*t^3/((1+32*t)*(1+8*t)*(1+2*t)*(2+t)*(8+t)) := by
    unfold lin
    norm_num
    field_simp
    ring
  rw [he]
  positivity

theorem ratio (hu : 0 < u) (hu' : u < 1) (ht : 0 < t) (ht' : t < 1)
    {p : ℝ} (hp : u < p) (hp' : p < 1) :
    A t / (t+k u p) = p/(p + (1-p)*(u*(1-t)/((1-u)*t))) - t := by
  have h1 := sub_pos.mpr hp
  have h2 := sub_pos.mpr hu'
  have h3 := sub_pos.mpr ht'
  have h4 := sub_pos.mpr hp'
  have h5 := hu.trans hp
  unfold A k
  field_simp
  ring

theorem Xpos (hu : 0 < u) (hu' : u ≤ 3/2000)
    (hv : ∀ j ∈ I, 0 < v j ∧ v j < 1) :
    0 ≤ lin (fun p => X I v (k u p)) := by
  unfold lin X W
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro j hj
  have h (p : ℝ) (hp : u < p) (hp' : p < 1) := ratio hu (by linarith) (hv j hj).1 (hv j hj).2 hp hp'
  rw [h (p := 1/33) (by linarith) (by norm_num),
      h (p := 1/9) (by linarith) (by norm_num),
      h (p := 1/3) (by linarith) (by norm_num),
      h (p := 2/3) (by linarith) (by norm_num),
      h (p := 8/9) (by linarith) (by norm_num)]
  have g := rational (div_pos (mul_pos hu (sub_pos.mpr (hv j hj).2))
    (mul_pos (show 0 < 1-u by linarith) (hv j hj).1))
  unfold lin at g
  linarith only [g]
end Transpose.Robin.Small
