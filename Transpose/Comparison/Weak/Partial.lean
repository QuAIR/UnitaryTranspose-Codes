module

public import Transpose.Comparison.Weak.Integral

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

open Filter

def Local (f g : Marks → ℝ) (i j : ℕ) (W : Marks → ℝ) (s : Marks) : Prop :=
  ∃ a b : ℝ, HasDerivAt (fun u => f (shift s j u)) a 0 ∧
    HasDerivAt (fun u => g (shift s i u)) b 0 ∧ W s ≤ √(a*b)

def axis (f : Marks → ℝ) (r : Marks) (i j : ℕ) (x y : ℝ) :=
  f (shift (shift r i x) j y)

def rate (f : Marks → ℝ) (r : Marks) (i j : ℕ) (z : ℝ × ℝ) :=
  deriv (axis f r i j z.1) z.2

abbrev side (δ : ℝ) := volume.restrict (Set.Ioc (0:ℝ) δ)
abbrev area (δ : ℝ) := (side δ).prod (side δ)

theorem Nice.axis_lip (h : Nice n f) (r : Marks) (i j : ℕ) (x : ℝ) :
    LipschitzWith 1 (axis f r i j x) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one]
  exact h.lip (near_shift _ _ _ _ _)

theorem Nice.axis_mono (h : Nice n f) (r : Marks) (i j : ℕ) (x : ℝ) :
    Monotone (axis f r i j x) := by
  intro a b hab
  apply h.mono
  intro k _
  simp only [shift]
  split_ifs <;> linarith

theorem Nice.rate_nonneg (h : Nice n f) (r : Marks) (i j : ℕ) (z : ℝ × ℝ) :
    0 ≤ rate f r i j z := (h.axis_mono r i j _).deriv_nonneg

theorem Nice.rate_measurable (h : Nice n f) (r : Marks) (i j : ℕ) :
    Measurable (rate f r i j) :=
  measurable_deriv_with_param (f := axis f r i j) (h.lip.cont₂ r i j)

theorem Nice.rate_int (h : Nice n f) (r : Marks) (i j : ℕ) (δ : ℝ) :
    Integrable (rate f r i j) (area δ) := by
  refine Integrable.of_bound (h.rate_measurable r i j).aestronglyMeasurable 1
    (Eventually.of_forall ?_)
  intro z
  exact norm_deriv_le_of_lipschitz (h.axis_lip r i j z.1)

theorem Nice.rate_edge (h : Nice n f) (r : Marks) (i j : ℕ) (hd : 0 < δ) :
    (∫ z, rate f r i j z ∂area δ) ≤ edge f r i j δ := by
  have hc : Continuous (fun z => f (shift (shift r i z) j δ) - f (shift r i z)) :=
    ((h.lip.move j δ).cont r i).sub (h.lip.cont r i)
  rw [integral_prod _ (h.rate_int r i j δ),edge,intervalIntegral.integral_of_le hd.le]
  refine integral_mono (h.rate_int r i j δ).integral_prod_left
    (hc.intervalIntegrable (μ := volume) 0 δ).1 ?_
  intro x
  simpa only [rate,axis,shift_zero] using
    derivative_le (h.axis_mono r i j x) (h.axis_lip r i j x) hd

theorem rate_shift {x y : ℝ}
    (h : HasDerivAt (fun u => f (shift (shift (shift r i x) j y) j u)) a 0) :
    rate f r i j (x,y) = a := by
  have ht : HasDerivAt (fun u : ℝ => u-y) 1 y := (hasDerivAt_id' y).sub_const y
  have hh := HasDerivAt.comp (h := fun u : ℝ => u-y) y
    (show HasDerivAt (fun u => f (shift (shift (shift r i x) j y) j u)) a (y-y)
      from by simpa using h)
    ht
  have he : HasDerivAt (axis f r i j x) a y := by
    simpa only [Function.comp_def,shift_shift,add_sub_cancel,mul_one] using! hh
  exact he.deriv

theorem Local.rates {W : Marks → ℝ} {x y : ℝ}
    (h : Local f g i j W (shift (shift r i x) j y)) :
    W (shift (shift r i x) j y) ≤ √(rate f r i j (x,y) * rate g r j i (y,x)) := by
  obtain ⟨a,b,ha,hb,ht⟩ := h
  rw [shift_comm r i j x y] at hb
  rwa [rate_shift ha,rate_shift hb]

end Transpose.Weak
