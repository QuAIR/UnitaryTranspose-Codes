module

public import Transpose.Cells.Dual

@[expose] public section

/-! Passing a differential two-mark bound to the exact finite-step test.
The terms A and B can be cross derivatives at the input diagram.  Any
excess drop, including an added scalar credit, pays for the change of
the gap over the two possible one-column moves. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.PairBound

variable {g x y u v A B a b : ℝ}

private theorem det_drop (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : A ≤ a) (hb : B ≤ b)
    (h₀ : (y-x)^2 ≤ g^2*(A*B))
    (h₁ : (a-b)^2 ≤ 4*g^2*((a-A)*(b-B))) :
    (y-x)*((y-x)+(a-b)) ≤ g^2*(a*b) := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have h₂ : ((y-x)*(a-b))^2 ≤ (g^2*(A*(b-B)+B*(a-A)))^2 := by
    rw [mul_pow]
    refine (mul_le_mul h₀ h₁ (sq_nonneg _) (by positivity)).trans ?_
    nlinarith only [sq_nonneg (g^2*(A*(b-B)-B*(a-A)))]
  have h₃ : (y-x)*(a-b) ≤ g^2*(A*(b-B)+B*(a-A)) :=
    le_of_sq_le_sq h₂ (by positivity)
  nlinarith only [h₀,h₃,mul_nonneg (sq_nonneg g) (mul_nonneg ha' hb')]

theorem of_credit (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : A ≤ x-u) (hb : B ≤ y-v)
    (h₀ : (y-x)^2 ≤ g^2*(A*B))
    (h₁ : ((x-u)-(y-v))^2 ≤ 4*g^2*((x-u-A)*(y-v-B))) :
    PairBound g x y u v := by
  refine ⟨by linarith,?_⟩
  linarith only [det_drop hA hB ha hb h₀ h₁]

theorem of_approx {w z ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hε : 0 ≤ ε)
    (ha : A+ε*w ≤ x-u) (hb : B+ε*z ≤ y-v)
    (h₀ : (y-x)^2 ≤ g^2*(A*B))
    (h₁ : ((x-u)-(y-v))^2 ≤ 4*g^2*ε^2*(w*z)) :
    PairBound g x y u v := by
  have hwa : ε*w ≤ x-u-A := by linarith only [ha]
  have hzb : ε*z ≤ y-v-B := by linarith only [hb]
  apply of_credit hA hB (by nlinarith only [ha,mul_nonneg hε hw])
    (by nlinarith only [hb,mul_nonneg hε hz]) h₀
  refine h₁.trans ?_
  rw [show 4*g^2*ε^2*(w*z) = 4*g^2*((ε*w)*(ε*z)) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hwa hzb (by positivity) ((mul_nonneg hε hw).trans hwa)) (by positivity)

private theorem excess_le {w z ε : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) (hε : 0 ≤ ε)
    (hg : 0 ≤ g) (h₁ : max w z ≤ (1+ε*g)*min w z)
    (h₂ : |a-b| ≤ 2*max w z) (h₃ : |a-b| ≤ 2*g*ε*max w z) :
    (a-b)^2 ≤ 4*g^2*(2*ε)^2*(w*z) := by
  have hn : 0 ≤ min w z := le_min hw hz
  have hc : |a-b| ≤ 4*g*ε*min w z := by
    by_cases h : max w z ≤ 2*min w z
    · refine h₃.trans ((mul_le_mul_of_nonneg_left h (show 0 ≤ 2*g*ε by positivity)).trans ?_)
      exact le_of_eq (by ring)
    linarith only [h₁,h₂,h]
  rw [← sq_abs (a-b)]
  refine (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans ?_
  have hh := mul_le_mul (min_le_left w z) (min_le_right w z) hn hw
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (show (min w z)^2 ≤ w*z by rwa [sq])
    (sq_nonneg _)).trans (le_of_eq (by ring))

/-- A small, uniform relative credit suffices under a derivative bound
and a Lipschitz estimate between a configuration and its transposition.
The relative scales w and z may be very different at widely spaced marks. -/
theorem of_regular {w z ε : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hε : 0 ≤ ε) (hg : 0 ≤ g)
    (ha : A+(2*ε)*w ≤ x-u) (hb : B+(2*ε)*z ≤ y-v)
    (h₀ : (y-x)^2 ≤ g^2*(A*B))
    (h₁ : max w z ≤ (1+ε*g)*min w z)
    (h₂ : x-u ≤ 2*w) (h₃ : y-v ≤ 2*z)
    (h₄ : |(x-u)-(y-v)| ≤ 2*g*ε*max w z) :
    PairBound g x y u v := by
  apply of_approx hA hB hw hz (by positivity) ha hb h₀
  apply excess_le hw hz hε hg h₁ _ h₄
  have ha' : 0 ≤ x-u := le_trans (by positivity) ha
  have hb' : 0 ≤ y-v := le_trans (by positivity) hb
  rw [abs_le]
  constructor
  · linarith only [ha',h₃,le_max_right w z]
  · linarith only [hb',h₂,le_max_left w z]

/-- The horizontal one-cell transition is the gap-one endpoint of exactly
the same determinant estimate, even if the reverse move is unavailable. -/
theorem horizontal (h : PairBound 1 x y u v) : v ≤ x := by
  by_contra! hv
  have hu : u < y := by linarith only [hv,h.tr]
  have hd := h.det
  nlinarith only [hd,mul_pos (sub_pos.mpr hv) (sub_pos.mpr hu)]

end Transpose.Cells.PairBound
