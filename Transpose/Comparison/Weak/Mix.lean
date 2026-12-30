module

public import Transpose.Comparison.Weak.Gap
public import Transpose.Comparison.Weak.GuardMean

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

variable {w c : ℝ}

def blend (w : ℝ) (f g : Marks → ℝ) : Marks → ℝ :=
  fun r => (1-w)*f r + w*g r

theorem Nice.blend (h : Nice n f) (k : Nice n g) (hw : 0 < w) (hu : w ≤ 1) :
    Nice n (blend w f g) where
  mono := fun _ _ t => add_le_add
    (mul_le_mul_of_nonneg_left (h.mono t) (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left (k.mono t) hw.le)
  lip := by
    intro r s u t
    have h₀ := (abs_le.mp (h.lip t))
    have h₁ := (abs_le.mp (k.lip t))
    unfold Weak.blend
    rw [abs_le]
    constructor <;> linarith only [
      mul_le_mul_of_nonneg_left h₀.1 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h₀.2 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h₁.1 hw.le,mul_le_mul_of_nonneg_left h₁.2 hw.le]

theorem cube_blend (h : Nice n f) (k : Nice n g) (hd : 0 < δ)
    (l : List ℕ) (w : ℝ) (r : Marks) :
    cube δ l (blend w f g) r = (1-w)*cube δ l f r + w*cube δ l g r := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih =>
    simp only [cube,one,ih]
    rw [avg_add δ (F := fun z => (1-w)*cube δ l f (shift r i z))
      (G := fun z => w*cube δ l g (shift r i z))
      (continuous_const.mul ((h.cube hd l).lip.cont r i))
      (continuous_const.mul ((k.cube hd l).lip.cont r i)),avg_mul,avg_mul]

theorem slope_blend (h : Nice n f) (k : Nice n g) (hd : 0 < δ)
    (w : ℝ) (r : Marks) (j : ℕ) :
    slope n δ (blend w f g) j r = (1-w)*slope n δ f j r + w*slope n δ g j r := by
  unfold slope jump
  rw [cube_blend h k hd,cube_blend h k hd]
  ring

abbrev mixed (S : WeakSmooth c) (n : ℕ) (w : ℝ) (i : ℕ) :=
  blend w (point S n i) (guardVal n i)

variable (S : WeakSmooth c)

theorem mixed_nice (hi : i ≤ n) (hw : 0 < w) (hu : w ≤ 1) :
    Nice n (mixed S n w i) :=
  (point_nice S hi).blend (guard_nice hi) hw hu

theorem mixed_swap (hi : i ≤ n) (hj : j ≤ n) (w : ℝ) (r : Marks) :
    mixed S n w i (r ∘ Equiv.swap i j) = mixed S n w j r := by
  unfold mixed blend point
  rw [S.swap r hi hj,guard_swap hi hj]

theorem mixed_gm (hi : i ≤ n) (hj : j ≤ n) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hw : 0 < w) (hu : w ≤ 1) (r : Marks) :
    (1-w)*√(slope n δ (point S n i) j r * slope n δ (point S n j) i r)
      + w*gain n |r j-r i| ≤
      √(slope n δ (mixed S n w i) j r * slope n δ (mixed S n w j) i r) := by
  have ha := point_nice S hi
  have hb := point_nice S hj
  have ht := guard_nice hi
  have hz := guard_nice hj
  rw [mixed,mixed,slope_blend ha ht hd,slope_blend hb hz hd]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (guard_product hi hj hd hd' r) hw.le)
    _).trans (gm_mix (sub_nonneg.mpr hu) hw.le
      (ha.slope_unit hd j r).1 (hb.slope_unit hd i r).1
      (ht.slope_unit hd j r).1 (hz.slope_unit hd i r).1)

theorem mix_abs (hw : 0 < w) (hu : w ≤ 1)
    (x y z v : ℝ) :
    |((1-w)*x+w*y)-((1-w)*z+w*v)| ≤ (1-w)*|x-z| + w*|y-v| := by
  rw [show ((1-w)*x+w*y)-((1-w)*z+w*v) = (1-w)*(x-z)+w*(y-v) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_pos hw]

end Transpose.Weak
