module

public import Transpose.Comparison.Weak.Slope

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

theorem gm_lin {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ≤ √(x*y))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 2*a*b*t ≤ a^2*x + b^2*y := by
  rw [sqrt_mul hx] at ht
  have hh := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*a*b by positivity)
  refine hh.trans ?_
  have hv := sq_nonneg (a*√x-b*√y)
  nlinarith only [hv,congrArg (fun t => a^2*t) (sq_sqrt hx),
    congrArg (fun t => b^2*t) (sq_sqrt hy)]

theorem gm_bound {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 2*a*b*t ≤ a^2*x + b^2*y) :
    t ≤ √(x*y) := by
  rcases le_or_gt t 0 with ht|ht
  · exact ht.trans (sqrt_nonneg _)
  by_cases he : x = 0
  · have hd := hh (y+1) t (by positivity) ht.le
    rw [he,mul_zero] at hd
    nlinarith only [hd,show 0 < t^2 by positivity,show 0 ≤ y*t^2 by positivity]
  apply Real.le_sqrt_of_sq_le
  apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne hx (Ne.symm he))).mp
  linarith only [hh t x ht.le hx]

theorem gm_mix {x y t z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hz : 0 ≤ z) :
    a*√(x*y)+b*√(t*z) ≤ √((a*x+b*t)*(a*y+b*z)) := by
  apply gm_bound (by positivity) (by positivity)
  intro p q hp hq
  linarith only [mul_le_mul_of_nonneg_left (gm_lin hx hy le_rfl hp hq) ha,
    mul_le_mul_of_nonneg_left (gm_lin ht hz le_rfl hp hq) hb]

theorem avg_gm {F G : ℝ → ℝ} (hd : 0 < δ) (h : Continuous F) (k : Continuous G)
    (hh : ∀ z ∈ Set.Icc (0:ℝ) δ, 0 ≤ F z ∧ 0 ≤ G z ∧ u ≤ √(F z * G z)) :
    0 ≤ avg δ F ∧ 0 ≤ avg δ G ∧ u ≤ √(avg δ F * avg δ G) := by
  have ha := avg_lower hd h (fun z hz => (hh z hz).1)
  have hb := avg_lower hd k (fun z hz => (hh z hz).2.1)
  refine ⟨ha,hb,gm_bound ha hb ?_⟩
  intro x y hx hy
  have hf : Continuous (fun z => x^2*F z) := continuous_const.mul h
  have hg : Continuous (fun z => y^2*G z) := continuous_const.mul k
  rw [← avg_mul,← avg_mul,← avg_add δ hf hg]
  apply avg_lower hd (hf.add hg)
  exact fun z hz => gm_lin (hh z hz).1 (hh z hz).2.1 (hh z hz).2.2 hx hy

theorem cube_gm {l : List ℕ} (h : Lip n a f) (k : Lip n b g)
    (hd : 0 < δ) (hl : l.Nodup)
    (hh : ∀ s, Box r δ l s → 0 ≤ f s ∧ 0 ≤ g s ∧ u ≤ √(f s * g s)) :
    0 ≤ cube δ l f r ∧ 0 ≤ cube δ l g r ∧
      u ≤ √(cube δ l f r * cube δ l g r) := by
  induction l generalizing r with
  | nil => exact hh r (Box.start _ _)
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    refine avg_gm hd ((h.cube hd l).cont r i) ((k.cube hd l).cont r i) ?_
    exact fun z hz => ih hl (fun s hs => hh s (hs.next hi hz))

end Transpose.Weak
