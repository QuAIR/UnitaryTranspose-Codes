module

public import Transpose.Comparison.Weak.Swap
public import Transpose.Comparison.Weak.GuardStep

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

theorem nice_gap (h : Nice n f) (hd : 0 < δ) (hi : i ≤ n) (hj : j ≤ n)
    (hs : ∀ r : Marks, f (r ∘ Equiv.swap i j) = g r) (r : Marks) :
    |mean n δ g r - mean n δ f r| ≤ |r j-r i| := by
  rw [← mean_swap h.lip hd hi hj hs]
  simpa only [one_mul] using (h.mean hd).lip (near_swap n r i j)

theorem mean_equal (hf : Nice n f) (hg : Nice n g) (hd : 0 < δ)
    (h : ∀ s, Near n s r δ → f s = g s) :
    mean n δ f r = mean n δ g r := by
  have he := cube_mono_box hf.lip hg.lip hd (ids_nd n)
    (r := r) (fun s hs => (h s (hs.near hd n)).le)
  have ht := cube_mono_box hg.lip hf.lip hd (ids_nd n)
    (r := r) (fun s hs => (h s (hs.near hd n)).ge)
  exact le_antisymm he ht

theorem guard_tie (hi : i ≤ n) (hj : j ≤ n) (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : |r j-r i| ≤ width n/2) :
    mean n δ (guardVal n i) r = mean n δ (guardVal n j) r := by
  apply mean_equal (guard_nice hi) (guard_nice hj) hd
  intro s hs
  have he : |s j - s i| ≤ width n := by
    have ha := abs_sub_le (s j) (r j) (s i)
    have hb := abs_sub_le (r j) (r i) (s i)
    linarith only [ha,hb,ht,hs j hj,hs.symm i hi,hd',width_large n]
  rcases le_total (s i) (s j) with h|h
  · exact guard_same hj h (abs_le.mp he).2
  exact (guard_same hi h (abs_sub_le_iff.mp he).2).symm

theorem guard_slope (hi : i ≤ n) (hj : j ≤ n) (hd : 0 < δ) (hd' : δ ≤ 1)
    (r : Marks) : gain n |r j-r i| ≤ slope n δ (guardVal n i) j r := by
  have hh := guard_nice hi
  rw [slope,jump_cube hh.lip hd]
  apply cube_lower (hh.jump hd j) hd ((ids_nd n).erase _)
  intro s hs
  apply (le_div_iff₀ hd).mpr
  exact guard_gain hi hj (fun k hk => ((hs.near hd n) k hk).trans hd') hd hd'

theorem guard_product (hi : i ≤ n) (hj : j ≤ n) (hd : 0 < δ) (hd' : δ ≤ 1)
    (r : Marks) :
    gain n |r j-r i| ≤ √(slope n δ (guardVal n i) j r * slope n δ (guardVal n j) i r) := by
  have ha := guard_slope hi hj hd hd' r
  have hb := guard_slope hj hi hd hd' r
  rw [abs_sub_comm] at hb
  have hp := (gain_pos n (abs_nonneg (r j-r i))).le
  exact Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul ha hb hp (hp.trans ha))

end Transpose.Weak
