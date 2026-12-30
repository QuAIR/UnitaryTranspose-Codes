module

public import Transpose.Comparison.Robin.Tent
public import Transpose.Comparison.Robin.Lift

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Set
variable {I : Type} (d : Hills I) {S : Set ℝ} {x y : ℝ}

def dress (r : ℝ → ℝ) (S : Set ℝ) (x : ℝ) := d.h x + tent d.h r S x

theorem dress_follows (r : ℝ → ℝ) (hs : S.Finite) : d.Follows (d.dress r S) := by
  constructor
  · intro i x hx y hy hxy
    have hh := d.fall i hx hy hxy
    have hb : ∀ z ∈ uIcc y x, d.h z ∈ uIcc (d.h y) (d.h x) := by
      rw [uIcc_comm,uIcc_of_le hxy.le,uIcc_of_le hh.le]
      intro z hz
      have hz' := Icc_subset_Icc hx.1 hy.2 hz
      exact ⟨(d.fall i).antitoneOn hz' hy hz.2, (d.fall i).antitoneOn hx hz' hz.1⟩
    have he := tent_step (r := r) hs hb
    rw [abs_of_neg (sub_neg.mpr hh)] at he
    unfold dress
    linarith
  · intro x y hxy hc
    have hh := d.rise hxy hc
    have hb : ∀ z ∈ uIcc x y, d.h z ∈ uIcc (d.h x) (d.h y) := by
      rw [uIcc_of_le hxy.le,uIcc_of_le hh.le]
      intro z hz
      constructor
      · rcases hz.1.eq_or_lt with h|h
        · rw [h]
        · exact (d.rise h (fun i hi => hz.2.trans (hc i hi))).le
      · rcases hz.2.eq_or_lt with h|h
        · rw [h]
        · exact (d.rise h (fun i hi => hc i (hz.1.trans_lt hi))).le
    have he := tent_step (r := r) hs hb
    rw [abs_of_neg (sub_neg.mpr hh)] at he
    unfold dress
    linarith

variable [Fintype I]
def tilt (r : ℝ → ℝ) (hs : S.Finite) : Hills I :=
  d.lift (d.dress r S) (d.dress_follows r hs)

theorem tilt_ge (r : ℝ → ℝ) (hs : S.Finite) : d.h ≤ (d.tilt r hs).h :=
  fun _ => le_add_of_nonneg_right (tent_zero hs)

end Transpose.Robin.Fit.Hills
