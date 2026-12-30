module

public import Transpose.Lower.Potential
public import Transpose.Lower.Free.SmoothRound

@[expose] public section

/-! Discrete comparison with a variable environment. For two marks at
gap one the same calculation proves the formal horizontal test, even
when the two marks share their final stored coordinate. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Lower.Large
open Cells LowFree Real
variable {d q m i j : ℕ} {h : Columns} {c r : ℝ} (H : Large d)
include H

theorem rounded (S : CubeSmooth c r) (b : LowReset.Budget (cost S (count d q)) (margin d) (eps d))
    (hm : m ≤ q) (v : Level d m h) (hj : h j < d)
    (hj' : j < q+2) (i : ℕ) :
    Round.Approx (eps d) (credit d)
      (adjusted S d q h i - adjusted S d q (grow h j) i)
      (derivative S d q h i j) (velocity d h j) := by
  rw [H.adjusted_step S hm v hj']
  have a := derivative_unit S d q h i j
  have hu := H.step_free v.toValid hj
  have hD := zero_le_one.trans b.one
  exact Round.approx H.ep.le H.small H.credit_pos.le a.1 a.2 hD H.margin_pos
    (by linarith only [b.large,hD]) (H.velocity_pos v.toValid j).le
    (H.velocity_le v.toValid j) H.credit_le hu.1 hu.2.2 (H.potential_step S hm v hj i).2

theorem adjusted_cross (S : CubeSmooth c r) (hm : m ≤ q) (v : Level d m h) (hij : i < j) :
    (adjusted S d q h j - adjusted S d q h i)^2 ≤ (gap h i j)^2 *
      ((derivative S d q h i j * velocity d h j)*(derivative S d q h j i * velocity d h i)) := by
  have hc := S.cross (position d h) (index_le d q i) (index_le d q j)
  rw [H.position_index hm v i,H.position_index hm v j] at hc
  unfold adjusted
  rw [add_sub_add_right_eq_sub]
  refine hc.trans ((mul_le_mul_of_nonneg_right (H.gap_bound v.toValid hij)
    (mul_nonneg (derivative_unit S d q h i j).1 (derivative_unit S d q h j i).1)).trans ?_)
  exact le_of_eq (by ring)

theorem derivative_change (S : CubeSmooth c r)
    (b : LowReset.Budget (cost S (count d q)) (margin d) (eps d))
    (hm : m ≤ q) (v : Level d m h) (hij : i < j) :
    |derivative S d q h i j - derivative S d q h j i| ≤ eps d * gap h i j := by
  have hc := S.change (position d h) (index_le d q i) (index_le d q j)
  rw [H.position_index hm v i,H.position_index hm v j] at hc
  have h₀ := zero_le_one.trans b.one
  have h₁ : 0 ≤ gap h i j := (sub_pos.mpr (v.toValid.ct_mono hij)).le
  refine hc.trans ((mul_le_mul_of_nonneg_left (H.position_gap v.toValid hij) h₀).trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ H.margin_pos]
  linarith only [mul_le_mul_of_nonneg_right
    (show cost S (count d q) ≤ eps d * margin d by linarith only [h₀,b.large]) h₁]

theorem dual (S : CubeSmooth c r)
    (b : LowReset.Budget (cost S (count d q)) (margin d) (eps d)) :
    Dual d q (adjusted S d q) := by
  apply dual_of_pairs
  · intro m h i hm v hi _
    have hi' := hi.le v.toValid v.width
    rw [← sub_nonneg,H.adjusted_step S hm.le v (by omega : i < q+2)]
    have hc := H.credit_pos
    have he := H.ep
    have ht := (H.delta_bounds v.toValid hi.1).1
    exact add_nonneg (H.potential_step S hm.le v hi.1 i).1 (by positivity)
  intro m h i j hm v hij hi hj
  have hi' := hi.le v.toValid v.width
  have hj' : h j < d ∧ j < q+2 := by
    rcases hj with hj|⟨rfl,he⟩
    · have hh := hj.le v.toValid v.width
      exact ⟨hj.1,by omega⟩
    exact ⟨he ▸ hi.1,by omega⟩
  have hg : 1 ≤ gap h i j := by
    have ht : (h j:ℝ) ≤ h i := by exact_mod_cast v.sorted hij.le
    have hs : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    unfold gap ct
    linarith only [ht,hs]
  have ha := derivative_unit S d q h i j
  have hb := derivative_unit S d q h j i
  exact Round.pair (H.rounded S b hm.le v hj'.1 hj'.2 i)
    (H.rounded S b hm.le v hi.1 (by omega) j)
    H.ep.le H.small H.credit_pos.le ha.1 ha.2 hb.1 hb.2
    (H.velocity_pos v.toValid j).le (H.velocity_pos v.toValid i).le hg
    (H.velocity_ratio v.toValid hij) (H.derivative_change S b hm.le v hij)
    (H.adjusted_cross S hm.le v hij)

end Transpose.Lower.Large
