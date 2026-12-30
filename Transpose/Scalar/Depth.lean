module

public import Transpose.Scalar.Locate
public import Transpose.Scalar.Margin0
public import Transpose.Scalar.Tilt0
public import Transpose.Scalar.Margin1
public import Transpose.Scalar.Tilt1

@[expose] public section

/-! The two cleared signs imply the depth test by affine interpolation.
The rectangle checks include the equality case at the probe itself. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Transpose.Robin.Large.Box

variable {I : Finset ℕ} {v : ℕ → ℝ} {δ a r : ℝ}

def prize (i : Bool) (a : ℝ) :=
  ((if i then probe1 a else probe0 a) - cap a - 1/100)*(a+3/10)/2

def loss (i : Bool) (a : ℝ) := if i then loss1 a else loss0 a

theorem positive (i : Bool) (ha : 0 < a) (hA : a ≤ 43/50) : 0 < J i a := by
  cases i
  · simpa [J] using (show 0 < 1+a by positivity)
  · simpa [J] using probeDen ha hA

theorem denominators (i : Bool) (ha : 0 < a) (hA : a ≤ 43/50) :
    U i a = prize i a * (den a * J i a) ∧ V i a = loss i a * J i a := by
  have hn := den_pos ha.le hA
  have hp := probeDen ha hA
  cases i
  · constructor <;> simp [prize, loss, U, V, J, Y, L, cap, probe0, loss0] <;>
      field_simp <;> ring
  · simp [prize, loss, U, V, J, Y, L, cap, probe1, loss1, slope1]
    set y := 2*a+3/10-a^3
    constructor <;> field_simp <;> ring

theorem clear (i : Bool) (ha : 0 < a) (hA : a ≤ 43/50) (r : ℝ) :
    margin i a r = (prize i a-cost a (a*r))*((1-a^2)*den a*J i a) ∧
    tilt i a r = (credit a (a*r)*prize i a-cost a (a*r)*loss i a)*
      ((1-a^2)*den a*J i a) := by
  have hd : 0 < 1-a^2 := by nlinarith
  obtain ⟨hU,hV⟩ := denominators i ha hA
  unfold margin tilt
  rw [hU,hV,cost_eq]
  constructor <;> field_simp

theorem affine {i : Bool} (ha : 0 < a) (hA : a ≤ 43/50)
    (hr : 0 < r) (hR : r < 1) (hδ : 0 ≤ δ)
    (ht : δ*credit a (a*r) < cost a (a*r))
    (hm : 0 < margin i a r) (hs : 0 < tilt i a r) :
    cost a (a*r)-δ*credit a (a*r) ≤ prize i a-δ*loss i a := by
  have hd : 0 < 1-a^2 := by nlinarith
  have hn := den_pos ha.le hA
  have hj := positive i ha hA
  have hD : 0 < (1-a^2)*den a*J i a := by positivity
  obtain ⟨hm',hs'⟩ := clear i ha hA r
  rw [hm'] at hm
  rw [hs'] at hs
  have hu := pos_of_mul_pos_left hm hD.le
  have hv := pos_of_mul_pos_left hs hD.le
  have hc : 0 < credit a (a*r) := by
    rw [credit_eq]
    have := (basic ha.le hA hr.le hR.le).1
    positivity
  have hp := lt_of_le_of_lt (mul_nonneg hδ hc.le) ht
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_pos (sub_pos.mpr ht) hu, mul_nonneg hδ hv.le]

theorem compare (h : Data I v δ (left a) (left (a*r)))
    (ha : 1/2 ≤ a) (hA : a ≤ 43/50) (hr : 0 < r) (hR : r < 1)
    (hw : 3/10 ≤ a*r) (ht : δ*credit a (a*r) < cost a (a*r)) :
    cost a (a*r)-δ*credit a (a*r) ≤
    (right (3/10)-left a)*D I v δ (left a) (right (3/10)) := by
  have ha' : 0 < a := by linarith
  rcases le_total a (31/50) with h₀|h₁
  · exact (affine ha' hA hr hR h.hd ht (margin0 ha h₀ hr.le hR.le hw)
      (tilt0 ha h₀ hr.le hR.le hw)).trans (depth0 h ha hA)
  · exact (affine ha' hA hr hR h.hd ht (margin1 h₁ hA hr.le hR.le hw)
      (tilt1 h₁ hA hr.le hR.le hw)).trans (depth1 h h₁ hA)

theorem pays {w : ℝ} (h : Data I v δ (left a) (left w)) (hl : 7/100 ≤ left a) :
    Pays I v δ (left a) (left w) := by
  obtain ⟨hw,hw',hA,haw⟩ := data_ranges h hl
  have ha := hw.trans hw'
  let r := w/a
  have hr : 0 < r := div_pos hw ha
  have hR : r < 1 := (div_lt_one ha).mpr hw'
  have hw₀ : w = a*r := (mul_div_cancel₀ w ha.ne').symm
  rw [hw₀] at h haw ⊢
  by_cases ht : δ * credit a (a*r) < cost a (a*r)
  · obtain ⟨ha₁,hw₁⟩ := locate h ha hA hr hR haw ht
    refine ⟨right (3/10), by unfold left right; linarith, by unfold left right; linarith, ?_⟩
    rw [target,correction]
    exact compare h ha₁.le hA hr hR hw₁ ht
  refine ⟨1-left (a*r), by unfold left; nlinarith, le_rfl, ?_⟩
  rw [target,correction,h.endpt,mul_zero]
  linarith

end Transpose.Robin.Large.Box
