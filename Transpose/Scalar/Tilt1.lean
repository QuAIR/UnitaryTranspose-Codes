module

public import Transpose.Scalar.Polynomials

@[expose] public section

/-! Closed rectangular checks for the affine loss (second range). -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Transpose.Robin.Large.Box

private theorem tilt1_1 {a r : ℝ} (ha : 31/50 ≤ a) (hb : a ≤ 37/50)
    (hr : 0 ≤ r) (ht : r ≤ 1/2) :
    0 < tilt true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 37/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/2+1/1000000 by linarith)
  simp only [tilt, U, V, L, e, credit, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem tilt1_2 {a r : ℝ} (ha : 31/50 ≤ a) (hb : a ≤ 37/50)
    (hr : 1/2 ≤ r) (ht : r ≤ 1) :
    0 < tilt true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 37/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [tilt, U, V, L, e, credit, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem tilt1_3 {a r : ℝ} (ha : 37/50 ≤ a) (hb : a ≤ 43/50)
    (hr : 0 ≤ r) (ht : r ≤ 1/2) :
    0 < tilt true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 43/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/2+1/1000000 by linarith)
  simp only [tilt, U, V, L, e, credit, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem tilt1_4 {a r : ℝ} (ha : 37/50 ≤ a) (hb : a ≤ 43/50)
    (hr : 1/2 ≤ r) (ht : r ≤ 1) :
    0 < tilt true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 43/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [tilt, U, V, L, e, credit, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

theorem tilt1 {a r : ℝ} (ha : 31/50 ≤ a) (hb : a ≤ 43/50)
    (hr : 0 ≤ r) (ht : r ≤ 1) (_hw : 3/10 ≤ a*r) :
    0 < tilt true a r := by
  rcases le_total a (37/50) with ax | ax <;> rcases le_total r (1/2) with ry | ry
  · exact tilt1_1 ha ax hr ry
  · exact tilt1_2 ha ax ry ht
  · exact tilt1_3 ax hb hr ry
  · exact tilt1_4 ax hb ry ht

end Transpose.Robin.Large.Box
