module

public import Transpose.Scalar.Polynomials

@[expose] public section

/-! Closed rectangular checks for the affine loss (first range). -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Transpose.Robin.Large.Box

private theorem tilt0_1 {a r : ℝ} (_ha : 1/2 ≤ a) (hb : a ≤ 14/25)
    (hr : 0 ≤ r) (ht : r ≤ 1/2) (hw : 3/10 ≤ a*r) :
    0 < tilt false a r := by
  have hu := mul_le_mul hb ht (by linarith) (by norm_num)
  linarith

private theorem tilt0_2 {a r : ℝ} (ha : 1/2 ≤ a) (hb : a ≤ 14/25)
    (hr : 1/2 ≤ r) (ht : r ≤ 1) :
    0 < tilt false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 14/25+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [tilt, U, V, L, e, credit, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem tilt0_3 {a r : ℝ} (ha : 14/25 ≤ a) (hb : a ≤ 31/50)
    (hr : 0 ≤ r) (ht : r ≤ 1/2) :
    0 < tilt false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 31/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/2+1/1000000 by linarith)
  simp only [tilt, U, V, L, e, credit, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem tilt0_4 {a r : ℝ} (ha : 14/25 ≤ a) (hb : a ≤ 31/50)
    (hr : 1/2 ≤ r) (ht : r ≤ 1) :
    0 < tilt false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 31/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [tilt, U, V, L, e, credit, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

theorem tilt0 {a r : ℝ} (ha : 1/2 ≤ a) (hb : a ≤ 31/50)
    (hr : 0 ≤ r) (ht : r ≤ 1) (hw : 3/10 ≤ a*r) :
    0 < tilt false a r := by
  rcases le_total a (14/25) with ax | ax <;> rcases le_total r (1/2) with ry | ry
  · exact tilt0_1 ha ax hr ry hw
  · exact tilt0_2 ha ax ry ht
  · exact tilt0_3 ax hb hr ry
  · exact tilt0_4 ax hb ry ht

end Transpose.Robin.Large.Box
