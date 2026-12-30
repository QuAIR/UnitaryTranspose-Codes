module

public import Transpose.Scalar.Polynomials

@[expose] public section

/-! Closed rectangular checks for the intercept (second range). -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Transpose.Robin.Large.Box

private theorem margin1_1 {a r : ℝ} (ha : 31/50 ≤ a) (hb : a ≤ 37/50)
    (hr : 0 ≤ r) (ht : r ≤ 1/2) :
    0 < margin true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 37/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/2+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem margin1_2_1 {a r : ℝ} (ha : 31/50 ≤ a) (hb : a ≤ 17/25)
    (hr : 1/2 ≤ r) (ht : r ≤ 3/4) :
    0 < margin true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 17/25+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 3/4+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem margin1_2_2 {a r : ℝ} (ha : 31/50 ≤ a) (hb : a ≤ 17/25)
    (hr : 3/4 ≤ r) (ht : r ≤ 1) :
    0 < margin true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 17/25+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem margin1_2_3 {a r : ℝ} (ha : 17/25 ≤ a) (hb : a ≤ 37/50)
    (hr : 1/2 ≤ r) (ht : r ≤ 3/4) :
    0 < margin true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 37/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 3/4+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem margin1_2_4 {a r : ℝ} (ha : 17/25 ≤ a) (hb : a ≤ 37/50)
    (hr : 3/4 ≤ r) (ht : r ≤ 1) :
    0 < margin true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 37/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem margin1_2 {a r : ℝ} (ha : 31/50 ≤ a) (hb : a ≤ 37/50)
    (hr : 1/2 ≤ r) (ht : r ≤ 1) (_hw : 3/10 ≤ a*r) :
    0 < margin true a r := by
  rcases le_total a (17/25) with ax | ax <;> rcases le_total r (3/4) with ry | ry
  · exact margin1_2_1 ha ax hr ry
  · exact margin1_2_2 ha ax ry ht
  · exact margin1_2_3 ax hb hr ry
  · exact margin1_2_4 ax hb ry ht

private theorem margin1_3 {a r : ℝ} (ha : 37/50 ≤ a) (hb : a ≤ 43/50)
    (hr : 0 ≤ r) (ht : r ≤ 1/2) :
    0 < margin true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 43/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/2+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem margin1_4_1 {a r : ℝ} (ha : 37/50 ≤ a) (hb : a ≤ 4/5)
    (hr : 1/2 ≤ r) (ht : r ≤ 3/4) :
    0 < margin true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 4/5+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 3/4+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem margin1_4_2 {a r : ℝ} (ha : 37/50 ≤ a) (hb : a ≤ 4/5)
    (hr : 3/4 ≤ r) (ht : r ≤ 1) :
    0 < margin true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 4/5+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem margin1_4_3 {a r : ℝ} (ha : 4/5 ≤ a) (hb : a ≤ 43/50)
    (hr : 1/2 ≤ r) (ht : r ≤ 3/4) :
    0 < margin true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 43/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 3/4+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem margin1_4_4 {a r : ℝ} (ha : 4/5 ≤ a) (hb : a ≤ 43/50)
    (hr : 3/4 ≤ r) (ht : r ≤ 1) :
    0 < margin true a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 43/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, ite_true]
  field_simp
  ring_nf
  positivity

private theorem margin1_4 {a r : ℝ} (ha : 37/50 ≤ a) (hb : a ≤ 43/50)
    (hr : 1/2 ≤ r) (ht : r ≤ 1) (_hw : 3/10 ≤ a*r) :
    0 < margin true a r := by
  rcases le_total a (4/5) with ax | ax <;> rcases le_total r (3/4) with ry | ry
  · exact margin1_4_1 ha ax hr ry
  · exact margin1_4_2 ha ax ry ht
  · exact margin1_4_3 ax hb hr ry
  · exact margin1_4_4 ax hb ry ht

theorem margin1 {a r : ℝ} (ha : 31/50 ≤ a) (hb : a ≤ 43/50)
    (hr : 0 ≤ r) (ht : r ≤ 1) (hw : 3/10 ≤ a*r) :
    0 < margin true a r := by
  rcases le_total a (37/50) with ax | ax <;> rcases le_total r (1/2) with ry | ry
  · exact margin1_1 ha ax hr ry
  · exact margin1_2 ha ax ry ht hw
  · exact margin1_3 ax hb hr ry
  · exact margin1_4 ax hb ry ht hw

end Transpose.Robin.Large.Box
