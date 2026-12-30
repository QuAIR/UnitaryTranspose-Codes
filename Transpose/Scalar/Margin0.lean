module

public import Transpose.Scalar.Polynomials

@[expose] public section

/-! Closed rectangular checks for the intercept (first range). -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Transpose.Robin.Large.Box

private theorem margin0_1 {a r : ℝ} (_ha : 1/2 ≤ a) (hb : a ≤ 14/25)
    (hr : 0 ≤ r) (ht : r ≤ 1/2) (hw : 3/10 ≤ a*r) :
    0 < margin false a r := by
  have hu := mul_le_mul hb ht (by linarith) (by norm_num)
  linarith

private theorem margin0_2 {a r : ℝ} (ha : 1/2 ≤ a) (hb : a ≤ 14/25)
    (hr : 1/2 ≤ r) (ht : r ≤ 1) :
    0 < margin false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 14/25+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem margin0_3 {a r : ℝ} (ha : 14/25 ≤ a) (hb : a ≤ 31/50)
    (hr : 0 ≤ r) (ht : r ≤ 1/2) :
    0 < margin false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 31/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/2+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem margin0_4_1 {a r : ℝ} (ha : 14/25 ≤ a) (hb : a ≤ 59/100)
    (hr : 1/2 ≤ r) (ht : r ≤ 3/4) :
    0 < margin false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 59/100+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 3/4+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem margin0_4_2 {a r : ℝ} (ha : 14/25 ≤ a) (hb : a ≤ 59/100)
    (hr : 3/4 ≤ r) (ht : r ≤ 1) :
    0 < margin false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 59/100+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem margin0_4_3_1 {a r : ℝ} (ha : 59/100 ≤ a) (hb : a ≤ 121/200)
    (hr : 1/2 ≤ r) (ht : r ≤ 5/8) :
    0 < margin false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 121/200+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 5/8+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem margin0_4_3_2 {a r : ℝ} (ha : 59/100 ≤ a) (hb : a ≤ 121/200)
    (hr : 5/8 ≤ r) (ht : r ≤ 3/4) :
    0 < margin false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 121/200+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 3/4+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem margin0_4_3_3 {a r : ℝ} (ha : 121/200 ≤ a) (hb : a ≤ 31/50)
    (hr : 1/2 ≤ r) (ht : r ≤ 5/8) :
    0 < margin false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 31/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 5/8+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem margin0_4_3_4 {a r : ℝ} (ha : 121/200 ≤ a) (hb : a ≤ 31/50)
    (hr : 5/8 ≤ r) (ht : r ≤ 3/4) :
    0 < margin false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 31/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 3/4+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem margin0_4_3 {a r : ℝ} (ha : 59/100 ≤ a) (hb : a ≤ 31/50)
    (hr : 1/2 ≤ r) (ht : r ≤ 3/4) (_hw : 3/10 ≤ a*r) :
    0 < margin false a r := by
  rcases le_total a (121/200) with ax | ax <;> rcases le_total r (5/8) with ry | ry
  · exact margin0_4_3_1 ha ax hr ry
  · exact margin0_4_3_2 ha ax ry ht
  · exact margin0_4_3_3 ax hb hr ry
  · exact margin0_4_3_4 ax hb ry ht

private theorem margin0_4_4 {a r : ℝ} (ha : 59/100 ≤ a) (hb : a ≤ 31/50)
    (hr : 3/4 ≤ r) (ht : r ≤ 1) :
    0 < margin false a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 31/50+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1+1/1000000 by linarith)
  simp only [margin, U, Y, J, toll, den, num, Bool.false_eq_true, ite_false]
  field_simp
  ring_nf
  positivity

private theorem margin0_4 {a r : ℝ} (ha : 14/25 ≤ a) (hb : a ≤ 31/50)
    (hr : 1/2 ≤ r) (ht : r ≤ 1) (hw : 3/10 ≤ a*r) :
    0 < margin false a r := by
  rcases le_total a (59/100) with ax | ax <;> rcases le_total r (3/4) with ry | ry
  · exact margin0_4_1 ha ax hr ry
  · exact margin0_4_2 ha ax ry ht
  · exact margin0_4_3 ax hb hr ry hw
  · exact margin0_4_4 ax hb ry ht

theorem margin0 {a r : ℝ} (ha : 1/2 ≤ a) (hb : a ≤ 31/50)
    (hr : 0 ≤ r) (ht : r ≤ 1) (hw : 3/10 ≤ a*r) :
    0 < margin false a r := by
  rcases le_total a (14/25) with ax | ax <;> rcases le_total r (1/2) with ry | ry
  · exact margin0_1 ha ax hr ry hw
  · exact margin0_2 ha ax ry ht
  · exact margin0_3 ax hb hr ry
  · exact margin0_4 ax hb ry ht hw

end Transpose.Robin.Large.Box
