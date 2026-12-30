module

public import Transpose.Scalar.Polynomials

@[expose] public section

/-! Closed rectangular checks for the probe location (second range). -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace Transpose.Robin.Large.Box

private theorem edge1_1 {a r : ℝ} (ha : 1/2 ≤ a) (hb : a ≤ 61/100)
    (hr : 0 ≤ r) (ht : r ≤ 1/2) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 61/100+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/2+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_2_1 {a r : ℝ} (ha : 1/2 ≤ a) (hb : a ≤ 111/200)
    (hr : 1/2 ≤ r) (ht : r ≤ 3/4) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 111/200+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 3/4+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_2_2 {a r : ℝ} (ha : 1/2 ≤ a) (_hb : a ≤ 111/200)
    (hr : 3/4 ≤ r) (_ht : r ≤ 1) (hw : a*r < 3/10) :
    0 < gap a r := by
  have hl := mul_le_mul ha hr (by norm_num) (by linarith)
  linarith

private theorem edge1_2_3_1 {a r : ℝ} (ha : 111/200 ≤ a) (hb : a ≤ 233/400)
    (hr : 1/2 ≤ r) (ht : r ≤ 5/8) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 233/400+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 5/8+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_2_3_2 {a r : ℝ} (ha : 111/200 ≤ a) (_hb : a ≤ 233/400)
    (hr : 5/8 ≤ r) (_ht : r ≤ 3/4) (hw : a*r < 3/10) :
    0 < gap a r := by
  have hl := mul_le_mul ha hr (by norm_num) (by linarith)
  linarith

private theorem edge1_2_3_3 {a r : ℝ} (ha : 233/400 ≤ a) (hb : a ≤ 61/100)
    (hr : 1/2 ≤ r) (ht : r ≤ 5/8) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 61/100+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 5/8+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_2_3_4 {a r : ℝ} (ha : 233/400 ≤ a) (_hb : a ≤ 61/100)
    (hr : 5/8 ≤ r) (_ht : r ≤ 3/4) (hw : a*r < 3/10) :
    0 < gap a r := by
  have hl := mul_le_mul ha hr (by norm_num) (by linarith)
  linarith

private theorem edge1_2_3 {a r : ℝ} (ha : 111/200 ≤ a) (hb : a ≤ 61/100)
    (hr : 1/2 ≤ r) (ht : r ≤ 3/4) (hw : a*r < 3/10) :
    0 < gap a r := by
  rcases le_total a (233/400) with ax | ax <;> rcases le_total r (5/8) with ry | ry
  · exact edge1_2_3_1 ha ax hr ry
  · exact edge1_2_3_2 ha ax ry ht hw
  · exact edge1_2_3_3 ax hb hr ry
  · exact edge1_2_3_4 ax hb ry ht hw

private theorem edge1_2_4 {a r : ℝ} (ha : 111/200 ≤ a) (_hb : a ≤ 61/100)
    (hr : 3/4 ≤ r) (_ht : r ≤ 1) (hw : a*r < 3/10) :
    0 < gap a r := by
  have hl := mul_le_mul ha hr (by norm_num) (by linarith)
  linarith

private theorem edge1_2 {a r : ℝ} (ha : 1/2 ≤ a) (hb : a ≤ 61/100)
    (hr : 1/2 ≤ r) (ht : r ≤ 1) (hw : a*r < 3/10) :
    0 < gap a r := by
  rcases le_total a (111/200) with ax | ax <;> rcases le_total r (3/4) with ry | ry
  · exact edge1_2_1 ha ax hr ry
  · exact edge1_2_2 ha ax ry ht hw
  · exact edge1_2_3 ax hb hr ry hw
  · exact edge1_2_4 ax hb ry ht hw

private theorem edge1_3_1 {a r : ℝ} (ha : 61/100 ≤ a) (hb : a ≤ 133/200)
    (hr : 0 ≤ r) (ht : r ≤ 1/4) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 133/200+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/4+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_3_2 {a r : ℝ} (ha : 61/100 ≤ a) (hb : a ≤ 133/200)
    (hr : 1/4 ≤ r) (ht : r ≤ 1/2) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 133/200+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/2+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_3_3 {a r : ℝ} (ha : 133/200 ≤ a) (hb : a ≤ 18/25)
    (hr : 0 ≤ r) (ht : r ≤ 1/4) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 18/25+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/4+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_3_4_1 {a r : ℝ} (ha : 133/200 ≤ a) (hb : a ≤ 277/400)
    (hr : 1/4 ≤ r) (ht : r ≤ 3/8) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 277/400+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 3/8+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_3_4_2 {a r : ℝ} (ha : 133/200 ≤ a) (hb : a ≤ 277/400)
    (hr : 3/8 ≤ r) (ht : r ≤ 1/2) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 277/400+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 1/2+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_3_4_3 {a r : ℝ} (ha : 277/400 ≤ a) (hb : a ≤ 18/25)
    (hr : 1/4 ≤ r) (ht : r ≤ 3/8) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 18/25+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 3/8+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_3_4_4_1 {a r : ℝ} (ha : 277/400 ≤ a) (hb : a ≤ 113/160)
    (hr : 3/8 ≤ r) (ht : r ≤ 7/16) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 113/160+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 7/16+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_3_4_4_2 {a r : ℝ} (ha : 277/400 ≤ a) (_hb : a ≤ 113/160)
    (hr : 7/16 ≤ r) (_ht : r ≤ 1/2) (hw : a*r < 3/10) :
    0 < gap a r := by
  have hl := mul_le_mul ha hr (by norm_num) (by linarith)
  linarith

private theorem edge1_3_4_4_3 {a r : ℝ} (ha : 113/160 ≤ a) (hb : a ≤ 18/25)
    (hr : 3/8 ≤ r) (ht : r ≤ 7/16) :
    0 < gap a r := by
  obtain ⟨x,hx,rfl⟩ := win ha (show a < 18/25+1/1000000 by linarith)
  obtain ⟨y,hy,rfl⟩ := win hr (show r < 7/16+1/1000000 by linarith)
  simp only [gap]
  field_simp
  ring_nf
  positivity

private theorem edge1_3_4_4_4 {a r : ℝ} (ha : 113/160 ≤ a) (_hb : a ≤ 18/25)
    (hr : 7/16 ≤ r) (_ht : r ≤ 1/2) (hw : a*r < 3/10) :
    0 < gap a r := by
  have hl := mul_le_mul ha hr (by norm_num) (by linarith)
  linarith

private theorem edge1_3_4_4 {a r : ℝ} (ha : 277/400 ≤ a) (hb : a ≤ 18/25)
    (hr : 3/8 ≤ r) (ht : r ≤ 1/2) (hw : a*r < 3/10) :
    0 < gap a r := by
  rcases le_total a (113/160) with ax | ax <;> rcases le_total r (7/16) with ry | ry
  · exact edge1_3_4_4_1 ha ax hr ry
  · exact edge1_3_4_4_2 ha ax ry ht hw
  · exact edge1_3_4_4_3 ax hb hr ry
  · exact edge1_3_4_4_4 ax hb ry ht hw

private theorem edge1_3_4 {a r : ℝ} (ha : 133/200 ≤ a) (hb : a ≤ 18/25)
    (hr : 1/4 ≤ r) (ht : r ≤ 1/2) (hw : a*r < 3/10) :
    0 < gap a r := by
  rcases le_total a (277/400) with ax | ax <;> rcases le_total r (3/8) with ry | ry
  · exact edge1_3_4_1 ha ax hr ry
  · exact edge1_3_4_2 ha ax ry ht
  · exact edge1_3_4_3 ax hb hr ry
  · exact edge1_3_4_4 ax hb ry ht hw

private theorem edge1_3 {a r : ℝ} (ha : 61/100 ≤ a) (hb : a ≤ 18/25)
    (hr : 0 ≤ r) (ht : r ≤ 1/2) (hw : a*r < 3/10) :
    0 < gap a r := by
  rcases le_total a (133/200) with ax | ax <;> rcases le_total r (1/4) with ry | ry
  · exact edge1_3_1 ha ax hr ry
  · exact edge1_3_2 ha ax ry ht
  · exact edge1_3_3 ax hb hr ry
  · exact edge1_3_4 ax hb ry ht hw

private theorem edge1_4 {a r : ℝ} (ha : 61/100 ≤ a) (_hb : a ≤ 18/25)
    (hr : 1/2 ≤ r) (_ht : r ≤ 1) (hw : a*r < 3/10) :
    0 < gap a r := by
  have hl := mul_le_mul ha hr (by norm_num) (by linarith)
  linarith

theorem edge1 {a r : ℝ} (ha : 1/2 ≤ a) (hb : a ≤ 18/25)
    (hr : 0 ≤ r) (ht : r ≤ 1) (hw : a*r < 3/10) :
    0 < gap a r := by
  rcases le_total a (61/100) with ax | ax <;> rcases le_total r (1/2) with ry | ry
  · exact edge1_1 ha ax hr ry
  · exact edge1_2 ha ax ry ht hw
  · exact edge1_3 ax hb hr ry hw
  · exact edge1_4 ax hb ry ht hw

end Transpose.Robin.Large.Box
