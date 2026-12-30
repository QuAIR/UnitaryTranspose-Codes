module

public import Transpose.Scalar.Interval
public import Transpose.Scalar.MidBase

@[expose] public section

/-! Closed rectangles for the three-point test. Only the first coordinate is
needed for the loss. The gain needs at most one midpoint split in the second
coordinate. Enlarging each upper endpoint by one ten-millionth covers the edges. -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
namespace Transpose.Robin.Mid

theorem arithmetic_0 {u s : ℝ} (ha : 3/2000 ≤ u) (hb : u ≤ 3/500)
    (hf : 0 ≤ s) (hg : s ≤ 2/25) :
    0 < A u * (gain (7/20) (37/50) (23/25) 17 (3/800) (-477/50000) (43/1000) (7623/20000) (-8993/5000) u - s + A u) + s^3*(1-s) ∧
      loss (7/20) (37/50) (23/25) 17 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 3/500+1/10000000 by linarith)
  constructor
  · rcases le_total s (1/25) with hs|hs
    · obtain ⟨z,hz,rfl⟩ := win hf (show s < 1/25+1/10000000 by linarith)
      unfold gain Xc Yc Zc A
      field_simp
      ring_nf
      positivity
    · obtain ⟨z,hz,rfl⟩ := win hs (show s < 2/25+1/10000000 by linarith)
      unfold gain Xc Yc Zc A
      field_simp
      ring_nf
      positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

theorem arithmetic_1 {u s : ℝ} (ha : 3/500 ≤ u) (hb : u ≤ 3/200)
    (hf : 0 ≤ s) (hg : s ≤ 13/100) :
    0 < A u * (gain (3/10) (18/25) (87/100) 15 (21/2000) (-2367/100000) (129/4000) (10523/50000) (-129389/100000) u - s + A u) + s^3*(1-s) ∧
      loss (3/10) (18/25) (87/100) 15 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 3/200+1/10000000 by linarith)
  constructor
  · rcases le_total s (13/200) with hs|hs
    · obtain ⟨z,hz,rfl⟩ := win hf (show s < 13/200+1/10000000 by linarith)
      unfold gain Xc Yc Zc A
      field_simp
      ring_nf
      positivity
    · obtain ⟨z,hz,rfl⟩ := win hs (show s < 13/100+1/10000000 by linarith)
      unfold gain Xc Yc Zc A
      field_simp
      ring_nf
      positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

theorem arithmetic_2 {u s : ℝ} (ha : 3/200 ≤ u) (hb : u ≤ 3/100)
    (hf : 0 ≤ s) (hg : s ≤ 3/20) :
    0 < A u * (gain (1/4) (7/10) (17/20) 15 (9/400) (-4933/100000) (2367/100000) (2091/12500) (-5817/6250) u - s + A u) + s^3*(1-s) ∧
      loss (1/4) (7/10) (17/20) 15 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 3/100+1/10000000 by linarith)
  constructor
  · rcases le_total s (3/40) with hs|hs
    · obtain ⟨z,hz,rfl⟩ := win hf (show s < 3/40+1/10000000 by linarith)
      unfold gain Xc Yc Zc A
      field_simp
      ring_nf
      positivity
    · obtain ⟨z,hz,rfl⟩ := win hs (show s < 3/20+1/10000000 by linarith)
      unfold gain Xc Yc Zc A
      field_simp
      ring_nf
      positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

theorem arithmetic_3 {u s : ℝ} (ha : 3/200 ≤ u) (hb : u ≤ 3/100)
    (hf : 3/20 ≤ s) (hg : s ≤ 9/50) :
    0 < A u * (gain (1/4) (17/25) (41/50) 16 (9/400) (-4933/100000) (1691/100000) (2363/20000) (-5817/6250) u - s + A u) + s^3*(1-s) ∧
      loss (1/4) (17/25) (41/50) 16 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 3/100+1/10000000 by linarith)
  constructor
  · obtain ⟨z,hz,rfl⟩ := win hf (show s < 9/50+1/10000000 by linarith)
    unfold gain Xc Yc Zc A
    field_simp
    ring_nf
    positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

theorem arithmetic_4 {u s : ℝ} (ha : 3/100 ≤ u) (hb : u ≤ 1/20)
    (hf : 0 ≤ s) (hg : s ≤ 9/50) :
    0 < A u * (gain (1/5) (17/25) (41/50) 20 (1/25) (-9317/100000) (1691/100000) (2363/20000) (-66901/100000) u - s + A u) + s^3*(1-s) ∧
      loss (1/5) (17/25) (41/50) 20 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 1/20+1/10000000 by linarith)
  constructor
  · rcases le_total s (9/100) with hs|hs
    · obtain ⟨z,hz,rfl⟩ := win hf (show s < 9/100+1/10000000 by linarith)
      unfold gain Xc Yc Zc A
      field_simp
      ring_nf
      positivity
    · obtain ⟨z,hz,rfl⟩ := win hs (show s < 9/50+1/10000000 by linarith)
      unfold gain Xc Yc Zc A
      field_simp
      ring_nf
      positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

theorem arithmetic_5 {u s : ℝ} (ha : 3/100 ≤ u) (hb : u ≤ 1/20)
    (hf : 9/50 ≤ s) (hg : s ≤ 11/50) :
    0 < A u * (gain (1/5) (16/25) (39/50) 23 (1/25) (-9317/100000) (77/10000) (7281/100000) (-66901/100000) u - s + A u) + s^3*(1-s) ∧
      loss (1/5) (16/25) (39/50) 23 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 1/20+1/10000000 by linarith)
  constructor
  · obtain ⟨z,hz,rfl⟩ := win hf (show s < 11/50+1/10000000 by linarith)
    unfold gain Xc Yc Zc A
    field_simp
    ring_nf
    positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

theorem arithmetic_6 {u s : ℝ} (ha : 1/20 ≤ u) (hb : u ≤ 7/100)
    (hf : 0 ≤ s) (hg : s ≤ 9/50) :
    0 < A u * (gain (9/50) (17/25) (41/50) 25 (3/50) (-11819/100000) (1691/100000) (2363/20000) (-1983/4000) u - s + A u) + s^3*(1-s) ∧
      loss (9/50) (17/25) (41/50) 25 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 7/100+1/10000000 by linarith)
  constructor
  · rcases le_total s (9/100) with hs|hs
    · obtain ⟨z,hz,rfl⟩ := win hf (show s < 9/100+1/10000000 by linarith)
      unfold gain Xc Yc Zc A
      field_simp
      ring_nf
      positivity
    · obtain ⟨z,hz,rfl⟩ := win hs (show s < 9/50+1/10000000 by linarith)
      unfold gain Xc Yc Zc A
      field_simp
      ring_nf
      positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

theorem arithmetic_7 {u s : ℝ} (ha : 1/20 ≤ u) (hb : u ≤ 7/100)
    (hf : 9/50 ≤ s) (hg : s ≤ 1/5) :
    0 < A u * (gain (9/50) (33/50) (4/5) 27 (3/50) (-11819/100000) (1167/100000) (9313/100000) (-1983/4000) u - s + A u) + s^3*(1-s) ∧
      loss (9/50) (33/50) (4/5) 27 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 7/100+1/10000000 by linarith)
  constructor
  · obtain ⟨z,hz,rfl⟩ := win hf (show s < 1/5+1/10000000 by linarith)
    unfold gain Xc Yc Zc A
    field_simp
    ring_nf
    positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

theorem arithmetic_8 {u s : ℝ} (ha : 1/20 ≤ u) (hb : u ≤ 7/100)
    (hf : 1/5 ≤ s) (hg : s ≤ 11/50) :
    0 < A u * (gain (9/50) (16/25) (39/50) 29 (3/50) (-11819/100000) (77/10000) (7281/100000) (-1983/4000) u - s + A u) + s^3*(1-s) ∧
      loss (9/50) (16/25) (39/50) 29 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 7/100+1/10000000 by linarith)
  constructor
  · obtain ⟨z,hz,rfl⟩ := win hf (show s < 11/50+1/10000000 by linarith)
    unfold gain Xc Yc Zc A
    field_simp
    ring_nf
    positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

theorem arithmetic_9 {u s : ℝ} (ha : 1/20 ≤ u) (hb : u ≤ 7/100)
    (hf : 11/50 ≤ s) (hg : s ≤ 6/25) :
    0 < A u * (gain (9/50) (31/50) (19/25) 31 (3/50) (-11819/100000) (479/100000) (176/3125) (-1983/4000) u - s + A u) + s^3*(1-s) ∧
      loss (9/50) (31/50) (19/25) 31 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 7/100+1/10000000 by linarith)
  constructor
  · obtain ⟨z,hz,rfl⟩ := win hf (show s < 6/25+1/10000000 by linarith)
    unfold gain Xc Yc Zc A
    field_simp
    ring_nf
    positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

theorem arithmetic_10 {u s : ℝ} (ha : 1/20 ≤ u) (hb : u ≤ 7/100)
    (hf : 6/25 ≤ s) (hg : s ≤ 13/50) :
    0 < A u * (gain (9/50) (31/50) (37/50) 31 (3/50) (-11819/100000) (479/100000) (537/12500) (-1983/4000) u - s + A u) + s^3*(1-s) ∧
      loss (9/50) (31/50) (37/50) 31 u < 1/4 := by
  obtain ⟨a,ha',rfl⟩ := win ha (show u < 7/100+1/10000000 by linarith)
  constructor
  · obtain ⟨z,hz,rfl⟩ := win hf (show s < 13/50+1/10000000 by linarith)
    unfold gain Xc Yc Zc A
    field_simp
    ring_nf
    positivity
  · unfold loss Xc Yc drift A
    rw [← sub_pos]
    field_simp
    ring_nf
    positivity

end Transpose.Robin.Mid
