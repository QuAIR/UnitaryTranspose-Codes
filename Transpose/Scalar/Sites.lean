module

public import Transpose.Scalar.LogEnclosure

@[expose] public section

/-! Rational outward roundings of the odd-power enclosures. The sample
points are the distinct midpoints and probe coordinates in the eleven rows. -/

set_option maxHeartbeats 1200000
namespace Transpose.Robin.Mid

theorem site_3_800 : (-22483/12500) ≤ F 0 (3/800) ∧ F 0 (3/800) ≤ (-8993/5000) := by
  have h := enclosed (3/800) (739/2333) 9 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_21_2000 : (-129393/100000) ≤ F 0 (21/2000) ∧ F 0 (21/2000) ≤ (-129389/100000) := by
  have h := enclosed (21/2000) (709/4667) 7 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_9_400 : (-23269/25000) ≤ F 0 (9/400) ∧ F 0 (9/400) ≤ (-5817/6250) := by
  have h := enclosed (9/400) (185/967) 6 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_1_25 : (-13381/20000) ≤ F 0 (1/25) ∧ F 0 (1/25) ≤ (-66901/100000) := by
  have h := enclosed (1/25) (1/7) 5 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_3_50 : (-49579/100000) ≤ F 0 (3/50) ∧ F 0 (3/50) ≤ (-1983/4000) := by
  have h := enclosed (3/50) (1/95) 4 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_9_50 : (-11819/100000) ≤ F 0 (9/50) ∧ F 0 (9/50) ≤ (-2363/20000) := by
  have h := enclosed (9/50) (31/113) 3 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_1_5 : (-9317/100000) ≤ F 0 (1/5) ∧ F 0 (1/5) ≤ (-9313/100000) := by
  have h := enclosed (1/5) (0/1) 2 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_1_4 : (-4933/100000) ≤ F 0 (1/4) ∧ F 0 (1/4) ≤ (-4929/100000) := by
  have h := enclosed (1/4) (1/7) 2 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_3_10 : (-2367/100000) ≤ F 0 (3/10) ∧ F 0 (3/10) ≤ (-2363/100000) := by
  have h := enclosed (3/10) (5/19) 2 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_7_20 : (-477/50000) ≤ F 0 (7/20) ∧ F 0 (7/20) ≤ (-19/2000) := by
  have h := enclosed (7/20) (1/27) 1 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_31_50 : (19/4000) ≤ F 0 (31/50) ∧ F 0 (31/50) ≤ (479/100000) := by
  have h := enclosed (31/50) (6/25) 0 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_16_25 : (383/50000) ≤ F 0 (16/25) ∧ F 0 (16/25) ≤ (77/10000) := by
  have h := enclosed (16/25) (7/25) 0 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_33_50 : (1163/100000) ≤ F 0 (33/50) ∧ F 0 (33/50) ≤ (1167/100000) := by
  have h := enclosed (33/50) (8/25) 0 0 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_17_25 : (1687/100000) ≤ F 0 (17/25) ∧ F 0 (17/25) ≤ (1691/100000) := by
  have h := enclosed (17/25) (1/33) 0 1 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_7_10 : (2363/100000) ≤ F 0 (7/10) ∧ F 0 (7/10) ≤ (2367/100000) := by
  have h := enclosed (7/10) (1/13) 0 1 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_18_25 : (3221/100000) ≤ F 0 (18/25) ∧ F 0 (18/25) ≤ (129/4000) := by
  have h := enclosed (18/25) (1/8) 0 1 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_37_50 : (537/12500) ≤ F 0 (37/50) ∧ F 0 (37/50) ≤ (43/1000) := by
  have h := enclosed (37/50) (11/63) 0 1 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_19_25 : (176/3125) ≤ F 0 (19/25) ∧ F 0 (19/25) ≤ (1409/25000) := by
  have h := enclosed (19/25) (7/31) 0 1 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_39_50 : (7281/100000) ≤ F 0 (39/50) ∧ F 0 (39/50) ≤ (1457/20000) := by
  have h := enclosed (39/50) (17/61) 0 1 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_4_5 : (9313/100000) ≤ F 0 (4/5) ∧ F 0 (4/5) ≤ (9317/100000) := by
  have h := enclosed (4/5) (0/1) 0 2 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_41_50 : (2363/20000) ≤ F 0 (41/50) ∧ F 0 (41/50) ≤ (11819/100000) := by
  have h := enclosed (41/50) (5/77) 0 2 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_17_20 : (2091/12500) ≤ F 0 (17/20) ∧ F 0 (17/20) ≤ (4183/25000) := by
  have h := enclosed (17/20) (5/29) 0 2 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_87_100 : (10523/50000) ≤ F 0 (87/100) ∧ F 0 (87/100) ≤ (421/2000) := by
  have h := enclosed (87/100) (35/139) 0 2 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

theorem site_23_25 : (7623/20000) ≤ F 0 (23/25) ∧ F 0 (23/25) ≤ (38119/100000) := by
  have h := enclosed (23/25) (7/39) 0 3 (by norm_num) (by norm_num) (by norm_num)
  rw [abs_le] at h
  norm_num [series, radius, Finset.sum_range_succ] at h
  constructor <;> linarith only [h.1,h.2]

end Transpose.Robin.Mid
