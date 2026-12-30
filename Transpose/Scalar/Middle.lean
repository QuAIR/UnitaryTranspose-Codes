module

public import Transpose.Scalar.Windows
public import Transpose.Scalar.Sites

@[expose] public section

/-! Midpoint-sigmoid range 3/2000 ≤ u ≤ 7/100. The eleven rectangles below
use the three-point depth estimate with rational test locations. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin
open Mid
variable {I : Finset ℕ} {v : ℕ → ℝ} {δ u s : ℝ}

private theorem A_le {b : ℝ} (hl : u ≤ b) (hb : b ≤ 1/2) : A u ≤ A b := by
  unfold A
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 1-b-u by linarith)]

private theorem gain_of_sign {g : ℝ} (ha : 0 < A u)
    (h : 0 < A u * (g - s + A u) + s^3*(1-s)) : T u s ≤ g := by
  rw [T,div_le_iff₀ ha]
  unfold A at *
  linarith only [h]

private theorem region_0 (H : Data I v δ u s)
    (ha : (3/2000) ≤ u) (hb : u ≤ (3/500))
    (hg : s ≤ (2/25)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_0 ha hb (H.hu.trans H.hus).le hg
  exact covered H (by linarith) (x := (7/20)) (y := (37/50)) (z := (23/25))
    (r := 17) (m := (3/800)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_7_20.1 site_37_50.2 site_23_25.1 site_3_800.2 (gain_of_sign au gp) lp.le

private theorem region_1 (H : Data I v δ u s)
    (ha : (3/500) ≤ u) (hb : u ≤ (3/200))
    (hg : s ≤ (13/100)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_1 ha hb (H.hu.trans H.hus).le hg
  exact covered H (by linarith) (x := (3/10)) (y := (18/25)) (z := (87/100))
    (r := 15) (m := (21/2000)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_3_10.1 site_18_25.2 site_87_100.1 site_21_2000.2 (gain_of_sign au gp) lp.le

private theorem region_2 (H : Data I v δ u s)
    (ha : (3/200) ≤ u) (hb : u ≤ (3/100))
    (hg : s ≤ (3/20)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_2 ha hb (H.hu.trans H.hus).le hg
  exact covered H (by linarith) (x := (1/4)) (y := (7/10)) (z := (17/20))
    (r := 15) (m := (9/400)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_1_4.1 site_7_10.2 site_17_20.1 site_9_400.2 (gain_of_sign au gp) lp.le

private theorem region_3 (H : Data I v δ u s)
    (ha : (3/200) ≤ u) (hb : u ≤ (3/100))
    (hf : (3/20) ≤ s) (hg : s ≤ (9/50)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_3 ha hb hf hg
  exact covered H (by linarith) (x := (1/4)) (y := (17/25)) (z := (41/50))
    (r := 16) (m := (9/400)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_1_4.1 site_17_25.2 site_41_50.1 site_9_400.2 (gain_of_sign au gp) lp.le

private theorem region_4 (H : Data I v δ u s)
    (ha : (3/100) ≤ u) (hb : u ≤ (1/20))
    (hg : s ≤ (9/50)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_4 ha hb (H.hu.trans H.hus).le hg
  exact covered H (by linarith) (x := (1/5)) (y := (17/25)) (z := (41/50))
    (r := 20) (m := (1/25)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_1_5.1 site_17_25.2 site_41_50.1 site_1_25.2 (gain_of_sign au gp) lp.le

private theorem region_5 (H : Data I v δ u s)
    (ha : (3/100) ≤ u) (hb : u ≤ (1/20))
    (hf : (9/50) ≤ s) (hg : s ≤ (11/50)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_5 ha hb hf hg
  exact covered H (by linarith) (x := (1/5)) (y := (16/25)) (z := (39/50))
    (r := 23) (m := (1/25)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_1_5.1 site_16_25.2 site_39_50.1 site_1_25.2 (gain_of_sign au gp) lp.le

private theorem region_6 (H : Data I v δ u s)
    (ha : (1/20) ≤ u) (hb : u ≤ (7/100))
    (hg : s ≤ (9/50)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_6 ha hb (H.hu.trans H.hus).le hg
  exact covered H (by linarith) (x := (9/50)) (y := (17/25)) (z := (41/50))
    (r := 25) (m := (3/50)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_9_50.1 site_17_25.2 site_41_50.1 site_3_50.2 (gain_of_sign au gp) lp.le

private theorem region_7 (H : Data I v δ u s)
    (ha : (1/20) ≤ u) (hb : u ≤ (7/100))
    (hf : (9/50) ≤ s) (hg : s ≤ (1/5)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_7 ha hb hf hg
  exact covered H (by linarith) (x := (9/50)) (y := (33/50)) (z := (4/5))
    (r := 27) (m := (3/50)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_9_50.1 site_33_50.2 site_4_5.1 site_3_50.2 (gain_of_sign au gp) lp.le

private theorem region_8 (H : Data I v δ u s)
    (ha : (1/20) ≤ u) (hb : u ≤ (7/100))
    (hf : (1/5) ≤ s) (hg : s ≤ (11/50)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_8 ha hb hf hg
  exact covered H (by linarith) (x := (9/50)) (y := (16/25)) (z := (39/50))
    (r := 29) (m := (3/50)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_9_50.1 site_16_25.2 site_39_50.1 site_3_50.2 (gain_of_sign au gp) lp.le

private theorem region_9 (H : Data I v δ u s)
    (ha : (1/20) ≤ u) (hb : u ≤ (7/100))
    (hf : (11/50) ≤ s) (hg : s ≤ (6/25)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_9 ha hb hf hg
  exact covered H (by linarith) (x := (9/50)) (y := (31/50)) (z := (19/25))
    (r := 31) (m := (3/50)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_9_50.1 site_31_50.2 site_19_25.1 site_3_50.2 (gain_of_sign au gp) lp.le

private theorem region_10 (H : Data I v δ u s)
    (ha : (1/20) ≤ u) (hb : u ≤ (7/100))
    (hf : (6/25) ≤ s) (hg : s ≤ (13/50)) :
    Pays I v δ u s := by
  have au := apos H.hu (by linarith)
  obtain ⟨gp,lp⟩ := arithmetic_10 ha hb hf hg
  exact covered H (by linarith) (x := (9/50)) (y := (31/50)) (z := (37/50))
    (r := 31) (m := (3/50)) (by linarith) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by linarith)
    site_9_50.1 site_31_50.2 site_37_50.1 site_3_50.2 (gain_of_sign au gp) lp.le


theorem middle (H : Data I v δ u s) (l : 3/2000 ≤ u) (r : u ≤ 7/100) :
    Pays I v δ u s := by
  have ht := H.hs
  unfold A at ht
  rcases le_total u (3/500) with a|a
  · exact region_0 H l a (by nlinarith)
  rcases le_total u (3/200) with b|b
  · exact region_1 H a b (by nlinarith)
  rcases le_total u (3/100) with c|c
  · rcases le_total s (3/20) with f|f
    · exact region_2 H b c f
    · exact region_3 H b c f (by nlinarith)
  rcases le_total u (1/20) with d|d
  · have h := A_le d (by norm_num)
    unfold A at h
    rcases le_total s (9/50) with f|f
    · exact region_4 H c d f
    · exact region_5 H c d f (by nlinarith)
  rcases le_total s (9/50) with f|f
  · exact region_6 H d r f
  rcases le_total s (1/5) with g|g
  · exact region_7 H d r f g
  rcases le_total s (11/50) with h|h
  · exact region_8 H d r g h
  rcases le_total s (6/25) with i|i
  · exact region_9 H d r h i
  have h₁ := A_le r (by norm_num)
  unfold A at h₁
  exact region_10 H d r i (by nlinarith)

end Transpose.Robin
