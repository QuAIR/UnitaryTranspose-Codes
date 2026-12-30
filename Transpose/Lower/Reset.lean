module

public import Transpose.Lower.Band
public import Transpose.Lower.Reset.SmoothEnd

@[expose] public section

/-! The reset endpoint is a rectangle. Its width is uniquely determined
before choosing a potential, so the bounded band may depend on that width. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Lower.Large
open Cells LowReset Real
variable {d q k : ℕ} (H : Large d)
include H

theorem reset_width (hq : (q:ℝ) ≤ scale d) (he : d*k+1 = d+q) :
    (k:ℝ)+1 ≤ 2*log d := by
  linarith only [k_le H.hd hq he,H.hl]

theorem reset_cube {h : Columns} (hq : (q:ℝ) ≤ scale d) (he : d*k+1 = d+q)
    (v : ∀ i, h i ≤ d) : ∀ i ≤ k, |LowReset.pos d k (margin d) h i| ≤ 2*log d := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from H.pos)
  have hl : 4 ≤ log d := by linarith only [H.hl]
  have hL : 1 ≤ margin d := by linarith only [H.margin_ge]
  exact fun i hi => pos_absolute hd' hl (k_le H.hd hq he) hL (v i) hi

theorem reset_cube_grow {h : Columns} {j : ℕ} (hq : (q:ℝ) ≤ scale d)
    (he : d*k+1 = d+q) (v : Valid d h) (hj : h j < d) :
    ∀ i ≤ k, |LowReset.pos d k (margin d) (grow h j) i| ≤ 2*log d :=
  H.reset_cube hq he (increment_height v hj)

theorem reset_step
    (S : CubeSmooth (4+1/log d) (2*log d)) (ha : S.A = 0) (hc : S.C = 128/(1/log d)^2)
    (hf : Feasible .reset d q) (hq : (q:ℝ) ≤ scale d)
    (hk : 1 ≤ k) (he : d*k+1 = d+q) :
    2*log d ≤ log (margin d + 1) + log (margin d) +
      (4 + 1 / log d)*((k:ℝ)+1) + 24 := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from H.pos)
  have hk' := k_le H.hd hq he
  have hl : 4 ≤ log d := by linarith only [H.hl]
  have hL : 1 ≤ margin d := by linarith only [H.margin_ge]
  have hb := H.budget S ha hc k
  obtain ⟨V,hv,hw⟩ := (Reset.comparison S hb d q).extend
  obtain ⟨m,_,hm,_,h⟩ := hv.reset H.hd hf
  have hmk : m = k := Nat.eq_of_mul_eq_mul_left H.pos (Nat.add_right_cancel (hm.trans he.symm))
  subst m
  rw [hw (seed d) (by simp [seed,show k ≠ 0 by omega]),hw (rect d k) (by simp [rect])] at h
  have hs : ∀ i, seed d i ≤ d := by intro i; unfold seed; split <;> omega
  have hr : ∀ i, rect d k i ≤ d := by intro i; unfold rect; split <;> omega
  have hi := (S.high (LowReset.pos d k (margin d) (seed d)) (Nat.zero_le k)
    (H.reset_cube hq he hs)).trans
    (pos_seed H.hd hk H.margin_pos)
  have ho := S.low (LowReset.pos d k (margin d) (rect d k)) (le_refl k)
    (H.reset_cube hq he hr)
  have h₁ := le_of_abs_le (total_charge hd' hl hk' hL hs)
  have h₂ := (abs_le.mp (total_charge hd' hl hk' hL hr)).1
  unfold Reset.value LowFree.eps at h
  linarith only [h,hi,ho,h₁,h₂,pos_rect H.hd k H.margin_pos]

/-- Reset bound, keeping the same feasible circuit and its query count. -/
theorem reset_of_comparison
    (S : CubeSmooth (4+1/log d) (2*log d)) (ha : S.A = 0) (hc : S.C = 128/(1/log d)^2)
    (hf : Feasible .reset d q) :
    (d:ℝ)*(1/2*log d - 2*log (log d) - 14) ≤ (q:ℝ) := by
  rcases le_or_gt (q:ℝ) (scale d) with hq|hq
  · obtain ⟨n,hn⟩ := reset_count H.hd hf
    let k := n+1
    have he : d*k+1 = d+q := by unfold k; rw [hn]; ring
    have he' : (d:ℝ)*k+1 = d+q := by exact_mod_cast he
    have hh := H.reset_step S ha hc hf hq (k := k) (by unfold k; omega) he
    have hu : 1/log d*((k:ℝ)+1) ≤ 2 := by
      rw [← mul_div_right_comm,div_le_iff₀ H.lp]
      linarith only [H.reset_width hq he]
    have hb : 1/2*log d-2*log (log d)-14 ≤ (k:ℝ)-1 := by
      linarith only [hh,H.log_successor,hu,H.log_margin]
    linarith only [he',mul_le_mul_of_nonneg_left hb H.real_pos.le]
  exact (mul_le_mul_of_nonneg_left
    (show 1/2*log d-2*log (log d)-14 ≤ log d by
      linarith only [H.lp,H.loglog]) H.real_pos.le).trans hq.le

end Transpose.Lower.Large
