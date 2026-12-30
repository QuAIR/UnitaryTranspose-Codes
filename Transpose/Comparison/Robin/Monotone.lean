module

public import Transpose.Comparison.Robin.CDF
public import Transpose.Comparison.Robin.Level

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Finset MeasureTheory
variable {I J : Type} [Fintype I] [Fintype J] {d : Hills I} {e : Hills J}

theorem bound_top (d : Hills I) (x : ℝ) : ∃ b : ℝ, x ≤ b ∧ ∀ i, d.top i ≤ b := by
  classical
  let S := insert x (univ.image d.top)
  refine ⟨S.max' (by simp [S]),le_max' _ _ (by simp [S]), fun i => le_max' _ _ ?_⟩
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))

theorem upper_le (h : d.h ≤ e.h) (x : ℝ) :
    d.upper x ≤ (∫ t in d.h x..e.h x, d.lane d.fit x t) + e.upper x := by
  obtain ⟨M,h1,hm⟩ := d.bound_top (e.h x)
  obtain ⟨N,h2,hn⟩ := e.bound_top M
  rw [←d.upper_val x N (((h x).trans h1).trans h2) (fun i => (hm i).trans h2),
      ←e.upper_val x N (h1.trans h2) hn,
      ←intervalIntegral.integral_add_adjacent_intervals
        (d.lane_int d.fit x (d.h x) (e.h x)) (d.lane_int d.fit x (e.h x) N)]
  apply add_le_add_right
  exact intervalIntegral.integral_mono_on (h1.trans h2) (d.lane_int d.fit x _ _)
    (e.lane_int e.fit x _ _) (fun _ ht => U_compare h ht.1)

theorem inner_le (h : d.h ≤ e.h) (x : ℝ) :
    (∫ t in d.h x..e.h x, d.lane d.fit x t) +
    (∫ t in -e.h x..-d.h x, e.rev.lane e.rev.fit (-x) t) ≤ e.h x - d.h x := by
  have ha := d.lane_int d.fit x (d.h x) (e.h x)
  have hb : IntervalIntegrable (fun t => e.rev.lane e.rev.fit (-x) (-t)) volume (d.h x) (e.h x) := by
    simpa only [zero_sub,neg_neg] using
      (e.rev.lane_int e.rev.fit (-x) (-d.h x) (-e.h x)).comp_sub_left 0
  have ht := intervalIntegral.integral_mono_on (h x) (ha.add hb)
    (intervalIntegrable_const (μ := volume) (c := (1:ℝ))) (by
      intro t hy
      exact le_sub_iff_add_le.mp (U_split h hy.1 hy.2 (by linarith : t-2 ≤ t) (by linarith)))
  rw [intervalIntegral.integral_add ha hb,intervalIntegral.integral_const,smul_eq_mul,mul_one,
    intervalIntegral.integral_comp_neg (e.rev.lane e.rev.fit (-x))] at ht
  exact ht

theorem H_mono (h : d.h ≤ e.h) (x : ℝ) : d.H x ≤ e.H x := by
  have hr : e.rev.h ≤ d.rev.h := fun z => neg_le_neg (h (-z))
  have h1 := upper_le hr (-x)
  rw [show d.rev.h (-x) = -d.h x by simp [rev],show e.rev.h (-x) = -e.h x by simp [rev]] at h1
  unfold H
  linarith only [h1,inner_le h x,upper_le h x]

theorem H_same (h : d.h = e.h) : d.H = e.H :=
  funext (fun x => le_antisymm (H_mono (le_of_eq h) x) (H_mono (le_of_eq h.symm) x))

end Transpose.Robin.Fit.Hills
