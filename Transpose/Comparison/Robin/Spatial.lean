module

public import Transpose.Comparison.Robin.Move

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open MeasureTheory
variable {I : Type} [Fintype I] (d : Hills I) {x y t : ℝ}

omit [Fintype I] in
theorem rv (x : ℝ) : d.rev.h (-x) = -d.h x := by simp [rev]

theorem U_left (h : x ≤ y) (hx : d.h x ≤ t) (hy : d.h y ≤ t) :
    d.U x t t ≤ d.U y t t := by
  cases hx' : d.latest x t with
  | none =>
    rw [U,hx',read_none]
    exact (U_bounds hy (by linarith : t-2 ≤ t) (by linarith)).1
  | some i =>
    obtain ⟨hi,ht,_⟩ := d.latest_some.mp hx'
    obtain ⟨j,hj,ha⟩ := latest_past (hi.trans_le h) ht hy
    rw [U,U,hx',hj,read_some,read_some]
    exact ordered (d := d) (e := d) le_rfl ha (d.latest_bottom hx' hx) ht
      (d.latest_bottom hj hy) (d.latest_some.mp hj).2.1 (by linarith) (by linarith)

theorem U_out (h : x ≤ y) (hx : d.h x ≤ t) (hy : t ≤ d.h y) :
    d.U x t t ≤ 1-d.rev.U (-y) (-t) (-t) := by
  have hv : d.rev.h (-y) ≤ -t := by rw [rv];exact neg_le_neg hy
  cases hx' : d.latest x t with
  | none =>
    rw [U,hx',read_none]
    exact sub_nonneg.mpr (U_bounds hv (by linarith : -t-2 ≤ -t) (by linarith)).2
  | some i =>
    cases g : d.rev.latest (-y) (-t) with
    | none =>
      rw [show d.rev.U (-y) (-t) (-t) = 0 from by rw [U,g,read_none],sub_zero]
      exact (U_bounds hx (by linarith : t-2 ≤ t) (by linarith)).2
    | some j =>
      obtain ⟨h1,h2,_⟩ := d.latest_some.mp hx'
      obtain ⟨g1,g2,_⟩ := d.rev.latest_some.mp g
      have g3 := d.rev.latest_bottom g hv
      change -d.b j < -y at g1
      rw [rev_top,neg_le_neg_iff] at g2
      rw [rev_bot,neg_le_neg_iff] at g3
      rw [U,U,hx',g,read_some,read_some,fit_rev,at_mirror,neg_neg,sub_sub_cancel]
      exact ordered (d := d) (e := d) le_rfl ((h1.trans_le h).trans (neg_lt_neg_iff.mp g1))
        (d.latest_bottom hx' hx) h2 g2 g3 (by linarith) (by linarith)

theorem U_in (h : x < y) (hx : t ≤ d.h x) (hy : d.h y ≤ t) :
    1-d.rev.U (-x) (-t) (-t) ≤ d.U y t t := by
  have hv : d.rev.h (-x) ≤ -t := by rw [rv];exact neg_le_neg hx
  have hw : -t ≤ d.rev.h (-y) := by rw [rv];exact neg_le_neg hy
  obtain ⟨i,hi,_⟩ := latest_past h hx hy
  obtain ⟨j,hj,hxj⟩ := latest_past (neg_lt_neg h) hw hv
  obtain ⟨_,h1,h2⟩ := d.latest_some.mp hi
  have g2 := (d.rev.latest_some.mp hj).2.1
  have g3 := d.rev.latest_bottom hj hv
  change -y < -d.a j at hxj
  rw [rev_top,neg_le_neg_iff] at g2
  rw [rev_bot,neg_le_neg_iff] at g3
  rw [U,U,hi,hj,read_some,read_some,fit_rev,at_mirror,neg_neg,sub_sub_cancel]
  exact ordered (d := d) (e := d) le_rfl
    ((h2 j (neg_lt_neg_iff.mp hxj) g3).trans_lt (d.span i)) g2 g3
    (d.latest_bottom hi hy) h1 (by linarith) (by linarith)

theorem upper_spatial (h : x ≤ y) :
    d.upper x ≤ (∫ t in d.h x..d.h y, d.lane d.fit x t) + d.upper y ∨ d.h y < d.h x := by
  rcases le_or_gt (d.h x) (d.h y) with he|he
  · left
    obtain ⟨N,h1,hm⟩ := d.bound_top (d.h y)
    rw [←d.upper_val x N (he.trans h1) hm,←d.upper_val y N h1 hm,
      ←intervalIntegral.integral_add_adjacent_intervals
        (d.lane_int d.fit x (d.h x) (d.h y)) (d.lane_int d.fit x (d.h y) N)]
    apply add_le_add_right
    exact intervalIntegral.integral_mono_on h1 (d.lane_int d.fit x _ _)
      (d.lane_int d.fit y _ _) (fun _ ht => d.U_left h (he.trans ht.1) ht.1)
  · exact Or.inr he

theorem upper_down (h : x ≤ y) (he : d.h y ≤ d.h x) :
    d.upper x + (∫ t in d.h y..d.h x, d.lane d.fit y t) ≤ d.upper y := by
  obtain ⟨N,h1,hm⟩ := d.bound_top (d.h x)
  rw [←d.upper_val x N h1 hm,←d.upper_val y N (he.trans h1) hm,
    ←intervalIntegral.integral_add_adjacent_intervals
      (d.lane_int d.fit y (d.h y) (d.h x)) (d.lane_int d.fit y (d.h x) N),add_comm]
  apply add_le_add_right
  exact intervalIntegral.integral_mono_on h1 (d.lane_int d.fit x _ _)
    (d.lane_int d.fit y _ _) (fun _ ht => d.U_left h ht.1 (he.trans ht.1))

theorem lane_neg (x a b : ℝ) :
    IntervalIntegrable (fun t => d.lane d.fit x (-t)) volume a b := by
  simpa only [zero_sub,neg_neg] using (d.lane_int d.fit x (-a) (-b)).comp_sub_left 0

theorem H_increasing : Monotone d.H := by
  intro x y h
  rcases le_or_gt (d.h x) (d.h y) with e|e
  · have h1 := (d.upper_spatial h).resolve_right e.not_gt
    have h2 := (d.rev.upper_spatial (neg_le_neg h)).resolve_right
      (by rw [rv,rv]; linarith)
    rw [rv,rv] at h2
    have ha := d.lane_int d.fit x (d.h x) (d.h y)
    have hb := d.rev.lane_neg (-y) (d.h x) (d.h y)
    have ht := intervalIntegral.integral_mono_on e (ha.add hb)
      (intervalIntegrable_const (μ := volume) (c := (1:ℝ)))
      (fun _ hy => le_sub_iff_add_le.mp (d.U_out h hy.1 hy.2))
    rw [intervalIntegral.integral_add ha hb,intervalIntegral.integral_const,smul_eq_mul,mul_one,
      intervalIntegral.integral_comp_neg (d.rev.lane d.rev.fit (-y))] at ht
    unfold H
    linarith only [h1,h2,ht]
  · have sl : x < y := lt_of_le_of_ne h (by intro he;rw [he] at e;exact lt_irrefl _ e)
    have h1 := d.upper_down h e.le
    have h2 := d.rev.upper_down (neg_le_neg h) (by rw [rv,rv];linarith)
    rw [rv,rv] at h2
    have ha := d.lane_int d.fit y (d.h y) (d.h x)
    have hb := d.rev.lane_neg (-x) (d.h y) (d.h x)
    have ht := intervalIntegral.integral_mono_on e.le
      (intervalIntegrable_const (μ := volume) (c := (1:ℝ))) (ha.add hb)
      (fun _ hy => by
        change (1:ℝ) ≤ d.U y _ _ + d.rev.U (-x) _ _
        linarith only [d.U_in sl hy.2 hy.1])
    rw [intervalIntegral.integral_add ha hb,intervalIntegral.integral_const,smul_eq_mul,mul_one,
      intervalIntegral.integral_comp_neg (d.rev.lane d.rev.fit (-x))] at ht
    unfold H
    linarith only [h1,h2,ht]
end Transpose.Robin.Fit.Hills
