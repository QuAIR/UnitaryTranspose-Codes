module

public import Transpose.Comparison.Robin.Band
public import Transpose.Comparison.Robin.Barrier

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open MeasureTheory
variable {I : Type} [Fintype I] (d : Hills I)

theorem front_int (m M a b : ℝ) :
    IntervalIntegrable (atL (front m M)) volume a b := by
  apply Continuous.intervalIntegrable
  unfold atL
  fun_prop

theorem front_total (m M : ℝ) (h : m ≤ M) :
    (∫ t in m..M, atL (front m M) t) = (M-m)/2 := by
  have hp : 0 < M-m+4 := by linarith
  have he : atL (front m M) = fun t => (1:ℝ) - (M+2-t)/(M-m+4) := by
    funext t
    rw [front_eval]
    field_simp;ring
  have hi : IntervalIntegrable (fun t => (M+2-t)/(M-m+4)) volume m M := by
    apply Continuous.intervalIntegrable;fun_prop
  rw [he,intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_const,
    smul_eq_mul,mul_one,intervalIntegral.integral_div,phi_val,Φ]
  field_simp;ring

variable {x v : ℝ} {i : I}

theorem front_left (ha : d.a i < x) (hx : x < v)
    (hv : d.h v ≤ d.top i) (hd : ∀ k, d.Region i v k → d.top k ≤ d.top i)
    {r : ℝ} (hr : d.h x ≤ r) (hu : r ≤ d.top i) :
    (∫ t in r..d.top i, atL (front (d.h v) (d.top i)) t) ≤ d.band x (d.impulse i) := by
  apply le_trans _ (d.band_floor x _ (d.impulse_pos i) hr hu)
  apply intervalIntegral.integral_mono_on hu (front_int ..) (d.lane_int _ _ _ _)
  intro t ht
  have h1 := hr.trans ht.1
  obtain ⟨k,hk,_⟩ := latest_past ha (show t ≤ d.h (d.a i) from ht.2) h1
  obtain ⟨h2,h3,h4⟩ := d.latest_some.mp hk
  rw [lane,hk,read_some]
  exact d.barrier i v hv hd k ⟨h4 i ha ht.2,h2.trans hx⟩ t
    (by unfold lo;linarith [d.latest_bottom hk h1]) (by unfold Hills.hi;linarith)

theorem front_right (ha : d.a i < x) (hx : x < v)
    (hv : d.h v ≤ d.top i) (hd : ∀ k, d.Region i v k → d.top k ≤ d.top i)
    (hr : d.h v ≤ d.h x) :
    (∫ t in d.h v..d.h x, atL (front (d.h v) (d.top i)) t) ≤
      d.rev.band (-x) (flip (d.impulse i)) := by
  have hp := d.positive_flip _ (d.impulse_pos i)
  have h1 := d.rev.band_floor (-x) _ hp (d.rv x).le (neg_le_neg hr)
  rw [←intervalIntegral.integral_comp_neg] at h1
  have hi := (d.rev.lane_int (flip (d.impulse i)) (-x) (-d.h v) (-d.h x)).comp_sub_left 0
  simp only [zero_sub,neg_neg] at hi
  apply le_trans _ h1
  apply intervalIntegral.integral_mono_on hr (front_int ..) hi
  intro t ht
  have h2 : d.rev.h (-x) ≤ -t := by rw [rv];exact neg_le_neg ht.2
  have h3 : -t ≤ d.rev.h (-v) := by rw [rv];exact neg_le_neg ht.1
  obtain ⟨k,hk,hkv⟩ := latest_past (neg_lt_neg hx) h3 h2
  obtain ⟨h4,h5,_⟩ := d.rev.latest_some.mp hk
  have h6 := d.rev.latest_bottom hk h2
  rw [rev_top,neg_le_neg_iff] at h5
  rw [rev_bot,neg_le_neg_iff] at h6
  change -d.b k < -x at h4
  have h7 : d.a i ≤ d.a k := le_of_not_gt (fun he =>
    (d.separate he).not_ge (ha.trans (neg_lt_neg_iff.mp h4)).le)
  rw [lane,hk,read_some,at_flip,neg_neg]
  exact d.barrier i v hv hd k ⟨h7,neg_lt_neg_iff.mp hkv⟩ t
    (by unfold lo;linarith) (by unfold Hills.hi;linarith)

theorem gain_bound (ha : d.a i < x) (hx : x < v) (hz : d.h x ≤ d.top i)
    (hv : d.h v ≤ d.top i) (hd : ∀ k, d.Region i v k → d.top k ≤ d.top i) :
    (d.top i - d.h v)/2 ≤ d.gain x (d.impulse i) := by
  rw [gain_def,←front_total _ _ hv]
  rcases le_total (d.h v) (d.h x) with h|h
  · rw [←intervalIntegral.integral_add_adjacent_intervals
      (front_int _ _ _ (d.h x)) (front_int ..),add_comm]
    exact add_le_add (d.front_left ha hx hv hd le_rfl hz) (d.front_right ha hx hv hd h)
  · exact le_add_of_le_of_nonneg (d.front_left ha hx hv hd h hv)
      (d.rev.band_nonneg _ _ (d.positive_flip _ (d.impulse_pos i)))

end Transpose.Robin.Fit.Hills
