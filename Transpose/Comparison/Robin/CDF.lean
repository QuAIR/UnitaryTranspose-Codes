module

public import Transpose.Comparison.Robin.Order
public import Transpose.Comparison.Robin.Records

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Finset
variable {I J : Type} [Fintype I] [Fintype J] {d : Hills I} {e : Hills J}
variable {x t y : ℝ}

theorem U_bounds (hx : d.h x ≤ t) (hl : t-2 ≤ y) (hh : y ≤ t+2) :
    0 ≤ d.U x t y ∧ d.U x t y ≤ 1 := by
  unfold U
  cases he : d.latest x t with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some i =>
    have h1 := d.latest_bottom he hx
    have h2 := (d.latest_some.mp he).2.1
    have ho : d.lo i ≤ y := by unfold lo;linarith
    have hp : y ≤ d.hi i := by unfold hi;linarith
    exact ⟨d.solves.lower _ _ ho hp, d.solves.upper _ _ ho hp⟩

theorem U_compare (he : d.h ≤ e.h) (hx : e.h x ≤ t) :
    d.U x t t ≤ e.U x t t := by
  cases h : d.latest x t with
  | none =>
    rw [U,h,read_none]
    exact (U_bounds hx (by linarith : t-2 ≤ t) (by linarith)).1
  | some i =>
    obtain ⟨h1,h2,_⟩ := d.latest_some.mp h
    obtain ⟨j,hj,ha⟩ := latest_past h1 (h2.trans (he _)) hx
    rw [U,U,h,hj,read_some,read_some]
    exact ordered he ha (d.latest_bottom h ((he x).trans hx)) h2 (e.latest_bottom hj hx)
      (e.latest_some.mp hj).2.1 (by linarith) (by linarith)

theorem U_split (he : d.h ≤ e.h) (hx : d.h x ≤ t) (hx' : t ≤ e.h x)
    (hl : t-2 ≤ y) (hh : y ≤ t+2) :
    d.U x t y ≤ 1-e.rev.U (-x) (-t) (-y) := by
  have hv : e.rev.h (-x) ≤ -t := by change -e.h (- -x) ≤ -t;rw [neg_neg];exact neg_le_neg hx'
  cases h : d.latest x t with
  | none =>
    rw [U,h,read_none]
    exact sub_nonneg.mpr (U_bounds hv (by linarith : -t-2 ≤ -y) (by linarith)).2
  | some i =>
    cases g : e.rev.latest (-x) (-t) with
    | none =>
      rw [show e.rev.U (-x) (-t) (-y) = 0 from by rw [U,g,read_none],sub_zero]
      exact (U_bounds hx hl hh).2
    | some j =>
      obtain ⟨h1,h2,_⟩ := d.latest_some.mp h
      obtain ⟨g1,g2,_⟩ := e.rev.latest_some.mp g
      have g3 := e.rev.latest_bottom g hv
      change -e.b j < -x at g1
      rw [rev_top,neg_le_neg_iff] at g2
      rw [rev_bot,neg_le_neg_iff] at g3
      rw [U,U,h,g,read_some,read_some,fit_rev,at_mirror,neg_neg,sub_sub_cancel]
      exact ordered he (h1.trans (neg_lt_neg_iff.mp g1)) (d.latest_bottom h hx) h2 g2 g3 hl hh

def CDF (d : Hills I) (x t : ℝ) :=
  if d.h x ≤ t then d.U x t t else 1 - d.rev.U (-x) (-t) (-t)

theorem CDF_compare (he : d.h ≤ e.h) (x t : ℝ) :
    d.CDF x t ≤ e.CDF x t := by
  unfold CDF
  split_ifs with hd he' he'
  · exact U_compare he he'
  · exact U_split he hd (le_of_not_ge he') (by linarith) (by linarith)
  · exact False.elim (hd ((he _).trans he'))
  · apply sub_le_sub_left
    apply U_compare (show e.rev.h ≤ d.rev.h from fun r => neg_le_neg (he (-r)))
    change -d.h (- -x) ≤ -t
    rw [neg_neg]
    exact neg_le_neg (le_of_not_ge hd)
theorem γ_nonneg (d : Hills I) (i : I) : 0 ≤ d.γ i := by
  have h : 0 ≤ d.packet d.fit i (d.top i) := by
    unfold packet
    apply sub_nonneg.mpr
    cases he : d.prev i with
    | none =>
      rw [read_none]
      exact d.solves.lower i _ (by unfold lo;linarith [d.alt i]) (by unfold hi;linarith)
    | some j =>
      rw [read_some]
      have hh := d.latest_some.mp he
      have hk := d.latest_bottom he le_rfl
      exact ordered (d := d) (e := d) le_rfl (hh.1.trans (d.span i)) hk hh.2.1
        (d.alt i).le le_rfl (by linarith) (by linarith)
  rw [d.packet_value,hi] at h
  linarith

def Z (d : Hills I) (x : ℝ) := d.chain x (d.h x)
def w (d : Hills I) (x : ℝ) :=
  1 - d.U x (d.h x) (d.h x) - d.rev.U (-x) (-d.h x) (-d.h x)
def drift (d : Hills I) (x : ℝ) :=
  (∑ i ∈ d.Z x, d.γ i) - ∑ i ∈ d.rev.Z (-x), d.rev.γ i

theorem w_bound (d : Hills I) (x : ℝ) : 2 * |d.drift x| ≤ d.w x := by
  have e : d.rev.h (-x) = -d.h x := by simp [rev]
  have h1 := U_split (d := d) (e := d) (x := x) le_rfl le_rfl le_rfl
    (y := d.h x + 2) (by linarith) le_rfl
  have h2 := U_split (d := d) (e := d) (x := x) le_rfl le_rfl le_rfl
    (y := d.h x - 2) le_rfl (by linarith)
  unfold w drift Z
  rw [e]
  simp only [U_eq,mul_sub,mul_add,mul_neg,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ←Finset.sum_mul] at h1 h2 ⊢
  rw [←abs_of_pos (by norm_num : (0:ℝ) < 2),←abs_mul,abs_le]
  constructor <;> linarith only [h1,h2]
end Transpose.Robin.Fit.Hills
