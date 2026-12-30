module

public import Transpose.Comparison.Robin.PayTotal

@[expose] public section

/-! Unrestricted local comparison for the affine pressure interpolation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Transpose.Robin.Pay
open MeasureTheory Real Filter Set
open Transpose.Robin.Sig
open scoped Topology
variable {I K : Type} [Fintype I] [Fintype K]
variable {n i j : ℕ} {r : Marks} {a b x y z : ℝ}

variable {U : Family I} {V : Family K} {C D t W : ℝ}

theorem arithmetic (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (ht : Top U (h n r)) (hb : Bot V (h n r))
    (hw : ∀ᵐ z : ℝ, 2*|slope U V z| ≤ weight U V (h n r) z)
    (hc : Bound U V (h n r) (r i) (r j) C)
    (hd : Bound U V (h n r) (r j) (r i) D) (ht0 : 0 ≤ t) :
    2*t*gap U V (h n r) (r i) (r j) ≤ t^2*C+D := by
  obtain ⟨u,v,hu,hv,hB⟩ := witnesses hi hj hij ht hb
  have h1 := gap_int n r U V (r i) (r j)
  have h2 := bench_int (h_cont n r) (h_reg n r) hu hv (r i) (r j)
  have h3 := response_int (h_cont n r) hu hv (r i) (r j)
  have h4 := response_int (h_cont n r) hu hv (r j) (r i)
  have h5 := integral_mono_ae ((h1.add h2).const_mul (2*t)) ((h3.const_mul (t^2)).add h4)
    (hw.mono fun z hz => local_bound ht0 ht hb hu hv (excess_pos hi hj hij r z) hz)
  simp only [Pi.add_apply] at h5
  rw [integral_const_mul,integral_add h1 h2,integral_add (h3.const_mul (t^2)) h4,
    integral_const_mul] at h5
  unfold gap
  linarith only [h5,mul_nonneg ht0 hB,mul_le_mul_of_nonneg_left (hc u v hu hv) (sq_nonneg t),
    hd u v hu hv]

theorem sqrt_bound (h : ∀ t : ℝ, 0 ≤ t → 2*t*W ≤ t^2*C+D) :
    W ≤ Real.sqrt (C*D) := by
  by_cases hw : W ≤ 0
  · exact hw.trans (Real.sqrt_nonneg _)
  have hp : 0 < W := lt_of_not_ge hw
  have hd : 0 ≤ D := by linarith only [h 0 le_rfl]
  have hc : 0 < C := by
    by_contra! hneg
    have hh := h ((D+1)/(2*W)) (by positivity)
    have ht : 2*((D+1)/(2*W))*W = D+1 := by field_simp
    rw [ht] at hh
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((D+1)/(2*W))) hneg]
  have hh := h (W/C) (by positivity)
  field_simp at hh
  apply Real.le_sqrt_of_sq_le
  linarith only [hh]

theorem square (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (ht : Top U (h n r)) (hb : Bot V (h n r))
    (hw : ∀ᵐ z : ℝ, 2*|slope U V z| ≤ weight U V (h n r) z)
    (hc : Bound U V (h n r) (r i) (r j) C)
    (hd : Bound U V (h n r) (r j) (r i) D) :
    gap U V (h n r) (r i) (r j) ≤ Real.sqrt (C*D) :=
  sqrt_bound fun _ => arithmetic hi hj hij ht hb hw hc hd

end Transpose.Robin.Pay
