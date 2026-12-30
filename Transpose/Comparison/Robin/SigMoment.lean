module

public import Transpose.Comparison.Robin.SigDeriv
public import Transpose.Comparison.Robin.SigPressure

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig
open Finset

def spectators (n i j : ℕ) := ((Finset.range (n+1)).erase i).erase j
def values (r : Marks) (x : ℝ) (k : ℕ) := p (r k) x

variable {n i j : ℕ} {r : Marks} {x y : ℝ}

theorem split (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (f : ℕ → ℝ) :
    ∑ k ∈ range (n+1), f k =
      (∑ k ∈ spectators n i j, f k) + f i + f j := by
  have h1 := sum_erase_add _ f (mem_range.mpr (Nat.lt_succ_of_le hi))
  have h2 := sum_erase_add _ f (mem_erase.mpr
    ⟨hij.symm,mem_range.mpr (Nat.lt_succ_of_le hj)⟩)
  unfold spectators
  linarith only [h1,h2]

theorem mass_total (hx : IsLocalMax (h n r) x) :
    ∑ k ∈ range (n+1), A (p (r k) x) = 1/2 := by
  have hs := slope_zero hx
  simp only [slope,q,← sum_div] at hs
  unfold A
  linarith only [hs]

theorem moment_total (hx : IsLocalMax (h n r) x) :
    ∑ k ∈ range (n+1), A (p (r k) x)*p (r k) x ≤ 1/4 := by
  have hs := curve_nonpos hx
  have he : ∀ k, q (r k) x * (1 - 2*p (r k) x) =
      A (p (r k) x)/2 - A (p (r k) x)*p (r k) x := by
    intro k;unfold q A;ring
  simp only [curve,he,sum_sub_distrib,← sum_div,mass_total hx] at hs
  linarith only [hs]

variable (a b z : ℝ)
theorem variance : (p a z - p b z)^2/4 =
    eps a b * (2+eps a b) * A (p (mid a b) z)^2 / B (eps a b) (p (mid a b) z)^2 := by
  have he := eps_nonneg a b
  have hz := Mean.Bpos he (p_pos (mid a b) z) (p_lt _ _)
  rw [p_spread,axis,Mean.R,Mean.ρ]
  field_simp

theorem mass_pair :
    1/2 - (A (p a z)+A (p b z)) = P (eps a b) (p (mid a b) z) := by
  have he := eps_nonneg a b
  have hz := Mean.Bpos he (p_pos (mid a b) z) (p_lt _ _)
  have ha : A (p a z)+A (p b z) =
      2*axis a b z - 4*((p a z - p b z)^2/4) := by
    rw [axis_pair];unfold A;ring
  rw [ha,variance,axis,Mean.R,P]
  field_simp
  unfold B
  ring

theorem moment_pair :
    1/4 - (A (p a z) * p a z + A (p b z) * p b z) =
      Q (eps a b) (p (mid a b) z) := by
  rw [Q,← p_mean,← variance]
  unfold A
  ring

theorem mass (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (hx : IsLocalMax (h n r) x) :
    ∑ k ∈ spectators n i j, W (values r x) k =
      P (eps (r i) (r j)) (p (mid (r i) (r j)) x) := by
  have ht := mass_total hx
  rw [split hi hj hij] at ht
  rw [← mass_pair]
  unfold W values
  linarith only [ht]

theorem moment (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (hx : IsLocalMax (h n r) x) :
    ∑ k ∈ spectators n i j, W (values r x) k * values r x k ≤
      Q (eps (r i) (r j)) (p (mid (r i) (r j)) x) := by
  have ht := moment_total hx
  rw [split hi hj hij] at ht
  rw [← moment_pair]
  unfold W values
  linarith only [ht]

end Transpose.Robin.Sig
