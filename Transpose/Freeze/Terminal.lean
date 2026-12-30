module

public import Transpose.Freeze.Boundary
public import Transpose.Freeze.Asymptotic

@[expose] public section

/-! The N+1 full columns do not change conditional mark weights. At the
last parent, all weights are exactly those of the free endpoint. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze
open Cells Compiler Finset
variable {d m n k : ℕ}

namespace Weyl

theorem weights_full {x : Profile} {i : ℕ}
    (hi : i < n) (hx : x i < (d:ℝ)+n) (hn : x n = (d:ℝ)+n) :
    weights d x (n+1) i = weights d x n i := by
  have h0 := sub_ne_zero.mpr hx.ne
  rw [weights, weights, coeff_old _ hi, factor, hn, Nat.cast_succ,
    show (d:ℝ)+((n:ℝ)+1)-1-x i = -(x i-((d:ℝ)+n)) by ring,
    show (d:ℝ)+n-1-x i = -(x i-((d:ℝ)+n)+1) by ring]
  generalize x i - ((d:ℝ)+n) = u at *
  change _ ≠ 0 at h0
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination -((u+1) * (d*(x i+1))⁻¹ * coeff x n i) * mul_inv_cancel₀ h0

theorem weights_more {x : Profile} {i : ℕ}
    (hi : i < n) (hx : x i < (d:ℝ)+n)
    (hn : ∀ j < k, x (n+j) = (d:ℝ)+(n+j)) :
    weights d x (n+k) i = weights d x n i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, weights_full (d := d) (show i < n+k by omega)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) (by push_cast; exact hn k (by omega))]
    exact ih fun j hj => hn j (by omega)

theorem weights_congr {x y : Profile} {i : ℕ} (d : ℕ) (hi : i < n)
    (he : ∀ j < n, x j = y j) :
    weights d x n i = weights d y n i := by
  have hc : coeff x n i = coeff y n i := by
    apply prod_congr rfl
    intro j hj
    rw [he i hi, he j (mem_range.mp hj)]
  rw [weights, weights, hc, he i hi]

end Weyl

namespace History
open Weyl
variable (P : History d m) (N : ℕ)

theorem reverse_short (i t : ℕ) {j : ℕ} (hj : j < P.n+2) :
    reverseHeights (P.columns N i t) (P.front N+1) j = P.shape i t j := by
  rw [reverseHeights]
  match j with
  | 0 => rw [Nat.sub_zero,back_val]; rfl
  | 1 => rw [Nat.add_sub_cancel,front_val]; rfl
  | a+2 =>
    rw [show P.front N+1-(a+2) = P.slot N a by unfold slot; omega,
      slot_val _ _ (by omega)]
    rfl

theorem prob_short {i t : ℕ} (hd : m < d) (hi : i ≤ m) (ht : t ≤ i)
    {j : ℕ} (hj : j < P.n+2) :
    prob d (P.columns N i t) (P.front N+1) (P.front N+1-j) =
      weights d (coord (P.shape i t)) (P.n+2) j := by
  let H := reverseHeights (P.columns N i t) (P.front N+1)
  have hu : j ≤ P.front N+1 := by unfold front; omega
  rw [prob_rev (P.columns_mono N hd hi ht) d (Nat.sub_le _ _), Nat.sub_sub_self hu]
  change weights d (coord H) (P.front N+1+1) j = _
  have hx : coord H j < (d:ℝ)+(P.n+2 : ℕ) := by
    have ha : (H j:ℝ) ≤ d := by
      exact_mod_cast P.columns_le N hd hi ht (P.front N+1-j)
    exact add_lt_add_of_le_of_lt ha (by exact_mod_cast hj)
  have hn (l : ℕ) (hl : l < N+1) : coord H (P.n+2+l) = (d:ℝ)+((P.n+2:ℕ)+l) := by
    rw [coord]
    have he : H (P.n+2+l) = d := P.full N (by unfold front; omega) _ _
    rw [he,Nat.cast_add]
  rw [show P.front N+1+1 = P.n+2+(N+1) by unfold front; omega,
    weights_more hj hx hn]
  apply weights_congr _ hj
  intro l hl
  unfold H
  rw [coord,coord,P.reverse_short N i t hl]

end History
end Transpose.Freeze
