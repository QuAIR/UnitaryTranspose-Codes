module

public import Transpose.Comparison.Weak.BridgeData
public import Transpose.Comparison.Weak.BridgeP
public import Transpose.Comparison.Weak.BridgeRate

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

open Weak

variable {I K : Type} [Fintype I] [Fintype K] {U : Pay.Family I} {V : Pay.Family K}

def stepPay (n : ℕ) (r : Marks) (i j m : ℕ) (z : ℝ) :=
  q (r i) z * ((H n (shift r j (inc m)) z - H n r z) / inc m)

theorem step_nonneg (n : ℕ) (r : Marks) (i j m : ℕ) (z : ℝ) : 0 ≤ stepPay n r i j m z := by
  apply mul_nonneg (q_pos _ _).le
  refine div_nonneg (sub_nonneg.mpr (H_order ?_ _)) (inc_pos _).le
  intro k _
  simp only [shift,le_add_iff_nonneg_right]
  split <;> simp [(inc_pos m).le]

theorem step_eq (n : ℕ) (r : Marks) (i j m : ℕ) (z : ℝ) :
    stepPay n r i j m z =
      (q (r i) z * D n (shift r j (inc m)) z - q (r i) z * D n r z) / inc m := by
  rw [stepPay,D,D]
  ring

theorem step_int (n : ℕ) (r : Marks) (i j m : ℕ) :
    Integrable (stepPay n r i j m) := by
  apply (((mul_D (Pay.q_int (r i)) n (shift r j (inc m))).sub
    (mul_D (Pay.q_int (r i)) n r)).div_const (inc m)).congr
  exact Eventually.of_forall fun z => (step_eq n r i j m z).symm

theorem step_val (n : ℕ) (r : Marks) (hij : i ≠ j) (m : ℕ) :
    (∫ z, stepPay n r i j m z) = diff (fun r => P n r i) j m r := by
  rw [show stepPay n r i j m = _ from funext (step_eq n r i j m),integral_div,
    integral_sub (mul_D (Pay.q_int (r i)) _ _) (mul_D (Pay.q_int (r i)) _ _),diff,P,P,
    show shift r j (inc m) i = r i by simp [shift,hij]]
  ring

theorem pay_bound (hi : i ≤ n) (hij : i ≠ j) (hd : Dini H n r j U V) :
    Pay.Bound U V (h n r) (r i) (r j) (speed (fun s => P n s i) j r) := by
  intro u v hu hv
  have hl : ∀ᵐ z : ℝ, LowerSeq (q (r i) z * Pay.response U V (h n r) (r j) u v z)
      (fun m => stepPay n r i j m z) := by
    filter_upwards [hd u v hu hv] with z hz
    intro c hc
    have hp := q_pos (r i) z
    have ht := inc_lim.eventually (hz (c/q (r i) z)
      ((div_lt_iff₀' hp).mpr hc))
    exact ht.mono fun m hm => (div_le_iff₀' hp).mp hm
  have he := fatou (Pay.response_int (h_cont n r) hu hv (r i) (r j))
    (step_int n r i j) (step_nonneg n r i j) hl
  simp only [step_val n r hij] at he
  exact he.liminf (fun m => (diff_bounds (P_nice hi) r j m).1)
    (fun m => (diff_bounds (P_nice hi) r j m).2)

end Transpose.Robin.Bridge
