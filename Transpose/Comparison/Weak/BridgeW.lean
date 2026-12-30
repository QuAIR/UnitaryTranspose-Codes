module

public import Transpose.Comparison.Weak.BridgeP

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

open Weak

def wVal (n : ℕ) (r : Marks) (i j : ℕ) (z : ℝ) :=
  g (r i) (r j) z + Sig.T (r i) (r j) z / 4 * D n r z

def W (n : ℕ) (r : Marks) (i j : ℕ) := ∫ z, wVal n r i j z

theorem w_int (n : ℕ) (r : Marks) (i j : ℕ) : Integrable (wVal n r i j) :=
  (Pay.g_int (r i) (r j)).add (mul_D ((Pay.T_int (r i) (r j)).div_const 4) n r)

theorem w_decomp (n : ℕ) (r : Marks) (i j : ℕ) :
    W n r i j = (∫ z, g (r i) (r j) z) + ∫ z, Sig.T (r i) (r j) z / 4 * D n r z := by
  exact integral_add (Pay.g_int (r i) (r j)) (mul_D ((Pay.T_int (r i) (r j)).div_const 4) n r)

theorem W_gap (n : ℕ) (r : Marks) (i j : ℕ) :
    P n r j - P n r i = Weak.K (r j - r i) * W n r i j := by
  have he (z : ℝ) : q (r j) z * D n r z - q (r i) z * D n r z =
      Weak.K (r j-r i) * (Sig.T (r i) (r j) z / 4 * D n r z) := by
    rw [← sub_mul,q_gap,mul_assoc]
  rw [P,P,add_sub_add_comm,← integral_sub (mul_D (Pay.q_int _) _ _) (mul_D (Pay.q_int _) _ _),
    w_decomp,mul_add,g_normal,← integral_const_mul]
  simp only [he]

end Transpose.Robin.Bridge
