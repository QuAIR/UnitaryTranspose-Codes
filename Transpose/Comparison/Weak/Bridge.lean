module

public import Transpose.Comparison.Weak.BridgePlane
public import Transpose.Comparison.Weak.BridgeLip
public import Transpose.Comparison.Weak.BridgeNorm
public import Transpose.Comparison.Weak.BridgeValue
public import Transpose.Comparison.Robin.Pay

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

open Weak

theorem local_comparison (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) (ha : At H n r i j) :
    W n r i j ≤ √(speed (fun s => P n s i) j r * speed (fun s => P n s j) i r) := by
  obtain ⟨I,K,hI,hK,U,V,hu,hv,hw,hd,di,dj⟩ := ha
  rw [W_pay hd]
  exact Pay.square hi hj hij hu hv hw (pay_bound hi hij dj) (pay_bound hj hij.symm di)

theorem square (hs : Slices H) (r : Marks) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (hd : 0 < δ) :
    δ^2 * (W n r i j - 32*((n:ℝ)+1)*δ) ≤
      √(edge (fun s => P n s i) r i j δ * edge (fun s => P n s j) r j i δ) := by
  have hw : Lip n (32*((n:ℝ)+1)) (fun s => W n s i j) := fun _ _ _ he => W_lip hi hj he
  apply square_of_rates (P_nice hi) (P_nice hj) hw hd hij
  filter_upwards [hs hi hj hij r] with x hx
  filter_upwards [hx] with y hy
  exact local_comparison hi hj hij hy

/-- Exact coefficient four for the weak comparison. No smoothness is
assumed at ties or at exceptional mark configurations. -/
def weak (hs : Slices H) : WeakSmooth 4 where
  P := P
  W := W
  A := 1
  C := 32
  Cge := by norm_num
  low {n} r {i} _ := (P_bounds n r i).1
  high {n} r {i} _ := (P_bounds n r i).2
  mono {n} _ _ {i} hi he := P_order hi he
  lip {n} _ _ {i u} hi he := P_lip hi he
  swap {n} r {i j} hi hj := P_swap r hi hj
  unit {n} r {i j} _ _ := W_unit n r i j
  gap {n} r {i j} _ _ := W_gap n r i j
  regular {n} _ _ {i j u} hi hj he := by rw [pow_one];exact W_lip hi hj he
  square {n} r {i j δ} hi hj hij hd _ := by rw [pow_one];exact square hs r hi hj hij hd

end Transpose.Robin.Bridge
