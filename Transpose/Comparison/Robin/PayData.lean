module

public import Transpose.Comparison.Robin.Sig

@[expose] public section

/-! Finite contributions to the directional response of the fitted pressure.
All intervals are open. Endpoint choices lie in their closures. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Transpose.Robin.Pay
open MeasureTheory Real Filter Set
open Transpose.Robin.Sig
open scoped Topology
variable {I K : Type} [Fintype I] [Fintype K]
variable {n i j : ℕ} {r : Marks} {a b x y u z : ℝ}

structure Family (I : Type) where
  x : I → ℝ
  y : I → ℝ
  γ : I → ℝ

variable (U : Family I) (V : Family K) (H : ℝ → ℝ)

structure Top : Prop where
  span : ∀ k, U.x k < U.y k
  pos : ∀ k, 0 ≤ U.γ k
  tie : ∀ k, H (U.x k) = H (U.y k)
  dom : ∀ k, ∀ t ∈ Icc (U.x k) (U.y k), H t ≤ H (U.x k)
  loc : ∀ k, IsLocalMax H (U.x k)

structure Bot : Prop where
  span : ∀ k, V.x k < V.y k
  pos : ∀ k, 0 ≤ V.γ k
  tie : ∀ k, H (V.x k) = H (V.y k)
  dom : ∀ k, ∀ t ∈ Icc (V.x k) (V.y k), H (V.y k) ≤ H t
  loc : ∀ k, IsLocalMin H (V.y k)

def window (x y z : ℝ) : ℝ := if z ∈ Ioo x y then 1 else 0
def coef (k : I) (z : ℝ) := U.γ k * window (U.x k) (U.y k) z
def weight (z : ℝ) :=
  1 - ∑ k, coef U k z * (2+H (U.x k)-H z)
    - ∑ k, coef V k z * (2+H z-H (V.y k))
def slope (z : ℝ) := (∑ k, coef U k z) - ∑ k, coef V k z
def Choice (u : I → ℝ) : Prop := ∀ k, u k ∈ Icc (U.x k) (U.y k)

def topFactor (u : I → ℝ) (k : I) (z : ℝ) :=
  coef U k z * (2 + if z < u k then (H (U.x k)-H (u k))/2 else 0)
def botFactor (v : K → ℝ) (k : K) (z : ℝ) :=
  coef V k z * (2 + if v k < z then (H (v k)-H (V.y k))/2 else 0)

def response (b : ℝ) (u : I → ℝ) (v : K → ℝ) (z : ℝ) :=
  4*q b z * weight U V H z +
  4*(∑ k, q b (U.x k)*topFactor U H u k z) +
  4*(∑ k, q b (V.y k)*botFactor V H v k z)

def Bound (a b C : ℝ) : Prop :=
  ∀ (u : I → ℝ) (v : K → ℝ), Choice U u → Choice V v →
    (∫ z : ℝ, q a z * response U V H b u v z) ≤ C

def gap (a b : ℝ) := ∫ z : ℝ, g a b z * weight U V H z * deriv H z

end Transpose.Robin.Pay
