module

public import Transpose.Paths.Eval.Functional

@[expose] public section

/-! Coefficient-free necessary conditions on a forward-only protocol.
All readouts have mass d; the terminal environment has mass one. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix

variable {d : ℕ}

abbrev Readout (T : Theory d) := Sq (T.ι × Fin d) →ₗ[ℝ] ℝ

structure Good (T : Theory d) (ρ : Readout T) : Prop where
  mass : ρ 1 = d
  pos : ∀ M, Compatible T (Fin d) M → 0 ≤ ρ (Mᴴ*M)

/-- The newly queried slot becomes an ambient factor; the former
logical slot becomes the new mark. -/
def Transfer (T : Theory d) (ρ : Readout T) (ρ' : Readout T.next) : Prop :=
  ∃ σ : Sq ((T.ι × Fin d) × Fin d) →ₗ[ℝ] ℝ,
    (∀ M, Compatible₂ T M → 0 ≤ σ (Mᴴ*M)) ∧
    (∀ P, σ (up (Fin d) P) = ρ P) ∧
    (∀ Q : Sq ((T.ι × Fin d) × Fin d), ρ' Q = σ (swap T.ι (Fin d) * Q * swap T.ι (Fin d)))

def Supported (T : Theory d) (ρ : Readout T) (a : ℝ) :=
  ∀ P, ρ (T.A * P) = a * ρ P

inductive Reach (d : ℕ) : ℕ → (T : Theory d) → Readout T → Prop where
  | initial {ρ : Readout (Theory.start d)} :
      Good (Theory.start d) ρ → Supported (Theory.start d) ρ (1-d) →
      Reach d 0 (Theory.start d) ρ
  | next {q : ℕ} {T : Theory d} {ρ : Readout T} {ρ' : Readout T.next} :
      Reach d q T ρ → Transfer T ρ ρ' → Good T.next ρ' → Reach d (q+1) T.next ρ'

def Free (T : Theory d) (ρ : Readout T) :=
  ∃ μ : Sq T.ι →ₗ[ℝ] ℝ, μ 1 = 1 ∧
    (∀ M, (∀ X, T.Sym X → X * M = M * X) → 0 ≤ μ (Mᴴ*M)) ∧
    ∀ P, Compatible T (Fin d) P → ρ P = μ (last P)

def Reset (T : Theory d) (ρ : Readout T) (q : ℕ) :=
  ∃ k : ℕ, d*k+1 = d+q ∧ Supported T ρ k

theorem Reach.good {q : ℕ} {T : Theory d} {ρ : Readout T} (h : Reach d q T ρ) :
    Good T ρ := by
  cases h with
  | initial h _ => exact h
  | next _ _ h => exact h

end Transpose.Paths.Eval
