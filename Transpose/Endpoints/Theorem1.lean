module

public import Transpose.Endpoints.Admissible
public import Transpose.Endpoints.Limits

@[expose] public section

/-! Theorem 1, with the same two functions in the finite statements,
the special-unitary statements, the two asymptotics and their ratio. -/

noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
open Filter Real
open scoped Topology

theorem minima {d : ℕ} (hd : 2 ≤ d) :
    IsLeast (clean d) (queries .reset d) ∧ IsLeast (channel d) (queries .free d) := by
  have hp : 0 < d := by omega
  rw [clean_eq hp,channel_eq hp]
  exact ⟨least hd .reset,least hd .free⟩

theorem minima_special {d : ℕ} (hd : 2 ≤ d) :
    IsLeast (cleanSU d) (queries .reset d) ∧ IsLeast (channelSU d) (queries .free d) := by
  rw [cleanSU_eq hd,channelSU_eq hd]
  exact minima hd

/-- A finite upper bound at every admissible dimension. -/
theorem finite_costs {d : ℕ} (hd : 2 ≤ d) :
    0 < queries .free d ∧ queries .free d ≤ queries .reset d ∧
    queries .reset d ≤ 2*(d-1)*d+1 := by
  refine ⟨Nat.pos_of_ne_zero ?_,queries_compare hd,(queries_spec _ hd).2 _ (feasible_all hd _)⟩
  intro he
  have hf := (minima hd).2.1
  rw [he] at hf
  exact no_zero hd hf

/-- Theorem 1. Each least element is attained, with or without the
determinant-one promise. The limits range over all integer dimensions. -/
theorem theorem1 :
    (∀ d : ℕ, 2 ≤ d →
      IsLeast (clean d) (queries .reset d) ∧ IsLeast (channel d) (queries .free d) ∧
      IsLeast (cleanSU d) (queries .reset d) ∧ IsLeast (channelSU d) (queries .free d) ∧
      0 < queries .free d ∧ queries .free d ≤ queries .reset d ∧
      queries .reset d ≤ 2*(d-1)*d+1) ∧
    Tendsto (fun d => (queries .reset d:ℝ) / ((d:ℝ) * log d)) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun d => (queries .free d:ℝ) / ((d:ℝ) * log d)) atTop (𝓝 (1/4:ℝ)) ∧
    Tendsto (fun d => (queries .reset d:ℝ) / (queries .free d:ℝ)) atTop (𝓝 (2:ℝ)) := by
  refine ⟨fun d hd => ?_,reset_limit,free_limit,cost_ratio⟩
  exact ⟨(minima hd).1,(minima hd).2,(minima_special hd).1,(minima_special hd).2,
    finite_costs hd⟩

/-- One unconditional statement with both minima and all three limits. -/
theorem optimal_costs :
    ∃ Qc Qe : ℕ → ℕ,
      (∀ d : ℕ, 2 ≤ d → IsLeast (clean d) (Qc d) ∧ IsLeast (channel d) (Qe d)) ∧
      Tendsto (fun d => (Qc d:ℝ) / ((d:ℝ) * log d)) atTop (𝓝 (1/2:ℝ)) ∧
      Tendsto (fun d => (Qe d:ℝ) / ((d:ℝ) * log d)) atTop (𝓝 (1/4:ℝ)) ∧
      Tendsto (fun d => (Qc d:ℝ) / (Qe d:ℝ)) atTop (𝓝 (2:ℝ)) := by
  exact ⟨queries .reset,queries .free,fun _ hd => minima hd,theorem1.2⟩

/-- Equivalent least costs for the legal, counted Lean-QuantumAlg sequences. -/
theorem counted_costs :
    (∀ d : ℕ, ∀ hd : 2 ≤ d, ∀ rule : EndRule,
      IsLeast {q | Execution.Available rule ⟨d,by omega⟩ q} (queries rule d)) ∧
    Tendsto (fun d => (queries .reset d:ℝ) / ((d:ℝ) * log d)) atTop (𝓝 (1/2:ℝ)) ∧
    Tendsto (fun d => (queries .free d:ℝ) / ((d:ℝ) * log d)) atTop (𝓝 (1/4:ℝ)) ∧
    Tendsto (fun d => (queries .reset d:ℝ) / (queries .free d:ℝ)) atTop (𝓝 (2:ℝ)) :=
  ⟨fun _ hd rule => sequence_minima hd rule,theorem1.2⟩

end Transpose.Paper
