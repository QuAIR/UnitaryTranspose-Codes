module

public import Transpose.Paths.Eval.Run
public import Transpose.Paths.Eval.Reset

@[expose] public section

/-! Necessary conditions for every feasible circuit, without a
covariance assumption on the circuit or on its environment. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval

theorem feasible {d q : ℕ} {rule : EndRule} (hd : 2 ≤ d) (h : Feasible rule d q) :
    ∃ (T : Theory d) (ρ : Readout T), Reach d q T ρ ∧ Free T ρ ∧
      (rule = .reset → Reset T ρ q) := by
  obtain ⟨m,W,hw,he⟩ := h
  obtain ⟨T,C,reg,hρ,hc⟩ := realized hw
  have he' : Exact .free W := by
    cases rule with
    | free => exact he
    | reset => exact he.forget
  refine ⟨T,_,hρ,free_of_exact (by omega) reg hρ.good hc he',?_⟩
  rintro rfl
  exact reset_of_exact (by omega) reg hρ hc he

end Transpose.Paths.Eval
