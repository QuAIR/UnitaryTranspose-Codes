module

public import Transpose.Paths.Eval.Free
public import Transpose.Paths.Route.Eval

@[expose] public section

/-! The fixed-environment boundary is supported on a single content.
The phase may vary with the unitary. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Eval
open Matrix Finset Compiler
variable {d q m : ℕ} {T : Theory d}

theorem Reach.central {ρ : Readout T} (h : Reach d q T ρ) : T.Central q := by
  induction h with
  | initial => exact Theory.central_start d
  | next _ _ _ ih => exact ih.next

theorem reset_of_exact (hd : 0 < d) (reg : T.Regular)
    {W : Op d → Frame d m} {C : FrameCoeffs T m}
    (hρ : Reach d q T (read T C)) (hc : ∀ U, Iso U → eval T C U = W U * bar U)
    (he : Exact .reset W) : Reset T (read T C) q := by
  obtain ⟨e,hen,hw⟩ := he
  have hh : ∀ U, ∃ z : ℂ, Iso U → UnitPhase z ∧ W U = target U (z • e) := by
    intro U
    by_cases hu : Iso U
    · obtain ⟨z,hz,hz'⟩ := hw U hu
      exact ⟨z,fun _ => ⟨hz,hz'⟩⟩
    exact ⟨1,fun h => (hu h).elim⟩
  choose z hz using hh
  have hr (U : Op d) (hu : Iso U) : eval T C U =
      Matrix.of (fun x i => z U * e x.1 * (if x.2=i then 1 else 0)) := by
    rw [hc U hu,(hz U hu).2,target_bar hu]
    ext ⟨r,j⟩ i
    simp [env, Matrix.one_apply]
  obtain ⟨k,hk,hs⟩ := reset_action hρ.central hd hen (fun U hu => (hz U hu).1) hr
  exact ⟨k,hk,supported_of_eval reg C hs⟩

end Transpose.Paths.Eval
