module

public import Transpose.Paths.SectorTower
public import Transpose.Freeze.Compile
public import Transpose.Pulse.Compiled

@[expose] public section

/-! Quantitative circuit existence and leading upper bounds, with no
assumptions about the compiler, diagram rules or array working. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Paths Filter

theorem reset_upper : Upper .reset (1/2) := Pulse.upper_reset local_rules

theorem free_upper : Upper .free (1/4) := Freeze.upper_of_rules local_rules

theorem reset_explicit :
    ∀ᶠ d : ℕ in atTop, ∃ n q : ℕ, (n:ℝ)^3 ≤ Real.log d ∧
      Real.log d < ((n:ℝ)+1)^3 ∧ Feasible .reset d q ∧
      (q:ℝ) ≤ 1/2*scale d + 100000000000*d*n := by
  filter_upwards [eventually_ge_atTop (2:ℕ), Pulse.eventual_chains 0] with d hd hc
  obtain ⟨n,N,_,hl,hu,hb,hq⟩ := hc
  exact ⟨n,_,hl,hu,Pulse.reset_chain (local_rules d hd).some (by omega) hb,hq⟩

theorem free_explicit :
    ∀ᶠ d : ℕ in atTop, ∃ n q : ℕ, (n:ℝ)^3 ≤ Real.log d ∧
      Real.log d < ((n:ℝ)+1)^3 ∧ Feasible .free d q ∧
      (q:ℝ) ≤ 1/4*scale d + 50000000002*d*n :=
  Freeze.eventual_circuits local_rules

theorem feasible_all {d : ℕ} (hd : 2 ≤ d) (r : EndRule) :
    Feasible r d (2*(d-1)*d+1) := by
  have h := Pulse.fallback_of_compiler
    (fun d _ hdim hc => Pulse.reset_chain (local_rules d hdim).some (by omega) hc) hd
  cases r
  · exact h
  · exact h.forget

end Transpose
