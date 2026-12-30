module

public import Transpose.Freeze.Route
public import Transpose.Freeze.Final
public import Transpose.Pulse.Compiled

@[expose] public section

/-! A full ascent and the shortened sweeps share the same Gram kernel
at each tick of the partial exit, with no padding queries. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze
open Cells Compiler Finset Filter
variable {d N j : ℕ}

theorem History.empty_columns (d m N i : ℕ) :
    (empty d m).columns N i 0 = Pulse.stop d (N+1) i := by
  funext a
  by_cases h : a < N+1 <;> simp [columns,front,empty,Pulse.stop,h]

theorem History.empty_left (R : Rules d) (m N i : ℕ) :
    (empty d m).left R N i 0 = R.mark (Pulse.stop d (N+1) i) (N+1) := by
  rw [left,reserved,available,active,J,empty_columns]
  simp [empty,front]

theorem entrance (R : Rules d) (N : ℕ) (hf : Fits d j) :
    (History.empty d (width j)).stream R N (pad (fullExit d (d-2^j)) (2^j+1)) =
    Pulse.partialExit R N (d-2^j) := by
  have hu : 2^j ≤ d := by have := hf.cutoff; omega
  have hw : 2^j+1 ≤ width j+1 := by unfold width; omega
  rw [History.stream,spread_pad _ hw,spread,Pulse.partialExit,Nat.sub_sub_self hu]
  apply sum_congr rfl
  intro i _
  rw [History.H, entry_time, History.empty_left, ← send_smul]
  rfl

namespace Program
variable (P : Program d N j)
include P

theorem dimension : 2 ≤ d := by
  have := P.fits.1
  have := width_min j
  omega

theorem path (R : Rules d) :
    Path (N*d+1+shortCost j) (R.mark (seed d) 0) (P.terminal.left R N 0 0) := by
  have hs := P.tail.route R N _ P.count.le
  rw [entrance R N P.fits, History.last_stream, P.count] at hs
  have hf := Pulse.prefix_flow R P.ascent.pos P.ascent.bound
    (N := N) ⟨P.ascent.f,P.ascent.first,P.ascent.last,P.ascent.normalized,P.ascent.joined⟩
  have hq : N*d+1+(d-(d-2^j)) ≤ N*d+1+shortCost j := by
    rw [shortCost,pow_succ]
    omega
  exact (route_chain (hf.widen le_rfl (Int.ofNat_le.mpr hq)) hs).toPath

theorem compiles (R : Rules d) : Feasible .free d (N*d+1+shortCost j) := by
  have hd : 0 < d := by have := P.dimension; omega
  obtain ⟨n,e,he,hk⟩ := P.terminal.terminal_free R N hd
  exact (P.path R).free R.initial e he hk

end Program

theorem compiles_of_rules (hr : ∀ d : ℕ, 2 ≤ d → Nonempty (Rules d)) : Compiles :=
  fun d _ _ P => P.compiles (hr d P.dimension).some

theorem upper_of_rules (hr : ∀ d : ℕ, 2 ≤ d → Nonempty (Rules d)) :
    Upper .free (1/4) :=
  upper_of_compiler (compiles_of_rules hr)

/-- The remainder is bounded by an absolute constant times
d times the cube root of log d. -/
theorem eventual_circuits (hr : ∀ d : ℕ, 2 ≤ d → Nonempty (Rules d)) :
    ∀ᶠ d : ℕ in atTop, ∃ n q : ℕ, (n:ℝ)^3 ≤ Real.log d ∧
      Real.log d < ((n:ℝ)+1)^3 ∧ Feasible .free d q ∧
      (q : ℝ) ≤ 1/4*scale d + 50000000002*d*n := by
  filter_upwards [eventual_programs 0] with d hd
  obtain ⟨n,N,j,_,hl,hu,⟨P⟩,hb⟩ := hd
  exact ⟨n,_,hl,hu,compiles_of_rules hr d N j P,hb⟩

end Transpose.Freeze
