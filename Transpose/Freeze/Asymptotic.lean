module

public import Transpose.Freeze.Ascent
public import Transpose.Freeze.Dimensions
public import Transpose.Pulse.Interior
public import Transpose.Pulse.Schedule

@[expose] public section

/-! Joining a full-array ascent to the shortened tail. All bounds here
are for array schedules. A circuit conclusion also requires the compiler. -/
noncomputable section
set_option autoImplicit false
open Filter
namespace Transpose.Freeze

structure Program (d N j : ℕ) where
  fits : Fits d j
  ascent : Pulse.Program d N (d-2^j)
  terminal : History d 0
  tail : Schedule d (width j) (History.empty d (width j))
    (pad (fullExit d (d-2^j)) (2^j+1)) (shortCost j) terminal

namespace Program
variable {d N j : ℕ} (P : Program d N j)

theorem count : time N P.terminal 0 0 = N*d + 1 + shortCost j :=
  total_time P.tail N

theorem frozen : ∀ i < P.terminal.n, 1000 ≤ P.terminal.h i :=
  P.tail.terminal_height (by simp [History.empty])

theorem overhead : P.terminal.boxes ≤ 2*d := by
  have hh : P.terminal.boxes = shortCost j := by
    simpa [History.boxes, History.empty] using P.tail.boxes
  exact hh.le.trans (short_linear P.fits.1)

end Program

theorem program_of_chain {d N j : ℕ} (hf : Fits d j)
    (h : Pulse.Chain d N (Pulse.atom d 1) (Pulse.atom d (d-2^j))) :
    Nonempty (Program d N j) := by
  obtain ⟨T,hs,_⟩ := hf.schedule_of_ascent
  obtain ⟨ha⟩ := h.program hf.knot.1 (Nat.sub_le d _)
  exact ⟨⟨hf,ha,T,hs⟩⟩

theorem eventual_programs (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∃ n N j : ℕ, k ≤ n ∧ (n:ℝ)^3 ≤ Real.log d ∧
    Real.log d < ((n:ℝ)+1)^3 ∧ Nonempty (Program d N j) ∧
    ((N*d + 1 + shortCost j : ℕ) : ℝ) ≤ 1/4*scale d + 50000000002*d*n := by
  filter_upwards [eventually_ge_atTop (8000:ℕ), Pulse.eventual_interior 12000 (max 1 k)]
    with d hd hc
  obtain ⟨n,N,hn,hl,hu,hN,hc⟩ := hc
  obtain ⟨j,hf⟩ := fits_exists hd
  have hb : d ≤ 12000 * (d-(d-2^j)) := by have := hf.cutoff; omega
  have hp := program_of_chain hf (hc (d-2^j) hf.knot.1 (by omega) hb)
  refine ⟨n,N,j,by omega,hl,hu,hp,?_⟩
  have hq : (shortCost j:ℝ) ≤ 2*d := by exact_mod_cast short_linear hf.1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rw [Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) d)]

theorem quarter_programs (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ N j : ℕ, Nonempty (Program d N j) ∧
    ((N*d + 1 + shortCost j : ℕ) : ℝ) ≤ (1/4+ε)*scale d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (50000000002 / ε)
  filter_upwards [eventual_programs k] with d hd
  obtain ⟨n,N,j,hn,hl,_,hp,hN⟩ := hd
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by
    rw [sq]; exact Nat.le_mul_self _)
  have h₂ := (div_le_iff₀ hε).mp (hk.le.trans (hn'.trans h₁))
  have h₃ : 50000000002*(n:ℝ) ≤ ε*Real.log d := by
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hl hε.le]
  refine ⟨N,j,hp,hN.trans ?_⟩
  unfold scale
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) d)]

def Compiles : Prop := ∀ d N j : ℕ, Program d N j →
  Feasible .free d (N*d + 1 + shortCost j)

theorem upper_of_compiler (h : Compiles) : Upper .free (1/4) := by
  intro ε hε
  filter_upwards [quarter_programs ε hε] with d hd
  obtain ⟨N,j,⟨hp⟩,hb⟩ := hd
  exact ⟨N*d + 1 + shortCost j, h d N j hp, hb⟩

end Transpose.Freeze
