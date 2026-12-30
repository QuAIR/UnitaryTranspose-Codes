module

public import Transpose.Lower.Free.Endpoint

@[expose] public section

/-! Convert a finite comparison to an explicit lower estimate, retaining
both logarithmic cutoffs and the cost of the final clipped column. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
variable {d q A B : ℕ} {C η : ℝ}

theorem pad_pos (hl : 2 ≤ Real.log d) (A : ℕ) : 0 < pad d A :=
  pow_pos (by linarith) _

theorem cap_pos (hd : 0 < d) (hl : 2 ≤ Real.log d) (B : ℕ) : 0 < cap d B :=
  div_pos (by positivity) (pad_pos hl B)

theorem cap_le (_hd : 0 < d) (hl : 2 ≤ Real.log d) (B : ℕ) : cap d B ≤ d := by
  apply div_le_self (Nat.cast_nonneg d)
  exact one_le_pow₀ (by linarith)

theorem log_cap (hd : 0 < d) (hl : 2 ≤ Real.log d) (B : ℕ) :
    Real.log (cap d B) = Real.log d - B * Real.log (Real.log d) := by
  change Real.log ((d:ℝ) / pad d B) = _
  rw [Real.log_div (by positivity) (pad_pos hl B).ne',pad,Real.log_pow]

theorem Bridge.pay (h : Bridge d q A B C η) (hd : 2 ≤ d)
    (hl : 2 ≤ Real.log d) (hf : Feasible .free d q) :
    Real.log d ≤ (4+η)*((count d q:ℝ)+1) + 2*η*Real.log d +
      ((A:ℝ)+B)*Real.log (Real.log d) + 2*C + 1 := by
  have hp : 0 < d := by omega
  obtain ⟨V,hV,h0,hend⟩ := h
  obtain ⟨a,ha,hpayout⟩ := hV.free hd hf
  have hb := endpoint (V := V) (F := (4+η)*((count d q:ℝ)+1) + C + η*Real.log d)
    (R := Real.log (cap d B)) hp ha (pad_pos hl A)
    (fun i hi => by linarith [hend ha hi])
  rw [Real.exp_log (cap_pos hp hl B),log_cap hp hl] at hb
  rw [pad, Real.log_pow] at h0
  have hc : cap d B / d ≤ 1 := (div_le_one (by positivity : 0 < (d:ℝ))).mpr
    (cap_le hp hl B)
  linarith

theorem Bridge.bound (h : Bridge d q A B C η) (hd : 2 ≤ d)
    (hl : 2 ≤ Real.log d) (hf : Feasible .free d q) (hq : (q:ℝ) ≤ scale d)
    (hη : 0 ≤ η) :
    Real.log d ≤ 4*((q:ℝ)/d) + 3*η*Real.log d +
      ((A:ℝ)+B)*Real.log (Real.log d) + (2*C + 25 + 6*η) := by
  have hp : 0 < d := by omega
  have hs := h.pay hd hl hf
  have ht := count_le hp hl hq
  have hu := mul_le_mul_of_nonneg_left (count_log hp hl hq) hη
  linarith

end Transpose.Cells.LowFree
