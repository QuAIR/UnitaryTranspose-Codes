module

public import Transpose.Lower.Bounds

@[expose] public section

/-! The four finite estimates. The upper witnesses are physical circuits
at the two completion times. They need not have the same workspace. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Real Paths

/-- The lower estimates hold before any cube-root threshold is imposed. -/
theorem lower_explicit (d : ℕ) (hd : 2 ≤ d) (hl : 100 ≤ log d) :
    (d:ℝ)*(1/2*log d-2*log (log d)-14) ≤ (queries .reset d:ℝ) ∧
    (d:ℝ)*(1/4*log d-7/4*log (log d)-22) ≤ (queries .free d:ℝ) :=
  Lower.lower_explicit d hd hl

theorem reset_construction {d n : ℕ} (hd : 2 ≤ d) (hn : 1000000 ≤ n)
    (hl : (n:ℝ)^3 ≤ log d) (hu : log d < ((n:ℝ)+1)^3) :
    ∃ N : ℕ, Feasible .reset d (N*d+1) ∧
      ((N*d+1:ℕ):ℝ) ≤ 1/2*scale d + 100000000000*d*n := by
  obtain ⟨N,hc,hq⟩ := Pulse.quantitative_chain (by omega : 1 ≤ d) hn hl hu
  exact ⟨N,Pulse.reset_chain (local_rules d hd).some (by omega) hc,hq⟩

theorem free_construction {d n : ℕ} (hd : 2 ≤ d) (hn : 1000000 ≤ n)
    (hl : (n:ℝ)^3 ≤ log d) (hu : log d < ((n:ℝ)+1)^3) :
    ∃ N j : ℕ, Freeze.Fits d j ∧ Freeze.shortCost j ≤ 2*d ∧
      Feasible .free d (N*d+1+Freeze.shortCost j) ∧
      ((N*d+1+Freeze.shortCost j:ℕ):ℝ) ≤ 1/4*scale d + 50000000002*d*n := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : 8000 ≤ d := by
    have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hg := (pow_le_pow_left₀ (by norm_num) hn' 3).trans hl
    have hs : (8000:ℝ) ≤ d := by linarith only [hg,log_le_sub_one_of_pos hp]
    exact_mod_cast hs
  obtain ⟨N,hN,hc⟩ := Pulse.quantitative_interior (C := 12000)
    (by omega : 1 ≤ d) hn (by omega) hl hu
  obtain ⟨j,hj⟩ := Freeze.fits_exists hsmall
  have hb : d ≤ 12000 * (d-(d-2^j)) := by have := hj.cutoff; omega
  obtain ⟨P⟩ := Freeze.program_of_chain hj (hc (d-2^j) hj.knot.1 (by omega) hb)
  refine ⟨N,j,hj,Freeze.short_linear hj.1,P.compiles (local_rules d hd).some,?_⟩
  have hq : (Freeze.shortCost j:ℝ) ≤ 2*d := by exact_mod_cast Freeze.short_linear hj.1
  rw [Nat.cast_add]
  linarith only [hN,hq,mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ n by linarith only [hn']) (Nat.cast_nonneg (α := ℝ) d)]

/-- Common threshold, with the two explicit lower and upper errors. -/
theorem estimates_at {d n : ℕ} (hd : 2 ≤ d) (hn : 1000000 ≤ n)
    (hl : (n:ℝ)^3 ≤ log d) (hu : log d < ((n:ℝ)+1)^3) :
    ((d:ℝ)*(1/2*log d-2*log (log d)-14) ≤ (queries .reset d:ℝ) ∧
      (queries .reset d:ℝ) ≤ 1/2*scale d + 100000000000*d*n) ∧
    ((d:ℝ)*(1/4*log d-7/4*log (log d)-22) ≤ (queries .free d:ℝ) ∧
      (queries .free d:ℝ) ≤ 1/4*scale d + 50000000002*d*n) := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hlarge : 100 ≤ log d :=
    le_trans (by norm_num : (100:ℝ) ≤ 1000000^3)
      ((pow_le_pow_left₀ (by norm_num) hn' 3).trans hl)
  obtain ⟨hc,he⟩ := lower_explicit d hd hlarge
  obtain ⟨_,hf,hq⟩ := reset_construction hd hn hl hu
  obtain ⟨_,_,_,_,hg,hr⟩ := free_construction hd hn hl hu
  exact ⟨⟨hc,(Nat.cast_le.mpr ((queries_spec _ hd).2 _ hf)).trans hq⟩,
    he,(Nat.cast_le.mpr ((queries_spec _ hd).2 _ hg)).trans hr⟩

end Transpose
