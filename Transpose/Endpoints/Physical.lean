module

public import Transpose.Endpoints.Theorem1

@[expose] public section

/-! The quantitative statements in per-dimension units, and the circuits
that meet the two upper bounds in the public sequence model. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
open Real Execution

/-- The integer cutoff and the real cutoff agree, including equality. -/
theorem upper_threshold {d : ℕ} (hd : 2 ≤ d) :
    1000000 ≤ bracket d ↔ (10:ℝ)^18 ≤ log d := by
  obtain ⟨hl,hu⟩ := bracket_spec hd
  constructor
  · intro h
    have h' : (1000000:ℝ) ≤ bracket d := by exact_mod_cast h
    have := pow_le_pow_left₀ (by norm_num) h' 3
    linarith
  intro h
  by_contra! he
  have h' : (bracket d:ℝ)+1 ≤ 1000000 := by
    exact_mod_cast (show bracket d+1 ≤ 1000000 from he)
  have := pow_le_pow_left₀ (by positivity) h' 3
  linarith

/-- The two pairs of inequalities in the normalization of Appendix A. -/
theorem rates {d : ℕ} (hd : 2 ≤ d) (h : (10:ℝ)^18 ≤ log d) :
    (1/2*log d-2*log (log d)-14 ≤ (queries .reset d:ℝ)/d ∧
      (queries .reset d:ℝ)/d ≤ 1/2*log d + 100000000000*bracket d) ∧
    (1/4*log d-7/4*log (log d)-22 ≤ (queries .free d:ℝ)/d ∧
      (queries .free d:ℝ)/d ≤ 1/4*log d + (50000000000+2)*bracket d) := by
  obtain ⟨hl,hu⟩ := bracket_spec hd
  obtain ⟨⟨a,b⟩,c,e⟩ := estimates_at hd ((upper_threshold hd).mpr h) hl hu
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  unfold scale at b e
  rw [le_div_iff₀ hp,div_le_iff₀ hp,le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨⟨by linarith only [a],by linarith only [b]⟩,by linarith only [c],
    by linarith only [e]⟩

/-- The two upper witnesses live on separate layouts and count actual
forward events in the underlying library. The clocks need not coincide. -/
theorem sequences_at {d n : ℕ} (hd : 2 ≤ d) (hn : 1000000 ≤ n)
    (hl : (n:ℝ)^3 ≤ log d) (hu : log d < ((n:ℝ)+1)^3) :
    (∃ N : ℕ, Available .reset ⟨d,by omega⟩ (N*d+1) ∧
      ((N*d+1:ℕ):ℝ) ≤ 1/2*scale d + 100000000000*d*n) ∧
    (∃ N j : ℕ, Freeze.Fits d j ∧ Freeze.shortCost j ≤ 2*d ∧
      Available .free ⟨d,by omega⟩ (N*d+1+Freeze.shortCost j) ∧
      ((N*d+1+Freeze.shortCost j:ℕ):ℝ) ≤ 1/4*scale d + 50000000002*d*n) := by
  obtain ⟨N,hc,hr⟩ := reset_construction hd hn hl hu
  obtain ⟨M,j,hj,hs,he,hb⟩ := free_construction hd hn hl hu
  exact ⟨⟨N,(feasible_iff _ (by omega)).mpr hc,hr⟩,
    M,j,hj,hs,(feasible_iff _ (by omega)).mpr he,hb⟩

/-- A concrete characterization of the least event count for each output test. -/
theorem least_events {d : ℕ} (hd : 2 ≤ d) (rule : EndRule) :
    IsLeast {q | ∃ (m : ℕ+) (s : Sequence ⟨d,by omega⟩ m), Legal s ∧
      List.count (callEvent ⟨d,by omega⟩ m) s.eventTrace = q ∧ Output rule s}
      (queries rule d) := by
  have h := sequence_minima hd rule
  obtain ⟨m,s,hs,hq,ho⟩ := h.1
  refine ⟨⟨m,s,hs,(calls_eq_trace s).symm.trans hq,ho⟩,?_⟩
  rintro q ⟨m',s',hs',hq',ho'⟩
  exact h.2 ⟨m',s',hs',(calls_eq_trace s').trans hq',ho'⟩

end Transpose.Paper
