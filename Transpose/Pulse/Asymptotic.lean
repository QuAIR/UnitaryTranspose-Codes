module

public import Transpose.Pulse.Count
public import Transpose.Model.Basic

@[expose] public section

/-! Quantitative array upper bound. The sole hypothesis in the passage
from arrays to circuits is the explicitly stated physical compiler. -/
noncomputable section
set_option autoImplicit false
open Filter Real
namespace Transpose.Pulse

private theorem large_dimension {n d : ℕ} (hd : 1 ≤ d) (hn : 1000000 ≤ n)
    (hl : (n:ℝ)^3 ≤ log d) : 2*2^(20000000000*n) ≤ d := by
  have hn' : 1000000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hh : 20000000000*(n:ℝ)+1 ≤ (n:ℝ)^3 := by
    have h : 1000000000000 ≤ (n:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]
  have hu : (2:ℝ) * (2:ℝ)^(20000000000*n) ≤ d := by
    rw [← log_le_log_iff (by positivity) hd', log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast hu

/-- Explicit finite statement. N denotes the number of transitions, not
the number of arrays, which is N+1. -/
theorem quantitative_chain {d n : ℕ} (hd : 1 ≤ d) (hn : 1000000 ≤ n)
    (hl : (n:ℝ)^3 ≤ log d) (hu : log d < ((n:ℝ)+1)^3) :
    ∃ N : ℕ, Chain d N (atom d 1) (atom d d) ∧
      ((N*d+1:ℕ):ℝ) ≤ (1/2)*scale d + 100000000000*d*n := by
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨s,hL,hJ⟩ := shape_exists hn₂
  obtain ⟨N,m,hN,hm,hc⟩ := s.long_chain (k := 20000000000*n)
    (s.edge_cover hn₂ hL hJ) (large_dimension hd hn hl) le_rfl
  have hm' := s.main_length hn₂ hL hu hm
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn₂
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hN' : (N:ℝ) ≤ m + 4*(20000000000*(n:ℝ))+2 := by exact_mod_cast hN
  have h : (N:ℝ)+1 ≤ log d/2 + 100000000000*n := by linarith
  refine ⟨N,hc,?_⟩
  unfold scale
  push_cast
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) d)]

private theorem nat_cube_near {x : ℝ} (hx : 0 ≤ x) :
    ∃ n : ℕ, (n:ℝ)^3 ≤ x ∧ x < ((n:ℝ)+1)^3 := by
  have h : ∃ n : ℕ, x < ((n:ℝ)+1)^3 := by
    obtain ⟨m,hm⟩ := exists_nat_gt x
    refine ⟨m,?_⟩
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) 3]
  let n := Nat.find h
  refine ⟨n,?_,Nat.find_spec h⟩
  by_cases hz : n = 0
  · simpa [hz] using hx
  have hmin := Nat.find_min h (show n-1 < n by omega)
  rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, sub_add_cancel] at hmin
  exact le_of_not_gt hmin

/-- This form exhibits the real cube-root remainder without needing
any real powers or a convention for the cube root of a negative number. -/
theorem eventual_chains (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∃ n N : ℕ, k ≤ n ∧ (n:ℝ)^3 ≤ log d ∧ log d < ((n:ℝ)+1)^3 ∧
      Chain d N (atom d 1) (atom d d) ∧
      ((N*d+1:ℕ):ℝ) ≤ (1/2)*scale d + 100000000000*d*n := by
  have hlog : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let M := max k 1000000
  filter_upwards [eventually_ge_atTop (1:ℕ), hlog.eventually (eventually_ge_atTop ((M:ℝ)^3))]
    with d hd hx
  change (M:ℝ)^3 ≤ log d at hx
  obtain ⟨n,hl,hu⟩ := nat_cube_near ((show 0 ≤ (M:ℝ)^3 by positivity).trans hx)
  have hn : M ≤ n := by
    by_contra! h
    have hh : (n:ℝ)+1 ≤ M := by exact_mod_cast (show n+1 ≤ M from h)
    exact hu.not_ge ((pow_le_pow_left₀ (by positivity) hh 3).trans hx)
  have hk : k ≤ n := (le_max_left _ _).trans hn
  have hn' : 1000000 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨N,hc,hN⟩ := quantitative_chain hd hn' hl hu
  exact ⟨n,N,hk,hl,hu,hc,hN⟩

/-- Sharp leading coefficient for the array construction. -/
theorem half_chains (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∃ N : ℕ, Chain d N (atom d 1) (atom d d) ∧
      ((N*d+1:ℕ):ℝ) ≤ (1/2+ε)*scale d := by
  obtain ⟨k,hk⟩ := exists_nat_gt (100000000000/ε)
  filter_upwards [eventual_chains k] with d hd
  obtain ⟨n,N,hn,hl,_,hc,hN⟩ := hd
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by
    rw [sq]; exact Nat.le_mul_self _)
  have h₂ := (div_le_iff₀ hε).mp (hk.le.trans (hn'.trans h₁))
  have h₃ : 100000000000*(n:ℝ) ≤ ε*log d := by
    linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hl hε.le]
  refine ⟨N,hc,hN.trans ?_⟩
  unfold scale
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) d)]

/-- Interface to the independent forward-query compiler. -/
def Compiles : Prop := ∀ d N : ℕ, 2 ≤ d →
  Chain d N (atom d 1) (atom d d) → Feasible .reset d (N*d+1)

theorem upper_of_compiler (h : Compiles) : Upper .reset (1/2) := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (2:ℕ), half_chains ε hε] with d hd hc
  obtain ⟨N,hN,hq⟩ := hc
  exact ⟨N*d+1,h d N hd hN,hq⟩

theorem fallback_of_compiler (h : Compiles) {d : ℕ} (hd : 2 ≤ d) :
    Feasible .reset d (2*(d-1)*d+1) := h _ _ hd (all_dimensions (by omega))

end Transpose.Pulse
