module

public import Transpose.Pulse.Connect

@[expose] public section

/-! Elementary estimates for the integer grid parameters. Only the
inequalities 1-1/x ≤ log x ≤ x-1 are used for the logarithm. -/
noncomputable section
set_option autoImplicit false
open Real
namespace Transpose.Pulse

/-- The shape has the same order of growth as in the finite-window lemma. -/
theorem shape_exists {n : ℕ} (hn : 2 ≤ n) :
    ∃ s : Shape, s.L = n^2 ∧ s.J = 2147483648*n^3 := by
  let L := n^2
  let M := 1073741824*n^3
  let r := (L:ℝ)/(L+2)
  have hf : ((L:ℝ)+2)*r = L := by unfold r; field_simp
  obtain ⟨w,hw⟩ := ramp_exists hn (L := L) (M := M) rfl rfl hf
  refine ⟨⟨L,2*M,r,w,hw⟩,rfl,?_⟩
  change 2*(1073741824*n^3) = _
  ring

namespace Shape
variable (s : Shape)

theorem log_rho : log s.ρ = 2*log (((s.L:ℝ)+2)/s.L) := by
  have hp := s.ramp.pos
  have hl := s.Lpos
  have he : ((s.L:ℝ)+2)/s.L = 1/s.r := by
    rw [div_eq_div_iff hl.ne' hp.ne', s.ramp.defining, one_mul]
  have hρ : s.ρ = (((s.L:ℝ)+2)/s.L)^2 := by rw [he, div_pow, one_pow, ρ]
  rw [hρ, log_pow]
  norm_num

theorem log_rho_upper : log s.ρ ≤ 4/(s.L:ℝ) := by
  have hl := s.Lpos
  rw [s.log_rho]
  calc
    _ ≤ 2*((((s.L:ℝ)+2)/s.L) - 1) :=
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) (by norm_num)
    _ = _ := by field_simp; ring

theorem log_rho_lower : 4/((s.L:ℝ)+2) ≤ log s.ρ := by
  have hl := s.Lpos
  rw [s.log_rho]
  calc
    _ = 2*(1 - (((s.L:ℝ)+2)/s.L)⁻¹) := by rw [inv_div]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (by positivity)) (by norm_num)

theorem main_length {d m n : ℕ} (hn : 2 ≤ n) (hL : s.L = n^2)
    (hd : log d < ((n:ℝ)+1)^3)
    (hm : (m:ℝ)*s.S*log s.ρ ≤ 2*log d) :
    (m:ℝ) ≤ log d/2 + 16*n := by
  have h₁ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : (s.S:ℝ)+1 = (n:ℝ)^2 := by exact_mod_cast s.S_succ.trans hL
  have h₃ : (s.L:ℝ) = (n:ℝ)^2 := by exact_mod_cast hL
  have h₄ : 0 < (s.S:ℝ) := by nlinarith
  have h₅ : (m:ℝ)*s.S*4 ≤ 2*log d*((s.L:ℝ)+2) := by
    rw [← div_le_iff₀ (show 0 < (s.L:ℝ)+2 by positivity), mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left s.log_rho_lower (by positivity)).trans hm
  have h₆ : log d ≤ 8*(n:ℝ)^3 := by
    have he : (n:ℝ)+1 ≤ 2*n := by linarith
    linarith [pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity) he 3]
  have h₇ : 3*(n:ℝ)^3 ≤ 4*n*s.S := by
    have hx : 3*(n:ℝ)^2 ≤ 4*s.S := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) n)]
  apply le_of_mul_le_mul_right _ h₄
  have he : (s.L:ℝ) = s.S+1 := by linarith
  rw [he] at h₅
  linarith

private theorem logK {n : ℕ} (hn : 2 ≤ n) (hL : s.L = n^2) (hJ : s.J = 2147483648*n^3) :
    log s.K ≤ 62+7*n := by
  have h₁ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hk : s.K ≤ 2^62*(n:ℝ)^7 := by
    unfold K
    rw [hL, hJ]
    push_cast
    have hh := mul_nonneg (pow_nonneg hp.le 6) (show 0 ≤ (n:ℝ)-1 by linarith)
    linarith [pow_nonneg hp.le 7]
  have hx := log_le_log s.Kpos hk
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hx
  push_cast at hx
  linarith [log_le_sub_one_of_pos hp, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem log_edge {n : ℕ} (hn : 2 ≤ n) (hL : s.L = n^2) (hJ : s.J = 2147483648*n^3) :
    log (4*s.edge) ≤ 10000000000*(n:ℝ) := by
  have h₁ : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₃ : (s.L:ℝ) = (n:ℝ)^2 := by exact_mod_cast hL
  have h₄ : (s.J:ℝ) = 2147483648*(n:ℝ)^3 := by exact_mod_cast hJ
  have hp := s.rho_pos
  have hk := s.Kpos
  have h₅ : ((s.J:ℝ)+s.L)*log s.ρ ≤ 4*(2147483648*(n:ℝ)+1) := by
    apply (mul_le_mul_of_nonneg_left s.log_rho_upper (by positivity :
      0 ≤ (s.J:ℝ)+s.L)).trans
    rw [← mul_div_assoc, div_le_iff₀ s.Lpos, h₃, h₄]
    exact le_of_eq (by ring)
  rw [log_mul (by norm_num) s.edge_pos.ne', edge, log_mul hk.ne' (by positivity),
    log_pow, Nat.add_assoc, s.S_succ, Nat.cast_add]
  linarith [s.logK hn hL hJ, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem edge_cover {n : ℕ} (hn : 2 ≤ n) (hL : s.L = n^2) (hJ : s.J = 2147483648*n^3) :
    4*s.edge ≤ ((2^(20000000000*n):ℕ):ℝ) := by
  push_cast
  rw [← log_le_log_iff (mul_pos (by norm_num) s.edge_pos) (by positivity), log_pow]
  push_cast
  have hh : (1:ℝ)/2 ≤ log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h
    linarith
  linarith [s.log_edge hn hL hJ,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n)]

end Shape
end Transpose.Pulse
