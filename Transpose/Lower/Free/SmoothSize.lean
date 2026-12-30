module

public import Transpose.Lower.Free.Regular
public import Transpose.Comparison.GlobalSmooth

@[expose] public section

/-! With a sufficiently large logarithmic padding, all constants in
the finite-step comparison are small compared with the padding. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells.LowFree
open Real Filter

def padding {c : ℝ} (S : Smooth c) : ℕ := S.A+8
def eps (d : ℕ) : ℝ := 1 / (log d)^2
def size {c : ℝ} (S : Smooth c) (d q : ℕ) : ℝ :=
  S.C * ((count d q:ℝ)+1)^S.A

structure Ready {c : ℝ} (S : Smooth c) (d q : ℕ) : Prop where
  hd : 2 ≤ d
  hl : 8 ≤ log d
  hq : (q:ℝ) ≤ scale d
  large : pad d (padding S) ≤ cap d 4
  enough : 4*size S d q ≤ eps d * pad d (padding S)
  ratio : 1+2*M d/cap d 4 ≤ eps d * pad d (padding S)

variable {c : ℝ} {S : Smooth c} {d q : ℕ}

theorem eventually_ready (S : Smooth c) :
    ∀ᶠ d : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ scale d → Ready S d q := by
  have ht : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu := Real.isLittleO_pow_log_id_atTop (n := padding S+4)
  filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually (eventually_ge_atTop 8),
      ht.eventually (eventually_ge_atTop (4*S.C*2^S.A)),
      tendsto_natCast_atTop_atTop.eventually (hu.bound (show (0:ℝ)<1 by norm_num))]
    with d hd hl hc hp q hq
  change 8 ≤ log d at hl
  have h₀ : 0 < d := by omega
  have hd' : 0 < (d:ℝ) := by exact_mod_cast h₀
  have hl' : 0 < log d := by linarith
  have he : eps d * pad d (padding S) = (log d)^S.A * (log d)^6 := by
    rw [eps,pad,padding,pow_add]
    field_simp
  refine ⟨hd,hl,hq,?_,?_,?_⟩
  · change ‖(log d)^(padding S+4)‖ ≤ 1 * ‖(d:ℝ)‖ at hp
    rw [norm_of_nonneg (by positivity),norm_of_nonneg hd'.le,one_mul,pow_add] at hp
    exact (le_div_iff₀ (by positivity : 0 < (log d)^4)).mpr hp
  · have hn : (count d q:ℝ) + 1 ≤ 2 * log d := by
      linarith [count_log h₀ (by linarith) hq]
    have hv := pow_le_pow_left₀ (by positivity) hn S.A
    rw [mul_pow] at hv
    have hc' : 4 * S.C * 2^S.A ≤ (log d)^6 := hc.trans
      (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ log d) (show 1 ≤ 6 by omega))
    rw [he,size,← mul_assoc]
    have hC := S.Cge
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4*S.C)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hc' (show 0 ≤ (log d)^S.A by positivity)]
  · have hm : 2*M d/cap d 4 = 2*(log d)^3 := by
      rw [M,cap]
      field_simp
    rw [he,hm]
    have hr : 8 ≤ (log d)^3 := hl.trans
      (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ log d) (show 1 ≤ 3 by omega))
    have hx : 1+2*(log d)^3 ≤ (log d)^6 := by
      nlinarith only [hr,mul_le_mul_of_nonneg_right hr (show 0 ≤ (log d)^3 by positivity)]
    exact hx.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith)))

namespace Ready
variable (H : Ready S d q)
include H

theorem pos : 0 < d := by have := H.hd; omega
theorem log_le : 2 ≤ log d := by linarith [H.hl]
theorem ep : 0 < eps d := by have := H.log_le; unfold eps; positivity
theorem small : eps d ≤ 1/64 := by
  rw [eps,div_le_div_iff₀ (by have := H.log_le; positivity) (by norm_num)]
  nlinarith [H.hl]
theorem pad_ge : 2 ≤ pad d (padding S) :=
  H.log_le.trans (by
    simpa [pad] using pow_le_pow_right₀ (show 1 ≤ log d by linarith [H.log_le])
      (show 1 ≤ padding S by unfold padding; omega))
theorem pad_le : pad d (padding S) ≤ M d :=
  H.large.trans (cap_le_M H.pos H.log_le (by omega))
theorem pad_eps : 1 ≤ eps d * pad d (padding S) := by
  have := cap_pos H.pos H.log_le 4
  have := M_pos H.pos H.log_le
  exact le_trans (le_add_of_nonneg_right (by positivity)) H.ratio
omit H in theorem size_pos : 0 ≤ size S d q := by
  have := S.Cge
  unfold size
  positivity

end Ready
end Transpose.Cells.LowFree
