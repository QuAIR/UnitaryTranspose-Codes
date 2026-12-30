module

public import Transpose.Pulse.Mesh

@[expose] public section

/-! The overlap recurrence at rounded knots. The final two inequalities are
at the old right endpoint and the new left endpoint of one physical block. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse
namespace Mesh
variable {s : Shape} (g : Mesh s)

/-- Overlap at the j-th knot of the pulse starting at knot m. -/
def E (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => Real.sqrt (g.u (m+j) / g.u (m+j+1)) * E m j +
      Real.sqrt (1 - g.u (m+j) / g.u (m+j+1)) * s.B (s.L+j+1)

/-- Output mass strictly below the knot, before normalization. -/
def cut (m j : ℕ) := s.A (s.L+j) - (g.E m j)^2

theorem E_lower (m j : ℕ) (h : m+j ≤ g.H) :
    (1-s.ε)^j * s.P (s.L+j) ≤ g.E m j := by
  induction j with
  | zero => simp [E]
  | succ j ih =>
    have he := sub_nonneg.mpr s.εlt.le
    have hp : 0 ≤ (1-s.ε)^j := pow_nonneg he _
    have hl : (1-s.ε)^j ≤ 1 := pow_le_one₀ he (by linarith [s.εpos])
    have h₁ := mul_le_mul (g.coeff_left (m+j) h) (ih (by omega))
      (mul_nonneg hp (s.Ppos _).le) (Real.sqrt_nonneg _)
    have h₂ := mul_le_mul (g.coeff_right (m+j) h)
      (mul_le_of_le_one_left (s.Bnonneg (s.L+j+1)) hl)
      (mul_nonneg hp (s.Bnonneg _)) (Real.sqrt_nonneg _)
    rw [E, ← Nat.add_assoc s.L, ← s.Prec (s.L+j), pow_succ]
    linarith only [h₁, h₂]

theorem E_sq (m j : ℕ) (h : m+j ≤ g.H) :
    (1-2*(j:ℝ)*s.ε)*(s.P (s.L+j))^2 ≤ (g.E m j)^2 := by
  have he := sub_nonneg.mpr s.εlt.le
  have hh := pow_le_pow_left₀ (mul_nonneg (pow_nonneg he j) (s.Ppos _).le)
    (g.E_lower m j h) 2
  rw [mul_pow, ← pow_mul] at hh
  have hx := one_add_mul_le_pow (show -2 ≤ -s.ε by linarith [s.εlt]) (j*2)
  rw [← sub_eq_add_neg] at hx
  push_cast at hx
  exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans hh

/-- The rounded-knot estimate, with a surplus for the initial slope. -/
theorem cut_slack (m j : ℕ) (h : m+j ≤ g.H) (hj : j ≤ s.J+s.S) :
    g.cut m j ≤ s.A j - (1024/s.K)*(s.P (s.L+j))^2 := by
  have h' : (j:ℝ) ≤ (s.J:ℝ)+s.S := by exact_mod_cast hj
  have hc : 2*(j:ℝ)*s.ε + 1024/s.K ≤ 1/131072/(s.L:ℝ) := by
    linarith [s.εbudget, mul_le_mul_of_nonneg_right h' s.εpos.le]
  unfold cut
  linarith only [s.margin_from_start j, g.E_sq m j h,
    mul_le_mul_of_nonneg_right hc (sq_nonneg (s.P (s.L+j)))]

theorem cut_bound (m j : ℕ) (h : m+j ≤ g.H) (hj : j ≤ s.J+s.S) :
    g.cut m j ≤ s.A j := by
  have hk := s.Kpos
  exact (g.cut_slack m j h hj).trans (sub_le_self _ (by positivity))

theorem cut_head (m j : ℕ) (hj : j < s.S) (hm : m+s.S ≤ g.H) :
    g.cut m (j+1) ≤ g.u (m+j) / g.u (m+s.S) := by
  have hs := s.S_succ
  have h₁ : j+1 ≤ s.L := by omega
  have h₂ := g.ratio_lower (m+j) (s.S-j) (by omega)
  rw [show m+j+(s.S-j)=m+s.S by omega, show s.S-j = s.L-(j+1) by omega] at h₂
  have hp := s.ramp.power.trans ((pow_le_pow_of_le_one s.ramp.pos.le s.ramp.lt_one.le h₁).trans
    (s.P_lower (j+1)))
  have hu : (s.r^(s.L-(j+1)))^2 ≤ 1 :=
    pow_le_one₀ (pow_nonneg s.ramp.pos.le _) (pow_le_one₀ s.ramp.pos.le s.ramp.lt_one.le)
  have hl : 4 * (s.r^(s.L-(j+1)))^2 ≤ 1024 * (s.P (s.L+(j+1)))^2 := by
    nlinarith only [hu, hp, sq_nonneg (s.P (s.L+(j+1))-1/16)]
  have hk := s.Kpos
  have hle := div_le_div_of_nonneg_right hl hk.le
  rw [mul_div_right_comm, mul_div_right_comm (1024:ℝ)] at hle
  have hc := g.cut_slack m (j+1) (by omega) (by omega)
  rw [s.Ahead _ h₁, s.Phead _ h₁] at hc
  linarith

end Mesh
end Transpose.Pulse
