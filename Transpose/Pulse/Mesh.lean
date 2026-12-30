module

public import Transpose.Pulse.Grid

@[expose] public section

/-! The rounded mesh is strictly increasing. Both coefficients of every
one-step overlap recurrence are controlled by the same relative error. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse

structure Mesh (s : Shape) where
  d : ℕ
  H : ℕ
  Kd : s.K ≤ d
  limit : s.ρ^H ≤ ((d:ℝ)/s.K)^2

namespace Mesh
variable {s : Shape} (g : Mesh s)

def T (i : ℕ) := s.K/g.d * s.ρ^i
def a (i : ℕ) := knot g.d (g.T i)
def u (i : ℕ) := odds g.d (g.a i)

theorem dpos : 0 < (g.d:ℝ) := s.Kpos.trans_le g.Kd
theorem Tpos (i : ℕ) : 0 < g.T i := mul_pos (div_pos s.Kpos g.dpos) (pow_pos s.rho_pos _)

theorem Tstep (i : ℕ) : g.T (i+1) * s.r^2 = g.T i := by
  have hr := s.ramp.pos
  unfold T
  rw [pow_succ]
  unfold Shape.ρ
  field_simp

theorem Tjump (i j : ℕ) :
    g.T (i+j) * (s.r^j)^2 = g.T i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ s.r j, mul_pow, mul_comm ((s.r^j)^2), ← mul_assoc, g.Tstep]
    exact ih

theorem Tlower (i : ℕ) : s.K/g.d ≤ g.T i :=
  le_mul_of_one_le_right (div_pos s.Kpos g.dpos).le (one_le_pow₀ s.rho_gt.le)

theorem Tupper (i : ℕ) (hi : i ≤ g.H) : g.T i ≤ (g.d:ℝ)/s.K := by
  have h := (pow_le_pow_right₀ s.rho_gt.le hi).trans g.limit
  calc
    _ ≤ s.K/g.d * ((g.d:ℝ)/s.K)^2 :=
      mul_le_mul_of_nonneg_left h (div_pos s.Kpos g.dpos).le
    _ = _ := by have := g.dpos; have := s.Kpos; field_simp

theorem ad (i : ℕ) : g.a i ≤ g.d := knot_le_dim (g.Tpos _)
theorem uupper (i : ℕ) : g.u i ≤ g.T i := round_upper (g.Tpos _)

theorem ulower (i : ℕ) (hi : i ≤ g.H) : (1-4/s.K)*g.T i ≤ g.u i :=
  round_lower s.Kpos g.Kd g.dpos (g.Tpos i) (g.Tlower i) (g.Tupper i hi)

theorem upos (i : ℕ) (hi : i ≤ g.H) : 0 < g.u i :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr (s.εbase.trans_lt s.εlt)) (g.Tpos i)) (g.ulower i hi)

theorem apos (i : ℕ) (hi : i ≤ g.H) : 0 < g.a i := by
  have hu := g.upos i hi
  by_contra! he
  rw [u, Nat.eq_zero_of_le_zero he, odds_zero] at hu
  exact lt_irrefl _ hu

theorem ratio_lower (i j : ℕ) (hij : i+j ≤ g.H) :
    (1-4/s.K)*(s.r^j)^2 ≤ g.u i / g.u (i+j) := by
  rw [le_div_iff₀ (g.upos _ hij)]
  calc
    _ ≤ (1-4/s.K)*(s.r^j)^2*g.T (i+j) :=
      mul_le_mul_of_nonneg_left (g.uupper _) (mul_nonneg
        (sub_nonneg.mpr (s.εbase.trans s.εlt.le)) (sq_nonneg _))
    _ = (1-4/s.K)*g.T i := by rw [mul_assoc, mul_comm _ (g.T (i+j)), g.Tjump]
    _ ≤ _ := g.ulower i (by omega)

theorem ratio_upper (i : ℕ) (hi : i+1 ≤ g.H) :
    g.u i / g.u (i+1) ≤ s.r^2 + 8/s.K := by
  have hk := s.Kpos
  have hp : 1 ≤ (1 + 8/s.K)*(1-4/s.K) := by
    field_simp
    linarith [s.Kmin]
  have h : s.r^2 ≤ (s.r^2 + 8/s.K)*(1-4/s.K) := by
    have h₁ := mul_le_mul_of_nonneg_left hp (sq_nonneg s.r)
    have h₂ := mul_le_mul_of_nonneg_right (show s.r^2 ≤ 1 by linarith [s.gap])
      (show 0 ≤ 8/s.K by positivity)
    have h₃ := mul_le_mul_of_nonneg_right h₂
      (sub_nonneg.mpr (s.εbase.trans s.εlt.le))
    linarith
  rw [div_le_iff₀ (g.upos _ hi)]
  calc
    _ ≤ g.T i := g.uupper _
    _ = s.r^2*g.T (i+1) := by rw [mul_comm, g.Tstep]
    _ ≤ (s.r^2 + 8/s.K)*(1-4/s.K)*g.T (i+1) :=
      mul_le_mul_of_nonneg_right h (g.Tpos _).le
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (g.ulower _ hi) (by positivity)

theorem ratio_gap (i : ℕ) (hi : i+1 ≤ g.H) :
    (1-s.ε)*(1-s.r^2) ≤ 1 - g.u i / g.u (i+1) := by
  linarith [g.ratio_upper i hi, s.εgap]

theorem ustep (i : ℕ) (hi : i+1 ≤ g.H) : g.u i < g.u (i+1) := by
  have hg := (mul_pos (sub_pos.mpr s.εlt) s.gap).trans_le (g.ratio_gap i hi)
  exact (div_lt_one (g.upos _ hi)).mp (by linarith)

theorem astep (i : ℕ) (hi : i+1 ≤ g.H) : g.a i < g.a (i+1) := by
  by_contra! h
  exact (g.ustep i hi).not_ge (odds_le h (g.ad _))

theorem alt {i j : ℕ} (hij : i < j) (hj : j ≤ g.H) : g.a i < g.a j := by
  induction j, hij using Nat.le_induction with
  | base => exact g.astep _ hj
  | succ j _ ih => exact (ih (by omega)).trans (g.astep _ hj)

theorem ale {i j : ℕ} (hij : i ≤ j) (hj : j ≤ g.H) : g.a i ≤ g.a j := by
  rcases hij.eq_or_lt with h | h
  · rw [h]
  · exact (g.alt h hj).le

theorem u_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ g.H) : g.u i ≤ g.u j :=
  odds_le (g.ale hij hj) (g.ad _)

private theorem sqrt_bound {x y : ℝ} (h : (1-s.ε)*x^2 ≤ y) :
    (1-s.ε)*x ≤ Real.sqrt y := by
  have hε := sub_nonneg.mpr s.εlt.le
  have hy := (mul_nonneg hε (sq_nonneg _)).trans h
  have hh : ((1-s.ε)*x)^2 ≤ (Real.sqrt y)^2 := by
    rw [Real.sq_sqrt hy, mul_pow]
    exact (mul_le_mul_of_nonneg_right (show (1-s.ε)^2 ≤ 1-s.ε by
      nlinarith [s.εpos, s.εlt]) (sq_nonneg _)).trans h
  nlinarith only [hh, Real.sqrt_nonneg y]

theorem coeff_left (i : ℕ) (hi : i+1 ≤ g.H) :
    (1-s.ε)*s.r ≤ Real.sqrt (g.u i / g.u (i+1)) := by
  apply sqrt_bound
  have h := g.ratio_lower i 1 hi
  rw [pow_one] at h
  exact (mul_le_mul_of_nonneg_right (by linarith [s.εbase]) (sq_nonneg _)).trans h

theorem coeff_right (i : ℕ) (hi : i+1 ≤ g.H) :
    (1-s.ε)*Real.sqrt (1-s.r^2) ≤ Real.sqrt (1 - g.u i / g.u (i+1)) := by
  apply sqrt_bound
  rw [Real.sq_sqrt s.gap.le]
  exact g.ratio_gap i hi

end Mesh
end Transpose.Pulse
