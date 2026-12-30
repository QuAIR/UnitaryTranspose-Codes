module

public import Transpose.Pulse.Window

@[expose] public section

/-! Physical knots on the odds scale. All rounding estimates hold at integer
indices. No assumption of a continuum limit is needed. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse

def odds (d k : ℕ) := (k:ℝ) / ((d:ℝ)+1-k)

theorem odds_den {d k : ℕ} (h : k ≤ d) : 0 < (d:ℝ)+1-k := by
  have hk : (k:ℝ) ≤ d := by exact_mod_cast h
  linarith

@[simp] theorem odds_zero (d : ℕ) : odds d 0 = 0 := by simp [odds]

theorem odds_pos {d k : ℕ} (hk : 0 < k) (hkd : k ≤ d) : 0 < odds d k :=
  div_pos (by positivity) (odds_den hkd)

theorem odds_lt {d i j : ℕ} (hij : i < j) (hjd : j ≤ d) : odds d i < odds d j := by
  rw [odds, odds, div_lt_div_iff₀ (odds_den (hij.le.trans hjd)) (odds_den hjd)]
  have h : (i:ℝ) < j := by exact_mod_cast hij
  nlinarith [mul_pos (show 0 < (d:ℝ)+1 by positivity) (sub_pos.mpr h)]

theorem odds_le {d i j : ℕ} (hij : i ≤ j) (hjd : j ≤ d) : odds d i ≤ odds d j := by
  rcases hij.eq_or_lt with h | h
  · rw [h]
  · exact (odds_lt h hjd).le

def knot (d : ℕ) (T : ℝ) := ⌊((d:ℝ)+1)*T/(1+T)⌋₊

theorem knot_le {d : ℕ} {T : ℝ} (ht : 0 < T) :
    (knot d T:ℝ)*(1+T) ≤ ((d:ℝ)+1)*T :=
  (le_div_iff₀ (by positivity : 0 < 1+T)).mp (Nat.floor_le (by positivity))

theorem knot_lt {d : ℕ} {T : ℝ} (ht : 0 < T) :
    ((d:ℝ)+1)*T < ((knot d T:ℝ)+1)*(1+T) :=
  (div_lt_iff₀ (by positivity : 0 < 1+T)).mp (Nat.lt_floor_add_one _)

theorem knot_le_dim {d : ℕ} {T : ℝ} (ht : 0 < T) : knot d T ≤ d := by
  have h : (knot d T:ℝ) < (d:ℝ)+1 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 1+T by positivity)
    linarith [knot_le (d := d) ht, Nat.cast_nonneg (α := ℝ) d]
  have h' : knot d T < d+1 := by exact_mod_cast h
  omega

theorem round_upper {d : ℕ} {T : ℝ} (ht : 0 < T) : odds d (knot d T) ≤ T := by
  rw [odds, div_le_iff₀ (odds_den (knot_le_dim ht))]
  linarith [knot_le (d := d) ht]

/-- A floor changes each target odds value by at most the prescribed relative
error, even at the two endpoints of the allowed range. -/
theorem round_lower {d : ℕ} {K T : ℝ} (hk : 0 < K) (hkd : K ≤ d)
    (hd : 0 < (d:ℝ)) (ht : 0 < T) (hl : K/d ≤ T) (hu : T ≤ (d:ℝ)/K) :
    (1-4/K)*T ≤ odds d (knot d T) := by
  rw [div_le_iff₀ hd] at hl
  rw [le_div_iff₀ hk] at hu
  have hh : K*(1+T)^2 ≤ 4*T*((d:ℝ)+1) := by
    linarith [mul_le_mul_of_nonneg_left hu ht.le, mul_le_mul_of_nonneg_left hkd ht.le]
  have hx : K*(1+T) ≤ 4*T*((d:ℝ)+1-(knot d T:ℝ)) := by
    apply le_of_mul_le_mul_right _ (show 0 < 1+T by positivity)
    linarith [mul_le_mul_of_nonneg_left (knot_le (d := d) ht) ht.le]
  rw [odds, le_div_iff₀ (odds_den (knot_le_dim ht))]
  field_simp
  linarith [mul_le_mul_of_nonneg_left (knot_lt (d := d) ht).le hk.le]

namespace Shape
variable (s : Shape)

def ρ : ℝ := 1 / s.r^2
def K : ℝ := 1073741824*((s.J:ℝ)+s.L)*s.L^2
def ε : ℝ := 8*(s.L:ℝ)/s.K

theorem rho_gt : 1 < s.ρ := by
  rw [ρ, lt_div_iff₀ (pow_pos s.ramp.pos _)]
  linarith [s.gap]

theorem rho_pos : 0 < s.ρ := zero_lt_one.trans s.rho_gt

theorem Klinear : 1073741824*(s.L:ℝ) ≤ s.K := by
  have hl : 1 ≤ (s.L:ℝ) := by linarith [s.ramp.length]
  have ha : (s.L:ℝ) ≤ (s.J:ℝ)+s.L := le_add_of_nonneg_left (by positivity)
  have hb := mul_le_mul ha (one_le_pow₀ hl (n := 2)) zero_le_one (by positivity)
  unfold K
  linarith

theorem Kmin : 1073741824 ≤ s.K := by linarith [s.Klinear, s.ramp.length]
theorem Kpos : 0 < s.K := by linarith [s.Kmin]

theorem εpos : 0 < s.ε := div_pos (mul_pos (by norm_num) s.Lpos) s.Kpos

theorem εlt : s.ε < 1 := by
  rw [ε, div_lt_iff₀ s.Kpos]
  linarith [s.Klinear, s.ramp.length]

theorem εbase : 4/s.K ≤ s.ε := by
  unfold ε
  exact div_le_div_of_nonneg_right (by linarith [s.ramp.length]) s.Kpos.le

theorem εgap : 8/s.K ≤ s.ε*(1-s.r^2) := by
  have h := mul_le_mul_of_nonneg_left s.gap_lower s.εpos.le
  have eq : 8/s.K = s.ε * (1/(s.L:ℝ)) := by
    have hL := s.Lpos
    unfold ε
    field_simp
  exact eq.le.trans h

theorem εbudget :
    2*((s.J:ℝ)+s.S)*s.ε + 1024/s.K ≤ 1/131072/(s.L:ℝ) := by
  have hp := s.Kpos
  have hl := s.Lpos
  have hs : (s.S:ℝ) ≤ s.L := by exact_mod_cast (show s.S ≤ s.L by have := s.S_succ; omega)
  have hd : (s.J:ℝ)+s.S ≤ (s.J:ℝ)+s.L := by linarith
  have ht := mul_le_mul_of_nonneg_right hd (sq_nonneg (s.L:ℝ))
  have hu := s.Klinear
  unfold ε
  field_simp
  unfold K at *
  linarith

end Shape
end Transpose.Pulse
