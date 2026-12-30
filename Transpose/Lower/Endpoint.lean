module

public import Transpose.Lower.Dual

@[expose] public section

/-! Seed and terminal estimates on the bounded cube. The growth of the
number of columns does not affect the coordinate sum, and the payment
for the whole clock is at most 17 at every reachable terminal diagram. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Lower.Large
open Cells LowFree Real Finset
variable {d q i : ℕ} {h : Columns} {c : ℝ} (H : Large d)
include H

theorem position_nonneg (hi : h i ≤ d) : 0 ≤ position d h i := by
  let x := clippedCoord d h i
  have hx : 2 ≤ x := H.margin_ge.trans (H.coord_ge hi)
  have hr := cap_pos H.pos H.log_le 3
  have hp : 0 < x := by linarith
  have hw : 1+x/cap d 3 ≤ x := by
    have hy : 2 ≤ cap d 3 := H.margin_ge.trans H.margin_cap
    have hh : x/cap d 3 ≤ x-1 := (div_le_iff₀ hr).mpr (by nlinarith)
    linarith
  exact Real.log_nonneg ((one_le_div (by positivity : 0 < 1+x/cap d 3)).mpr hw)

theorem position_upper (hi : h i ≤ d) : position d h i ≤ log d := by
  let x := clippedCoord d h i
  have hx := H.coord_pos hi
  have hr := cap_pos H.pos H.log_le 3
  have hy := div_le_self hx.le (le_add_of_nonneg_right (div_pos hx hr).le :
    1 ≤ 1 + x/cap d 3)
  have hw : x ≤ M d := min_le_right _ _
  exact Real.log_le_log (by unfold x; positivity : 0 < x/(1+x/cap d 3))
    (hy.trans (hw.trans (M_lt H.pos H.log_le).le))

theorem position_cube (hi : h i ≤ d) : |position d h i| ≤ 2*log d := by
  rw [abs_of_nonneg (H.position_nonneg hi)]
  linarith only [H.position_upper hi,H.lp]

theorem position_cube_grow {j : ℕ} (v : Valid d h) (hj : h j < d) (i : ℕ) :
    |position d (grow h j) i| ≤ 2*log d :=
  H.position_cube (increment_height v hj i)

theorem free_width (hq : (q:ℝ) ≤ scale d) : (count d q:ℝ)+1 ≤ 2*log d := by
  linarith only [count_log H.pos H.log_le hq,H.hl]

theorem position_seed : position d (seed d) 0 ≤ log (margin d) + 1 := by
  have he : (d:ℝ) + margin d + ct (seed d) 0 = margin d + 1 := by
    simp only [ct,seed,ite_true,Nat.cast_zero,Nat.cast_sub (show 1 ≤ d from H.pos),Nat.cast_one]
    ring
  have hx := H.coord_pos (h := seed d) (i := 0) (by simp [seed])
  have hr := cap_pos H.pos H.log_le 3
  refine le_trans (Real.log_le_log (by positivity :
    0 < clippedCoord d (seed d) 0 / (1+clippedCoord d (seed d) 0/cap d 3)) ?_) H.log_successor
  refine (div_le_self hx.le (le_add_of_nonneg_right (div_pos hx hr).le)).trans ?_
  rw [← he]
  exact min_le_left _ _

theorem initial (S : CubeSmooth c (2*log d)) (hq : (q:ℝ) ≤ scale d) :
    adjusted S d q (seed d) 0 ≤ log (margin d) + 33 := by
  have hv : ∀ i, seed d i ≤ d := by intro i; unfold seed; split <;> omega
  have hi : potential S d q (seed d) 0 ≤ position d (seed d) 0 := by
    simpa only [potential,index,Nat.zero_min] using
      (S.high (position d (seed d)) (index_le d q 0) (fun k _ => H.position_cube (hv k)))
  have hu : total d q (seed d) ≤ ((count d q:ℝ)+1)*log d := by
    refine (sum_le_sum (s := range (count d q + 1)) (f := position d (seed d))
      (g := fun _ => log d) (fun k _ => H.position_upper (hv k))).trans ?_
    simp
  have hn := H.free_width hq
  have ht : 0 ≤ credit d * clock q (seed d) :=
    mul_nonneg H.credit_pos.le (by unfold clock; positivity)
  have hw : eps d * (total d q (seed d) - credit d * clock q (seed d)) ≤ 2 := by
    unfold eps
    rw [← mul_div_right_comm,div_le_iff₀ (pow_pos H.lp 2)]
    linarith only [hu,ht,mul_le_mul_of_nonneg_right hn H.lp.le]
  unfold adjusted
  linarith only [hi,H.position_seed,hw]

theorem time_charge (hq : (q:ℝ) ≤ scale d) (v : Level d q h) :
    16*eps d*(credit d * clock q h) ≤ 17 := by
  have ht : clock q h ≤ d + (q:ℝ) := by
    rw [clock,← Nat.cast_sum,sum_range_succ,v.width,Nat.add_zero,v.size]
    exact_mod_cast (by omega : d-1+q ≤ d+q)
  have hl := H.lp
  have hd := H.real_pos
  have hw : clock q h / d ≤ 1 + log d := by
    rw [div_le_iff₀ hd]
    unfold scale at hq
    linarith only [ht,hq]
  have he : log d * clock q h / d ≤ log d * (1+log d) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw hl.le
  calc
    _ = 16 * (log d * clock q h / d) / (log d)^2 := by unfold credit eps; ring
    _ ≤ 17 := by
      rw [div_le_iff₀ (pow_pos hl 2)]
      linarith only [he,mul_le_mul_of_nonneg_right H.hl hl.le,sq_nonneg (log d)]

theorem final (S : CubeSmooth c (2*log d)) (hq : (q:ℝ) ≤ scale d) (v : Level d q h) (i : ℕ) :
    min (log ((d:ℝ) + margin d + ct h i)) (log (cap d 3)) -
      (c*((count d q:ℝ)+1) + 18) ≤ adjusted S d q h i := by
  have hs := S.low (position d h) (index_le d q i) (fun k _ => H.position_cube (v.le k))
  rw [H.position_index (le_refl q) v i] at hs
  have hp := log_squeeze (content_pos v.toValid i H.margin_pos)
    (cap_pos H.pos H.log_le 3) (cap_le_M H.pos H.log_le (by decide))
  change _ ≤ position d h i at hp
  have hu : 0 ≤ total d q h := sum_nonneg (fun k _ => H.position_nonneg (v.le k))
  change _ ≤ potential S d q h i at hs
  unfold adjusted
  linarith only [hs,hp,H.time_charge hq v,mul_nonneg H.ep.le hu]

end Transpose.Lower.Large
