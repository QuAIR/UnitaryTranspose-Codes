module

public import Transpose.Freeze.Kernel

@[expose] public section

/-! A single coherent operation at every site of a shortened sweep. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze
open Compiler Cells
variable {d : ℕ}

theorem bundle_step {J K J' K' O Oj Ok : Kernel d} {A Aj Ak X Y Z W B C : ℝ}
    (hz : 0 ≤ Z) (hw : 0 ≤ W)
    (hb : X + Y = Z + W) (hx : X * A = B + Z * (A-Aj)) (hy : Y * A = C + W * (A-Ak))
    (hj : Step (O + (A-Aj) • J) Oj) (hk : Step (O + (A-Ak) • K) Ok)
    (ha : Step (B • J + C • K) ((W*Ak) • J' + (Z*Aj) • K')) :
    Step (X • (O + A • J) + Y • (O + A • K))
      (W • (Ok + Ak • J') + Z • (Oj + Aj • K')) := by
  have h := (ha.add (hj.smul hz)).add (hk.smul hw)
  have he : X • (O + A • J) + Y • (O + A • K) =
      B • J + C • K + Z • (O + (A-Aj) • J) + W • (O + (A-Ak) • K) := by
    rw [smul_add, smul_add Y, smul_smul, smul_smul, hx, hy, add_add_add_comm,
      ← add_smul, hb]
    module
  rw [he, show W • (Ok + Ak • J') + Z • (Oj + Aj • K') =
      (W*Ak) • J' + (Z*Aj) • K' + Z • Oj + W • Ok by module]
  exact h

namespace History
variable {m : ℕ} (P : History d m) (R : Rules d) (N : ℕ)

theorem back_step {i t : ℕ} (hm : 1000 ≤ m) (hd : m < d) (hi : i < m) (ht : t < i)
    (y z : ℝ) :
    let A := P.available
    let X := needJ (Freeze.gap i t) (A i t) (A (i+1) t) y z / A i t
    let Y := needK (Freeze.gap i t) (A i t) (A i (t+1)) y z / A i t
    Step (X • P.left R N i t + Y • P.right R N i t)
      ((y^2 / A i (t+1)) • P.left R N i (t+1) + (z^2 / A (i+1) t) • P.right R N (i+1) t) := by
  have ha := (P.reserve hm).pos i hi.le t ht.le
  have hj := (P.reserve hm).pos (i+1) hi t (by omega)
  have hk := (P.reserve hm).pos i hi.le (t+1) ht
  have hg := gap_ge ht.le
  have he := need_sum (Aj := P.available (i+1) t) (Ak := P.available i (t+1)) hg ha y z
  rw [add_div, add_comm (y^2 / _)] at he
  have hh := P.pair_step R N (by omega) hd hi.le ht
    (backJ (Freeze.gap i t) y z) (backK (Freeze.gap i t) y z)
  rw [(back_spec hg y z).1, (back_spec hg y z).2] at hh
  dsimp only
  apply bundle_step (B := backJ (Freeze.gap i t) y z ^ 2) (C := backK (Freeze.gap i t) y z ^ 2)
    (by positivity) (by positivity) he _ _ (P.pay_front R N (by omega) hd hi ht.le)
    (P.pay_back R N (by omega) hd hi.le ht)
  · rw [div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ hj.ne']
    exact hh
  · rw [div_mul_cancel₀ _ ha.ne', needJ, tax]
    field_simp
  · rw [div_mul_cancel₀ _ ha.ne', needK, tax]
    field_simp

end History

theorem combine_steps {J K J' K' : Kernel d} {a b c e f g j k : ℝ}
    (h : Step (a • J + b • K) (c • J' + e • K'))
    (h' : Step (f • J + g • K) (j • J' + k • K')) :
    Step ((a+f) • J + (b+g) • K) ((c+j) • J' + (e+k) • K') := by
  rw [add_smul, add_smul, add_smul, add_smul, add_add_add_comm,
    add_add_add_comm (c • J')]
  exact h.add h'

namespace Sweep
variable {m : ℕ} (W : Sweep m)

theorem hMass_last {i : ℕ} (hi : i < m) (A : Grid) (C : ℝ) :
    W.hMass A C i (i+1) = 0 := by simp [hMass, W.boundary i hi]

theorem vMass_first {i : ℕ} (hi : i < m) (A : Grid) (C : ℝ) :
    W.vMass A C i i = 0 := by
  unfold vMass
  rw [W.excess_step A C hi le_rfl]
  simp [extraK, W.V_diag hi, W.boundary i hi, c, s]

theorem hMass_nn {i t : ℕ} {A : Grid} {C δ : ℝ} (ha : Reserve m δ A)
    (hc : 0 ≤ C) (hi : i ≤ m) (ht : t ≤ i) : 0 ≤ W.hMass A C i t :=
  div_nonneg (add_nonneg (mul_nonneg hc (sq_nonneg _)) (W.excess_nonneg ha hc i t).1)
    (ha.pos i hi t ht).le


/-- Every active cell consists of three orthogonal route flags, except
on the diagonal where only one direction is legal. -/
theorem cell {i t : ℕ} {C : ℝ} (hc : 0 ≤ C) (P : History d m) (R : Rules d) (N : ℕ)
    (hm : 1000 ≤ m) (hd : m < d) (hi : i < m) (ht : t ≤ i) :
    let X := W.hMass P.available C
    let Y := W.vMass P.available C
    Step (X i t • P.left R N i t + Y i t • P.right R N i t)
      (X i (t+1) • P.left R N i (t+1) + Y (i+1) t • P.right R N (i+1) t) := by
  have ha := P.reserve hm
  dsimp only
  rcases ht.eq_or_lt with h|ht
  · subst t
    have he := W.local_budget ha C hi le_rfl
    rw [W.hMass_last hi, W.vMass_first hi, zero_add, add_zero] at he
    rw [W.hMass_last hi, W.vMass_first hi, zero_smul, zero_smul, add_zero, zero_add, ← he]
    have hh := pay_active (ha.pos (i+1) hi i (by omega)).le
      (P.pay_front R N (by omega) hd hi le_rfl) (P.diagonal_step R N (by omega) hd hi)
    exact hh.smul (W.hMass_nn ha hc hi.le le_rfl)
  let u := (W.excess P.available C i (t+1)).1
  let v := (W.excess P.available C (i+1) t).2
  have hu : 0 ≤ u := (W.excess_nonneg ha hc _ _).1
  have hv : 0 ≤ v := (W.excess_nonneg ha hc _ _).2
  let b := P.back_step R N hm hd hi ht
  have hh := combine_steps (combine_steps
    (b (Real.sqrt C * W.H i (t+1)) (Real.sqrt C * W.V (i+1) t))
    (b (Real.sqrt u) 0)) (b 0 (Real.sqrt v))
  obtain ⟨hj, hk⟩ := flagged hc hu hv (Freeze.gap i t) (P.available i t)
    (P.available (i+1) t) (P.available i (t+1)) (W.H i (t+1)) (W.V (i+1) t)
  unfold hMass vMass
  rw [W.rotJ i hi t ht.le, W.rotK i hi t ht.le, W.excess_step P.available C hi ht.le]
  dsimp only
  rw [hj, hk]
  simp only [← add_div, mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hu, Real.sq_sqrt hv,
    zero_pow (by decide : 2 ≠ 0), add_zero] at hh
  exact hh

end Sweep
end Transpose.Freeze
