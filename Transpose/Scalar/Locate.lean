module

public import Transpose.Scalar.Edge0
public import Mathlib.Tactic.LinearCombination
public import Transpose.Scalar.Edge1

@[expose] public section

/-! The endpoint identity forces the fixed probe to lie in the excursion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Transpose.Robin.Large.Box

variable {I : Finset ℕ} {v : ℕ → ℝ} {δ a r : ℝ}

def E (a r : ℝ) := 5/3 - 5*a^2*(1-r+r^2)/9 - a + a*r
def B₁ (a r : ℝ) := 1/6 + (1+a)*(1+a*r)*(1-a^2*(1-r+r^2))/2
def N (a r : ℝ) := (1-r)*(2*r-a*(1+r^2))

theorem basic (ha : 0 ≤ a) (hA : a ≤ 43/50) (hr : 0 ≤ r) (hR : r ≤ 1) :
    0 < E a r ∧ 0 < B₁ a r := by
  have h : a^2*(1-r+r^2) ≤ a^2 :=
    mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  have he : 0 < 1 - a^2*(1-r+r^2) := by nlinarith
  unfold E B₁
  exact ⟨by nlinarith, by positivity⟩

theorem credit_eq (a r : ℝ) : credit a (a*r) = a*(1+r)*E a r/4 := by
  unfold credit E
  ring

theorem cost_eq (a r : ℝ) : cost a (a*r) = toll a r / (1-a^2) := by
  unfold cost toll
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem gap_nonpos (h : Data I v δ (left a) (left (a*r)))
    (ha : 0 < a) (hA : a ≤ 43/50) (hr : 0 < r) (hR : r < 1)
    (ht : δ * credit a (a*r) < cost a (a*r)) : gap a r ≤ 0 := by
  obtain ⟨he,hb⟩ := basic ha.le hA hr.le hR.le
  have hd : 0 < 1-a^2 := by nlinarith
  have hw : 0 < a*r := by positivity
  have hw' : a*r < a := mul_lt_of_lt_one_right ha hR
  have hZ : δ*((1-a^2)*E a r) < a^2*N a r := by
    rw [credit_eq,cost_eq,lt_div_iff₀ hd] at ht
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ a*(1+r) by positivity)
    unfold toll at ht
    unfold N
    linarith only [ht]
  have he0 := endpoint h ha hw (by linarith) (by linarith)
  rw [div_le_iff₀ (by positivity)] at he0
  have hf := add_le_add (f_rough ha.le le_rfl hA) (f_rough hw.le hw'.le hA)
  have hm := P_simple h.hd ha.le (show a ≤ 1 by linarith)
  have hi : a^2*(1-(1+a)*(1+a*r)*rough a*(1-r+r^2)) ≤ δ*B₁ a r := by
    apply le_of_mul_le_mul_left _ (show 0 < a*(1+r) by positivity)
    unfold B₁
    unfold e at he0
    linarith only [he0, mul_le_mul_of_nonneg_right hf (show 0 ≤ (1+a)*(1+a*r) by positivity),
      mul_le_mul_of_nonneg_right hm (show 0 ≤ a+a*r by positivity)]
  have hrough : (1-a^2)*rough a = (5-2*a^2)/15 := by
    unfold rough
    field_simp
  have htop := (mul_le_mul_of_nonneg_right hi (mul_pos hd he).le).trans
    (show δ*B₁ a r*((1-a^2)*E a r) ≤ a^2*N a r*B₁ a r by
      linarith only [mul_lt_mul_of_pos_right hZ hb])
  have hid : a^2*gap a r =
      a^2*(1-(1+a)*(1+a*r)*rough a*(1-r+r^2))*((1-a^2)*E a r) -
      a^2*N a r*B₁ a r := by
    unfold gap N B₁
    dsimp
    unfold E
    linear_combination a^2*(1+a)*(1+a*r)*(1-r+r^2)*(5/3 - 5*a^2*(1-r+r^2)/9 - a + a*r) * hrough
  exact nonpos_of_mul_nonpos_right (hid.trans_le (sub_nonpos.mpr htop)) (sq_pos_of_pos ha)

theorem locate (h : Data I v δ (left a) (left (a*r)))
    (ha : 0 < a) (hA : a ≤ 43/50) (hr : 0 < r) (hR : r < 1)
    (hw : a^2 < 2*(a*r)-(a*r)^2) (ht : δ*credit a (a*r) < cost a (a*r)) :
    1/2 < a ∧ 3/10 ≤ a*r := by
  have hn := gap_nonpos h ha hA hr hR ht
  have ha' : 1/2 < a := lt_of_not_ge fun h₀ => hn.not_gt (edge0 ha.le h₀ hr.le hR.le)
  refine ⟨ha',le_of_not_gt fun hw' => ?_⟩
  have hb : a ≤ 18/25 := by nlinarith [sq_nonneg (a*r-3/10)]
  exact hn.not_gt (edge1 ha'.le hb hr.le hR.le hw')

end Transpose.Robin.Large.Box
