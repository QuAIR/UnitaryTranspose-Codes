module

public import Transpose.Scalar.Data
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Transpose.Robin.Large
open Real
variable {I : Finset ℕ} {v : ℕ → ℝ} {δ u s p x w z : ℝ}

def left (x : ℝ) := (1-x)/2
def right (x : ℝ) := (1+x)/2
def f (x : ℝ) := log ((1+x)/(1-x))/2 - x
def e (x : ℝ) := x*(1-x^2)/2
def cost (x w : ℝ) := (x^2-w^2)*(2*w-w^2-x^2)/(4*(1-x^2))
def credit (x w : ℝ) := 5/36*(3*x-x^3+3*w-w^3) - (x^2-w^2)/4
def proj (x z : ℝ) := (1-x)*(1-z)/(2*(x+z))

theorem target (x w : ℝ) : T (left x) (left w) = cost x w := by
  unfold T A left cost
  rw [show (1-x)/2*(1-(1-x)/2) = (1-x^2)/4 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem correction (x w : ℝ) : κ (left x) (left w) = credit x w := by
  unfold κ A left credit
  ring

theorem k_right (x z : ℝ) : k (left x) (right z) = proj x z := by
  unfold k left right proj
  rw [show (1+z)/2 - (1-x)/2 = (x+z)/2 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem right_eq (z : ℝ) : right z = 1 - left z := by unfold right left; ring

theorem data_ranges (h : Data I v δ (left x) (left w)) (u0 : 7/100 ≤ left x) :
    0 < w ∧ w < x ∧ x ≤ 43/50 ∧ x^2 < 2*w-w^2 := by
  have hs := h.hs
  have hw := h.hus
  unfold left A at *
  refine ⟨?_, by linarith, by linarith, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg w]

theorem F_flip (δ x : ℝ) : F δ (left x) = - F δ (right x) := by
  have h1 : left x = 1 - right x := by unfold left right; ring
  have h2 : 1-left x = right x := by linarith
  have hh : B δ (left x) = B δ (right x) := by unfold B A left right; ring
  unfold F
  have hf : log ((1-right x)/right x) = -log (right x/(1-right x)) := by
    rw [← inv_div, log_inv]
  rw [hh, h2, h1, hf]
  ring

theorem F_bound (hd : 0 ≤ δ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    F δ (right x) ≤ f x + δ * e x := by
  have hB : B δ (right x) = 1 + δ*(1-x^2)/2 := by unfold B A right; ring
  have h01 : 0 ≤ 1-x^2 := by nlinarith
  have hB' : 0 < 1 + δ*(1-x^2)/2 := by positivity
  have hr : right x / (1-right x) = (1+x)/(1-x) := by
    unfold right
    rw [show 1-(1+x)/2=(1-x)/2 by ring]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  unfold F f e
  rw [hr,hB]
  unfold right
  field_simp
  linarith only [show 0 ≤ x*(δ*(1-x^2))^2 by positivity]

theorem F_diff (hd : 0 ≤ δ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    F δ (right z) - F δ (left x) ≤ f x + f z + δ * (e x + e z) := by
  rw [F_flip]
  linarith only [F_bound hd hx hx', F_bound hd hz hz']

theorem denom_pos (hd : 0 ≤ δ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 < B δ (left x) := by
  have h : 0 ≤ left x := by unfold left; linarith
  have hh : 0 ≤ 1 - left x := by unfold left; linarith
  unfold B A
  positivity

theorem mass_diff (hd : 0 ≤ δ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    2*P δ (left x) - x^2 =
      (δ*(1-x^2)*(1-3*x^2)/2+δ^2*(1-x^2)^3/4)/B δ (left x)^2 := by
  have hb := denom_pos hd hx hx'
  unfold P
  field_simp
  unfold B A left
  ring

theorem P_simple (hd : 0 ≤ δ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x^2 - δ/6 ≤ 2*P δ (left x) := by
  have hb := denom_pos hd hx hx'
  have hh : 1 ≤ B δ (left x) := by
    unfold B A left
    nlinarith [mul_nonneg hd (show 0 ≤ 1-x^2 by nlinarith)]
  have bound : -δ/6 ≤ 2*P δ (left x) - x^2 := by
    rw [mass_diff hd hx hx']
    apply (le_div_iff₀ (sq_pos_of_pos hb)).2
    have hs := mul_nonneg hd (show 0 ≤ B δ (left x)^2 - 1 by nlinarith)
    linarith only [hs,mul_nonneg hd (sq_nonneg (3*x^2-2)),mul_nonneg (sq_nonneg δ) (pow_nonneg (show 0 ≤ 1-x^2 by nlinarith) 3)]
  linarith

theorem P_small (hd : 0 ≤ δ) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    x^2 ≤ 2*P δ (left x) := by
  rw [← sub_nonneg, mass_diff hd hx (by linarith)]
  have h1 : 0 ≤ 1-x^2 := by nlinarith
  have h2 : 0 ≤ 1-3*x^2 := by nlinarith
  positivity

theorem P_sharp (hd : 0 ≤ δ) (hx : 31/50 ≤ x) (hx' : x ≤ 1) :
    x^2/2 - δ*(1-x^2)*(3*x^2-1)/4 ≤ P δ (left x) := by
  have hb := denom_pos hd (by linarith : 0 ≤ x) hx'
  have hh : 1 ≤ B δ (left x) := by
    unfold B A left
    nlinarith [mul_nonneg hd (show 0 ≤ 1-x^2 by nlinarith)]
  have bound : -δ*(1-x^2)*(3*x^2-1)/2 ≤ 2*P δ (left x) - x^2 := by
    rw [mass_diff hd (by linarith) hx']
    apply (le_div_iff₀ (sq_pos_of_pos hb)).2
    have hz : 0 ≤ δ*(1-x^2)*(3*x^2-1)*(B δ (left x)^2 - 1) := by
      have h0 : 0 ≤ 1-x^2 := by nlinarith
      have h1 : 0 ≤ 3*x^2-1 := by nlinarith
      have h2 : 0 ≤ B δ (left x)^2 - 1 := by nlinarith
      positivity
    linarith only [hz,mul_nonneg (sq_nonneg δ) (pow_nonneg (show 0 ≤ 1-x^2 by nlinarith) 3)]
  linarith

theorem Q_simple (hd : 0 ≤ δ) (hd' : δ ≤ 1/8) (hx : 1/2 ≤ x) (hx' : x ≤ 1) :
    Q δ (left x) ≤ x*(1+x-x^2)/4 := by
  have hl : 0 ≤ left x := by unfold left; linarith
  have hl' : left x ≤ 1/4 := by unfold left; linarith
  have ha : 0 ≤ A (left x) := mul_nonneg hl (by linarith)
  have ha' : A (left x) ≤ 1/4 := by unfold A; nlinarith [sq_nonneg (left x-1/2)]
  have hb := denom_pos hd (by linarith : 0 ≤ x) hx'
  have hL : left x ≤ L δ (left x) := by
    unfold L
    apply (le_div_iff₀ hb).2
    unfold B
    linarith only [mul_nonneg (mul_nonneg hd ha) (show 0 ≤ 1-2*left x by linarith)]
  have hL' : L δ (left x) ≤ 1/3 := by
    unfold L
    apply (div_le_iff₀ hb).2
    unfold B
    nlinarith
  have hL0 : 0 ≤ L δ (left x) := by linarith
  have q3 : 0 ≤ (1-3*L δ (left x)) * (δ*(2+δ)*A (left x)^2/B δ (left x)^2) := by
    have h : 0 ≤ 1-3*L δ (left x) := by linarith
    positivity
  have q4 : 0 ≤ L δ (left x)+left x-L δ (left x)^2 -
      L δ (left x)*left x-left x^2 := by nlinarith
  unfold Q
  have hh : 1/4 - 2*(left x)^2*(1-left x) = x*(1+x-x^2)/4 := by unfold left; ring
  linarith only [q3,hh,mul_nonneg (sub_nonneg.mpr hL) q4]

theorem Jensen (h : Data I v δ u s) {t b : ℝ} (ht : 0 < t) :
    2*b*P δ u-b^2*(Q δ u+t*P δ u) ≤ X I v t := by
  calc
    _ ≤ 2*b*(∑ i ∈ I, W v i)-b^2*((∑ i ∈ I, W v i*v i)+t*(∑ i ∈ I, W v i)) := by
      rw [h.mass]
      linarith only [mul_le_mul_of_nonneg_left h.moment (sq_nonneg b)]
    _ ≤ _ := by
      unfold X
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hv,hv'⟩ := h.hv i hi
      have hw : 0 ≤ W v i := mul_nonneg hv.le (by linarith)
      apply (le_div_iff₀ (show 0 < v i+t by positivity)).2
      linarith only [mul_nonneg hw (sq_nonneg (1-b*(v i+t)))]

theorem X_simple (h : Data I v δ u s) {t : ℝ} (ht : 0 < t) :
    P δ u/(1+t) ≤ X I v t := by
  rw [← h.mass,div_eq_mul_inv,Finset.sum_mul]
  unfold X
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hv,hv'⟩ := h.hv i hi
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (show 0 ≤ W v i from mul_nonneg hv.le (by linarith))
    (by positivity) (by linarith)

theorem endpoint (h : Data I v δ (left x) (left w)) (hx : 0 < x)
    (hw : 0 < w) (hx' : x < 1) (hw' : w < 1) :
    (2*P δ (left x)) * (x+w) / ((1+x)*(1+w))
      ≤ f x + f w + δ*(e x + e w) := by
  have hh := h.endpt
  rw [← right_eq] at hh
  unfold D at hh
  rw [k_right] at hh
  have h1 : 0 < 1-x := by linarith
  have h2 : 0 < 1-w := by linarith
  have hp : 0 < proj x w := by unfold proj; positivity
  have h3 : P δ (left x)/(1+proj x w) =
      (2*P δ (left x)) * (x+w)/((1+x)*(1+w)) := by
    unfold proj
    field_simp
    ring
  rw [←h3]
  linarith only [X_simple h hp, hh,F_diff h.hd hx.le hx'.le hw.le hw'.le]

end Transpose.Robin.Large
