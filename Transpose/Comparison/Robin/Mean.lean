module

public import Transpose.Scalar.Data
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Change of coordinate from a pair of shifted sigmoids to its midpoint. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin
namespace Mean

def R (δ p : ℝ) := (1+δ)*A p/B δ p
def ρ (δ : ℝ) := δ*(2+δ)/(1+δ)^2
def massLB (u s : ℝ) := (1-u-s)*(A u + A s + (1-s-u)^2/3)
def bracket (δ u s : ℝ) :=
  R δ u - (L δ s)^2 - ρ δ/3 * (2*R δ u + R δ s)^2
def cost (δ u s m : ℝ) :=
  (R δ s - R δ u)/R δ u * bracket δ u s - ρ δ*m

variable {δ p u s : ℝ}

theorem Apos (hp : 0 < p) (hp' : p < 1) : 0 < A p := mul_pos hp (sub_pos.mpr hp')
theorem Ale (p : ℝ) : A p ≤ 1/4 := by unfold A; nlinarith [sq_nonneg (p-1/2)]
theorem Aflip (p : ℝ) : A (1-p) = A p := by unfold A;ring

theorem Bge (hd : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1) : 1 ≤ B δ p := by
  unfold B
  linarith [mul_nonneg hd (Apos hp hp').le]
theorem Bpos (hd : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1) : 0 < B δ p :=
  lt_of_lt_of_le zero_lt_one (Bge hd hp hp')

theorem Lflip (hd : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1) :
    L δ (1-p) = 1-L δ p := by
  have hb := Bpos hd hp hp'
  unfold L
  rw [Aflip, show B δ (1-p) = B δ p by rw [B,B,Aflip]]
  field_simp
  unfold B;ring

theorem Lpos (hd : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1) : 0 < L δ p :=
  div_pos (add_pos_of_pos_of_nonneg hp (mul_nonneg hd (Apos hp hp').le)) (Bpos hd hp hp')

theorem Lone (hd : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1) : L δ p < 1 := by
  apply sub_pos.mp
  rw [←Lflip hd hp hp']
  exact Lpos hd (by linarith) (by linarith)

theorem Lhalf (hd : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1) :
    L δ p < 1/2 ↔ p < 1/2 := by
  unfold L
  rw [div_lt_iff₀ (Bpos hd hp hp')]
  unfold B
  constructor <;> intro h <;> linarith

theorem Lge (hd : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1/2) : p ≤ L δ p := by
  have hp1 : p < 1 := by linarith
  unfold L
  rw [le_div_iff₀ (Bpos hd hp hp1)]
  unfold B
  linarith only [mul_le_mul_of_nonneg_right hp'.le (mul_nonneg hd (Apos hp hp1).le)]

theorem Lmono (hd : 0 ≤ δ) (hu : 0 < u) (hus : u < s) (hs : s < 1) :
    L δ u < L δ s := by
  unfold L
  rw [div_lt_div_iff₀ (Bpos hd hu (hus.trans hs)) (Bpos hd (hu.trans hus) hs)]
  unfold B A
  have h := mul_nonneg hd (mul_nonneg (sub_nonneg.mpr hus.le)
    (show 0 ≤ (1-u)*(1-s)+u*s from add_nonneg
      (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hu.le (hu.trans hus).le)))
  linarith only [h,hus]

theorem Rpos (hd : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1) : 0 < R δ p :=
  div_pos (mul_pos (by positivity) (Apos hp hp')) (Bpos hd hp hp')

theorem Rle (hd : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1) : R δ p ≤ (1+δ)*A p :=
  div_le_self (mul_nonneg (by positivity) (Apos hp hp').le) (Bge hd hp hp')

theorem Rdiff (hd : 0 ≤ δ) (hu : 0 < u) (hu' : u < 1) (hs : 0 < s) (hs' : s < 1) :
    R δ s - R δ u = (1+δ)*(A s-A u)/(B δ s*B δ u) := by
  have hb := Bpos hd hu hu'
  have hb' := Bpos hd hs hs'
  unfold R;field_simp
  unfold B;ring

theorem Rratio (hd : 0 ≤ δ) (hu : 0 < u) (hu' : u < 1) (hs : 0 < s) (hs' : s < 1) :
    (R δ s-R δ u)/R δ u = (A s-A u)/(A u*B δ s) := by
  rw [Rdiff hd hu hu' hs hs',R]
  have ha := Apos hu hu'
  have hb := Bpos hd hu hu'
  have hb' := Bpos hd hs hs'
  field_simp

theorem rhoPos (hd : 0 ≤ δ) : 0 ≤ ρ δ := by unfold ρ;positivity

theorem ident (hd : 0 ≤ δ) (hp : 0 < p) (hp' : p < 1) :
    A (L δ p) = R δ p - ρ δ*(R δ p)^2 := by
  have hb := Bpos hd hp hp'
  unfold R ρ L
  conv_lhs => unfold A
  field_simp
  unfold B A;ring

theorem correction (hu : 0 ≤ u) (hs : 0 ≤ s) (hu1 : u ≤ 1/2) (hs1 : s ≤ 1/2) :
    1/3 ≤ A u + A s + (1-s-u)^2/3 := by
  unfold A
  nlinarith [mul_nonneg hu hs,mul_le_mul_of_nonneg_right hu1 hu,mul_le_mul_of_nonneg_right hs1 hs]

end Mean
end Transpose.Robin
