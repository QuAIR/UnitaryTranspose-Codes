module

public import Transpose.Pulse.Asymptotic
public import Transpose.Pulse.Sweep.Cut

@[expose] public section

/-! At each join, the projected prefix formula yields an explicit sequence
of known real rotations. Zero-input cells use the identity. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse
open Sweep

def carry (d : ℕ) (u w : ℕ → ℝ) (k : ℕ) :=
  Real.sqrt (mass w k - mass (out d u) k)

@[simp] theorem carry_zero (d : ℕ) (u w : ℕ → ℝ) : carry d u w 0 = 0 := by
  simp [carry]

theorem carry_end {d : ℕ} {u w : ℕ → ℝ} (hd : 1 ≤ d)
    (hu : mass u d = 1) (hw : mass w d = 1) : carry d u w d = 0 := by
  rw [carry, hw, Sweep.norm u hd, hu, sub_self, Real.sqrt_zero]

theorem carry_sq {d k : ℕ} {u w : ℕ → ℝ} (hd : 1 ≤ d)
    (hu : mass u d = 1) (hw : mass w d = 1) (hj : Join d u w) (hk : k ≤ d) :
    (carry d u w k)^2 = mass w k - mass (out d u) k := by
  apply Real.sq_sqrt
  apply sub_nonneg.mpr
  rcases hk.eq_or_lt with h | h
  · rw [h, Sweep.norm u hd, hu, hw]
  · simpa using (join_iff u w).mp hj (k+1) (by omega) h

theorem carry_balance {d z : ℕ} {u w : ℕ → ℝ}
    (hu : mass u d = 1) (hw : mass w d = 1) (hj : Join d u w)
    (hz : 1 ≤ z) (hd : z ≤ d) :
    (out d u z)^2 + (carry d u w z)^2 = (w z)^2 + (carry d u w (z-1))^2 := by
  have h₀ := hz.trans hd
  have hp (a : ℕ → ℝ) : mass a z = mass a (z-1) + (a z)^2 := by
    simpa only [Nat.sub_add_cancel hz] using mass_succ a (z-1)
  rw [carry_sq h₀ hu hw hj hd, carry_sq h₀ hu hw hj (by omega), hp w, hp (out d u)]
  ring

/-- A known rotation, independent of the queried unitary. -/
structure Rotation where
  c : ℝ
  s : ℝ
  unit : c^2+s^2 = 1

def Rotation.first (r : Rotation) (a b : ℝ) := r.c*a-r.s*b
def Rotation.second (r : Rotation) (a b : ℝ) := r.s*a+r.c*b

theorem rotate_eq {a b x y : ℝ} (h : a^2+b^2 = x^2+y^2) :
    ∃ r : Rotation, r.first a b = x ∧ r.second a b = y := by
  by_cases hz : a^2+b^2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨⟨1,0,by norm_num⟩, by simp [Rotation.first,ha,hb,hx],
      by simp [Rotation.second,ha,hb,hy]⟩
  have h₁ : ((a*x+b*y)/(a^2+b^2))^2 + ((a*y-b*x)/(a^2+b^2))^2 = 1 := by
    field_simp
    linear_combination -(a^2+b^2)*h
  refine ⟨⟨_,_,h₁⟩,?_,?_⟩
  · simp only [Rotation.first]
    field_simp
    ring
  · simp only [Rotation.second]
    field_simp
    ring

/-- Each scalar join is realizable by known rotations. The second
output at z is precisely the second input one tick later at z-1. -/
theorem route_join {d : ℕ} {u w : ℕ → ℝ} (hd : 1 ≤ d)
    (hu : mass u d = 1) (hw : mass w d = 1) (hj : Join d u w) :
    ∃ (a : ℕ → ℝ) (r : ℕ → Rotation), a d = 0 ∧ a 0 = 0 ∧
      ∀ z, 1 ≤ z → z ≤ d →
        (r z).first (out d u z) (a z) = w z ∧
        (r z).second (out d u z) (a z) = a (z-1) := by
  have hr (z : ℕ) : ∃ r : Rotation, 1 ≤ z → z ≤ d →
      r.first (out d u z) (carry d u w z) = w z ∧
      r.second (out d u z) (carry d u w z) = carry d u w (z-1) := by
    by_cases h : 1 ≤ z ∧ z ≤ d
    · obtain ⟨r,h₁,h₂⟩ := rotate_eq (carry_balance hu hw hj h.1 h.2)
      exact ⟨r,fun _ _ => ⟨h₁,h₂⟩⟩
    · exact ⟨⟨1,0,by norm_num⟩,fun hz hz' => (h ⟨hz,hz'⟩).elim⟩
  let r := fun z => Classical.choose (hr z)
  exact ⟨_,r,carry_end hd hu hw,carry_zero _ _ _,fun z => Classical.choose_spec (hr z)⟩

theorem atom_one {d x : ℕ} (hd : 1 ≤ d) (hx : 1 ≤ x) :
    atom d 1 x = if x = 1 then 1 else 0 := by
  by_cases h : x = 1
  · subst x
    have hp := Real.sqrt_pos.mpr (odds_pos (show 0 < 1 by decide) hd)
    rw [atom_first d le_rfl, Nat.sub_self, odds_zero, sub_zero, div_mul_cancel₀ _ hp.ne',
      ite_eq_left rfl]
  · rw [atom, ite_eq_right (by omega : ¬x ≤ 1), ite_eq_right h]

theorem atom_last {d : ℕ} (hd : 1 ≤ d) : out d (atom d d) d = 1 := by
  have hp := odds_pos hd (le_refl d)
  have h₁ := (first_block (v := atom d d) (le_refl d) (fun _ _ h => atom_first d h)).2
  have h₂ : out d (atom d d) d ^ 2 = 1 := by
    rw [last_sq, h₁, mul_pow, div_pow, Real.sq_sqrt hp.le]
    field_simp
  have h₃ : 0 ≤ out d (atom d d) d := by
    rw [out, v, col_accum _ (le_refl d), weight_last, mul_zero, sub_zero, accum, h₁]
    positivity
  nlinarith

theorem atom_last_profile {d x : ℕ} (hx : 1 ≤ x) (hd : x ≤ d) :
    out d (atom d d) x = if x = d then 1 else 0 := by
  rcases hd.eq_or_lt with h | h
  · rw [h, atom_last (hx.trans hd), ite_eq_left rfl]
  rw [ite_eq_right h.ne]
  have h₀ : mass (out d (atom d d)) (d-1) = 0 := by
    rw [cut _ (hx.trans hd) le_rfl, atom_exit (hx.trans hd) le_rfl]
  have hm := mass_mono (out d (atom d d)) (show x ≤ d-1 by omega)
  have he : mass (out d (atom d d)) x =
      mass (out d (atom d d)) (x-1) + (out d (atom d d) x)^2 := by
    simpa only [Nat.sub_add_cancel hx] using mass_succ (out d (atom d d)) (x-1)
  nlinarith [mass_nonneg (out d (atom d d)) (x-1)]

end Transpose.Pulse
