module

public import Transpose.Pulse.Cut
public import Transpose.Pulse.Prefix

@[expose] public section

/-! The actual unnormalized input and its cumulative mass and overlap at
all knots, including those in the zero tail. -/
noncomputable section
set_option autoImplicit false
open Finset
namespace Transpose.Pulse
namespace Mesh
variable {s : Shape} (g : Mesh s)

def coeff (m j : ℕ) :=
  s.B (s.L+j+1) / Real.sqrt (g.u (m+j+1) - g.u (m+j))

def raw (m x : ℕ) : ℝ :=
  (if x ≤ g.a m then 1 / Real.sqrt (g.u m)
   else ∑ j ∈ range s.J, if g.a (m+j) < x ∧ x ≤ g.a (m+j+1) then g.coeff m j else 0)
  * Real.sqrt (odds g.d x - odds g.d (x-1))

theorem raw_first {m x : ℕ} (h : x ≤ g.a m) :
    g.raw m x = 1 / Real.sqrt (g.u m) * Real.sqrt (odds g.d x - odds g.d (x-1)) := by
  rw [raw, ite_eq_left h]

theorem raw_tail {m x : ℕ} (hm : m+s.J ≤ g.H) (h : g.a (m+s.J) < x) :
    g.raw m x = 0 := by
  have hh := (g.ale (show m ≤ m+s.J by omega) hm).trans_lt h
  rw [raw, ite_eq_right hh.not_ge, sum_eq_zero]
  · ring
  · intro j hj
    have hj' := mem_range.mp hj
    have h' := (g.ale (show m+j+1 ≤ m+s.J by omega) hm).trans_lt h
    exact ite_eq_right (fun hz => h'.not_ge hz.2)

theorem raw_block {m j x : ℕ} (hm : m+s.J ≤ g.H) (hj : m+j+1 ≤ g.H)
    (hl : g.a (m+j) < x) (hu : x ≤ g.a (m+j+1)) :
    g.raw m x = g.coeff m j * Real.sqrt (odds g.d x - odds g.d (x-1)) := by
  by_cases h : j < s.J
  · have hh := (g.ale (show m ≤ m+j by omega) (by omega)).trans_lt hl
    rw [raw, ite_eq_right hh.not_ge, sum_eq_single j, ite_eq_left ⟨hl,hu⟩]
    · intro i hi hij
      have hi' := mem_range.mp hi
      apply ite_eq_right
      rintro ⟨hl',hu'⟩
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact hl.not_ge (hu'.trans (g.ale (by omega) (by omega)))
      · exact hl'.not_ge (hu.trans (g.ale (by omega) (by omega)))
    · exact fun hx => (hx (mem_range.mpr h)).elim
  · have h' := (g.ale (show m+s.J ≤ m+j by omega) (by omega)).trans_lt hl
    rw [g.raw_tail hm h', coeff, s.Btail _ (by omega)]
    ring

private theorem next_mass {u v : ℝ} (h : u < v) (b : ℝ) :
    (b / Real.sqrt (v-u))^2 * (v-u) = b^2 := by
  have he := sub_pos.mpr h
  rw [div_pow, Real.sq_sqrt he.le, div_mul_cancel₀ _ he.ne']

private theorem next_moment {u v : ℝ} (hu : 0 < u) (h : u < v) (b e : ℝ) :
    Real.sqrt u * e + b / Real.sqrt (v-u) * (v-u) =
      Real.sqrt v * (Real.sqrt (u/v)*e + Real.sqrt (1-u/v)*b) := by
  have hv := hu.trans h
  have he := sub_pos.mpr h
  have hp := Real.sqrt_pos.mpr he
  have hq := Real.sqrt_pos.mpr hv
  rw [show 1-u/v = (v-u)/v by field_simp,
    Real.sqrt_div hu.le, Real.sqrt_div he.le]
  field_simp
  nlinarith only [congrArg (fun a : ℝ => b*a) (Real.sq_sqrt he.le)]

theorem raw_first_sums {m x : ℕ} (hm : m ≤ g.H) (hx : x ≤ g.a m) :
    mass (g.raw m) x = odds g.d x / g.u m ∧
    moment g.d (g.raw m) x = odds g.d x / Real.sqrt (g.u m) := by
  obtain ⟨hmass,hmom⟩ := first_block (hx.trans (g.ad m))
    (v := g.raw m) (c := 1 / Real.sqrt (g.u m))
    (fun _ _ h => g.raw_first (h.trans hx))
  rw [hmass, hmom, div_pow, Real.sq_sqrt (g.upos _ hm).le]
  constructor <;> ring

theorem raw_sums (m j : ℕ) (hm : m+s.J ≤ g.H) (hj : m+j ≤ g.H) :
    mass (g.raw m) (g.a (m+j)) = s.A (s.L+j) ∧
    moment g.d (g.raw m) (g.a (m+j)) = Real.sqrt (g.u (m+j)) * g.E m j := by
  induction j with
  | zero =>
    obtain ⟨hx,hy⟩ := g.raw_first_sums (m := m) (by omega) le_rfl
    have hp := g.upos m (by omega)
    have hq := Real.sqrt_pos.mpr hp
    rw [Nat.add_zero, Nat.add_zero, s.Astart, E, hx, hy, mul_one]
    constructor
    · exact div_self hp.ne'
    · rw [div_eq_iff hq.ne', ← sq, Real.sq_sqrt hp.le]
      rfl
  | succ j ih =>
    have hj' : m+j+1 ≤ g.H := hj
    obtain ⟨hx,hy⟩ := ih (by omega)
    obtain ⟨hu,hv⟩ := block (g.astep _ hj').le (g.ad _)
      (v := g.raw m) (c := g.coeff m j) (fun _ hl hh => g.raw_block hm hj' hl hh)
    change mass _ _ = _ + _ * (g.u (m+j+1) - g.u (m+j)) at hu
    change moment _ _ _ = _ + _ * (g.u (m+j+1) - g.u (m+j)) at hv
    rw [← Nat.add_assoc m, ← Nat.add_assoc s.L, hu, hv, hx, hy, Shape.A, E, coeff]
    exact ⟨congrArg (_ + ·) (next_mass (g.ustep _ hj') _),
      next_moment (g.upos _ (by omega)) (g.ustep _ hj') _ _⟩

theorem raw_exit (m j : ℕ) (hm : m+s.J ≤ g.H) (hj : m+j ≤ g.H) :
    exitMass g.d (g.raw m) (g.a (m+j)) = g.cut m j := by
  obtain ⟨hx,hy⟩ := g.raw_sums _ _ hm hj
  have hp := g.upos _ hj
  rw [exitMass, hx, hy, mul_pow, Real.sq_sqrt hp.le, cut]
  change _ - _ / g.u (m+j) = _
  field_simp

theorem raw_mass (m : ℕ) (hm : m+s.J ≤ g.H) :
    mass (g.raw m) g.d = s.A (s.L+s.J) := by
  rw [mass_stable (g.ad (m+s.J)) (fun _ h _ => g.raw_tail hm h)]
  exact (g.raw_sums _ _ hm hm).1

end Mesh
end Transpose.Pulse
