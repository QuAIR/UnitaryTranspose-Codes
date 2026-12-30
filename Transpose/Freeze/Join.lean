module

public import Transpose.Freeze.Bridge

@[expose] public section

/-! Exact finite-size joins, including the two terminal sweeps. -/
noncomputable section
open Finset
namespace Transpose.Freeze

def Meets {m k : ℕ} (X : Sweep m) (Y : Sweep k) (n : ℕ) : Prop :=
  n ≤ k+1 ∧ ∀ i, 0 < i → i < n →
    cut Y.input i + 1 / (10 * (k:ℝ)) ≤ 24 / 25 * cut X.output i

theorem Meets.supply {m k d n l : ℕ} {X : Sweep m} {Y : Sweep k}
    (h : Meets X Y n) (hx : X.Ready n) (hy : Y.Ready l)
    (P : History d m) (T : History d k)
    (hm : 1000 ≤ m) (hk : 1000 ≤ k) (hd : m < d) (he : k < d) :
    Supply (k+1) (X.outlet n P.available P.share) (Y.inlet l T.available T.share) := by
  have sx := hx.stage P hm hd
  have sy := hy.stage T hk he
  apply (supply_iff _ _ _).mpr
  refine ⟨(sx.outlet_full h.1).trans sy.inlet_law.total.symm, ?_⟩
  intro i hi
  by_cases hz : i = 0
  · simp [hz]
  rcases lt_or_ge i n with hin|hin
  · have hik : i ≤ k := by have := h.1; omega
    exact (hy.inlet T hk he hik).trans
      ((h.2 i (by omega) hin).trans (hx.outlet P hm hd hin.le))
  · rw [sx.outlet_full hin]
    exact sy.inlet_law.upper hi

theorem entrance_support {d m u : ℕ} (hm : 1000 ≤ m) (hd : m < d)
    (hu : 200 * (u+1) ≤ m) (p : Profile) (hp : Law (u+1) p) :
    Supply (m+1) (pad p (u+1)) ((Atom.sweep m u).inlet (u+1)
      (History.empty d m).available (History.empty d m).share) := by
  have s := (Atom.ready hu).empty_stage hm hd
  apply supply_support (hp.clip (by omega)) s.inlet_law (j := u) (by omega)
  · exact (cut_full le_rfl).trans hp.total
  · have h := s.inlet_bound (show u ≤ m by omega)
    rw [Atom.input_empty le_rfl] at h
    refine le_antisymm (by simpa using h) ?_
    exact cut_nonneg fun i hi => s.inlet_law.nonneg i (by omega)

theorem meets_early {i u k : ℕ} (hi : 0 < i) (hk : 200*(u+1) ≤ k) :
    1 / (10 * (k:ℝ)) ≤ 19 / 20 * ((i:ℝ)/(2*u+1)) := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hk' : (200:ℝ)*(u+1) ≤ k := by exact_mod_cast hk
  have h0 := Nat.cast_nonneg (α := ℝ) u
  have h1 : (0:ℝ) < k := by linarith
  field_simp
  linarith [mul_le_mul_of_nonneg_right hi' h1.le]

/-- A fixed positive margin. The final quadratic is bounded using the
square of 95i − 51(2u+1) and 101u ≥ 28(2u+1). -/
theorem meets_late {i u k : ℕ} (hi : 0 < i) (hu : 0 < u) (hk : 1000 ≤ k) :
    101 / 100 * (1 - (u:ℝ)/i) + 1 / (10 * (k:ℝ)) ≤ 19 / 20 * ((i:ℝ)/(2*u+1)) := by
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hk' : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hε : 1 / (10 * (k:ℝ)) ≤ 1/100 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine le_trans (add_le_add_right hε _) ?_
  have hs := sq_nonneg (95*(i:ℝ) - 51*(2*u+1))
  have hl := mul_nonneg (show (0:ℝ) ≤ 101*u - 28*(2*u+1) by linarith)
    (show (0:ℝ) ≤ 2*u+1 by positivity)
  field_simp
  nlinarith [sq_nonneg (2*(u:ℝ)+1)]

theorem dyadic_meets {m k u : ℕ} (hu : 0 < u)
    (hm : 200*(2*u+1) ≤ m) (hk : 200*(u+1) ≤ k) (hk0 : 1000 ≤ k) :
    Meets (Atom.sweep m (2*u)) (Atom.sweep k u) (2*u+1) := by
  refine ⟨by omega, ?_⟩
  intro i hi ht
  have hx := Atom.output_cut_lower hm ht.le
  push_cast at hx
  have hz : (0:ℝ) ≤ i/(2*u+1 : ℝ) := by positivity
  refine le_trans (b := 19 / 20 * ((i:ℝ)/(2*u+1))) ?_ (by linarith)
  rcases le_or_gt i u with hiu|hiu
  · rw [Atom.input_empty hiu, zero_add]
    exact meets_early hi hk
  · exact (add_le_add_left (Atom.input_cut_upper hk hiu) _).trans (meets_late hi hu hk0)

theorem bridge_meets {m k : ℕ} (hm : 1000 ≤ m) (hk : 1000 ≤ k) :
    Meets (Atom.sweep m 1) (Atom.bridge k) 2 := by
  refine ⟨by omega, ?_⟩
  intro i hi hi'
  obtain rfl : i = 1 := by omega
  have he : 1 / (10 * (k:ℝ)) ≤ 1/100 := by
    have hk' : (1000:ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0:ℝ) < k := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h := Atom.output_lower (u := 1) (m := m) (t := 0) (by omega) (by omega)
  norm_num at h
  rw [cut_succ, cut_succ, cut_zero, cut_zero]
  linarith [Atom.bridge_input hk]

theorem terminal_meets {m k : ℕ} (hm : 1000 ≤ m) (hk : 1000 ≤ k) :
    Meets (Atom.bridge m) (Atom.sweep k 0) 2 := by
  refine ⟨by omega, ?_⟩
  intro i hi hi'
  obtain rfl : i = 1 := by omega
  have he : 1 / (10 * (k:ℝ)) ≤ 1/100 := by
    have hk' : (1000:ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0:ℝ) < k := by linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [cut_succ, cut_succ, cut_zero, cut_zero, Atom.bridge_first (by omega)]
  linarith [Atom.pure_bound hk]

theorem terminal_exact {m d : ℕ} (P : History d m) (hm : 1000 ≤ m) (hd : m < d) :
    (Atom.sweep m 0).outlet 1 P.available P.share = fun i => if i = 0 then 1 else 0 := by
  have s := (Atom.ready (u := 0) (m := m) (by omega)).stage P hm hd
  funext i
  cases i with
  | zero =>
    have h := s.outlet_full le_rfl
    rw [cut_succ, cut_zero, zero_add] at h
    exact h
  | succ i => simp [Sweep.outlet, pad]

end Transpose.Freeze
