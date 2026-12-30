module

public import Transpose.Paths.SectorTower
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! Trace of a single growth history. Commuting legal adjacent additions
preserves trace. On the history filling one column at a time, the partial
trace factors telescope to one over each additional full column. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Cells Finset
variable {d k i w r : ℕ} {h : Columns}

def State.size (s : State d) := (trace s.p.P).re

theorem State.Same.size {s t : State d} (hs : s.Same t) : s.size = t.size := by
  cases hs with
  | @mk T p q hp =>
    obtain ⟨_, W, _, hl, hr⟩ := hp
    change (trace p.P).re = (trace q.P).re
    rw [← hl, ← hr, trace_mul_comm]

theorem State.child_size (s : State d) (hi : Legal d s.shape i) (hw : s.shape w = 0) :
    (s.child i).size = d * prob d s.shape w i * s.size := by
  rw [s.child_eq hi]
  exact trace_of_last (s.p.cell_trace hw (hi.le s.p.v hw))

namespace Rectangle

def mass (hd : 2 ≤ d) (h : Columns) := State.size ((tower hd).rep h)

theorem mass_seed (hd : 2 ≤ d) : mass hd (seed d) = d := by
  have hr : State.Same ((tower hd).rep (seed d)) (tower hd).origin := (tower hd).rep_origin
  rw [mass, hr.size]
  change (trace (1 : Op d)).re = d
  simp

theorem mass_grow (hd : 2 ≤ d) (hv : Valid d h) (hi : Legal d h i) (hw : h w = 0) :
    mass hd (grow h i) = d * prob d h w i * mass hd h := by
  let s : State d := (tower hd).rep h
  have hs : s.shape = h := (tower hd).rep_shape hv
  have he : State.Same (s.child i) ((tower hd).rep (grow h i)) :=
    (tower hd).rep_child hv hi
  change State.size ((tower hd).rep (grow h i)) = _ * s.size
  rw [← he.size, s.child_size (by rwa [hs]) (w := w) (by rwa [hs]), hs]

/-- k full columns, followed by r cells of the next one. -/
def column (d k r : ℕ) : Columns := fun j => if j < k then d else if j = k then r else 0

theorem column_zero (d k : ℕ) : column d k 0 = rect d k := by
  funext j
  simp [column, rect]

theorem column_full (d k : ℕ) : column d k d = rect d (k+1) := by
  funext j
  unfold column rect
  split <;> split <;> (try split) <;> omega

theorem column_seed (d : ℕ) : column d 0 (d-1) = seed d := by
  funext j
  simp [column,seed]

theorem column_grow (d k r : ℕ) : grow (column d k r) k = column d k (r+1) := by
  funext j
  by_cases h : j = k <;> simp [column, grow, h]

theorem column_legal (k : ℕ) (hr : r < d) : Legal d (column d k r) k := by
  refine ⟨by simpa [column] using hr, ?_⟩
  by_cases hk : k = 0
  · exact Or.inl hk
  · exact Or.inr (by simpa [column, show k-1 < k by omega] using hr)

theorem telescoping (x : ℝ) (hx : 0 < x) (k : ℕ) :
    (∏ j ∈ range k, (1 - 1 / (x + k - j))) = x / (x + k) := by
  induction k with
  | zero => simp [hx.ne']
  | succ k ih =>
    rw [prod_range_succ']
    have he : (∏ j ∈ range k, (1 - 1 / (x + ((k+1:ℕ):ℝ) - ((j+1:ℕ):ℝ)))) =
        x / (x + k) := by
      rw [← ih]
      apply prod_congr rfl
      intro j _
      rw [Nat.cast_succ, Nat.cast_succ, show x+(k+1)-(j+1:ℝ)=x+k-j by ring]
    rw [he, Nat.cast_succ, Nat.cast_zero, sub_zero]
    field_simp
    ring

theorem prob_column (k : ℕ) (hr : r < d) :
    (d:ℝ) * prob d (column d k r) (k+1) k = ((d:ℝ)-r)/(r+1) := by
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hx : (0:ℝ) < (d:ℝ)-r := sub_pos.mpr (by exact_mod_cast hr)
  let c := ct (column d k r)
  have hc : c k = (k:ℝ)-r := by simp [c,ct,column]
  have he : (∏ j ∈ range k, if j=k then (1:ℝ) else 1 - 1/(c k-c j)) =
      ((d:ℝ)-r)/((d:ℝ)-r+k) := by
    rw [← telescoping _ hx k]
    apply prod_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [ite_eq_right hj'.ne, hc, show c j = (j:ℝ)-d by simp [c,ct,column,hj'],
      show (k:ℝ)-r-(j-d) = (d:ℝ)-r+k-j by ring]
  unfold c at hc
  unfold prob
  rw [prod_range_succ, prod_range_succ, he, ite_eq_left rfl, mul_one,
    ite_eq_right (Nat.succ_ne_self k), hc]
  have hh : ct (column d k r) (k+1) = (k:ℝ)+1 := by simp [ct,column]
  rw [hh, Nat.cast_succ, show (k:ℝ)-r-(k+1) = -(r+1:ℝ) by ring,
    show (k:ℝ)+1+1-(k-r) = (r:ℝ)+2 by ring]
  field_simp
  ring

theorem mass_step (hd : 2 ≤ d) (hv : Valid d (column d k r)) (hr : r < d) :
    mass hd (column d k (r+1)) = ((d:ℝ)-r)/(r+1) * mass hd (column d k r) := by
  rw [← column_grow, mass_grow hd hv (column_legal k hr)
    (w := k+1) (by simp [column]), prob_column k hr]

theorem mass_one (hd : 2 ≤ d) : mass hd (rect d 1) = 1 := by
  have hv : Valid d (column d 0 (d-1)) := by
    rw [column_seed]
    exact (Sector.origin hd).v
  have he := mass_step hd hv (by omega)
  rw [show d-1+1 = d by omega, column_full, column_seed, mass_seed,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
    show (d:ℝ)-(d-1)=1 by ring, sub_add_cancel] at he
  have hp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact he.trans (div_mul_cancel₀ _ hp.ne')

theorem mass_next (hd : 2 ≤ d) (hk : 1 ≤ k) :
    mass hd (rect d (k+1)) = mass hd (rect d k) := by
  have hv (r : ℕ) (hr : r ≤ d) : Valid d (column d k r) := by
    induction r with
    | zero => rw [column_zero]; exact Tower.rect_valid hk
    | succ r ih => rw [← column_grow]; exact (ih (by omega)).next (column_legal k hr)
  have inv (r : ℕ) (hr : r ≤ d) :
      mass hd (column d k r) * (Nat.factorial r:ℝ) * Nat.factorial (d-r) =
        mass hd (rect d k) * Nat.factorial d := by
    induction r with
    | zero => simp [column_zero]
    | succ r ih =>
      have hf : (Nat.factorial (d-r):ℝ) =
          ((d:ℝ)-r) * Nat.factorial (d-(r+1)) := by
        rw [show d-r = d-(r+1)+1 by omega, Nat.factorial_succ, Nat.cast_mul,
          show d-(r+1)+1 = d-r by omega, Nat.cast_sub (by omega : r ≤ d)]
      rw [← ih (by omega), mass_step hd (hv r (by omega)) hr, hf,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
  have he := inv d le_rfl
  rw [column_full, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at he
  exact mul_right_cancel₀ (by positivity : (Nat.factorial d:ℝ) ≠ 0) he

theorem mass_rect (hd : 2 ≤ d) (hk : 1 ≤ k) : mass hd (rect d k) = 1 := by
  induction k, hk using Nat.le_induction with
  | base => exact mass_one hd
  | succ k hk ih => rw [mass_next hd hk, ih]

end Rectangle
end Transpose.Paths
