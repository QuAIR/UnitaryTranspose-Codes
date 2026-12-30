module

public import Transpose.Freeze.Flow
public import Transpose.Freeze.Asymptotic

@[expose] public section

/-! Packaging the compensated grid as a flow on a single total clock.
The exact support of the output eliminates all calls past the deadline. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze
open Cells Compiler Finset
variable {d m n D : ℕ}

namespace History
variable (P : History d m) (R : Rules d) (N : ℕ)

def H (i t : ℕ) : Stream d := send (time N P i t) (P.left R N i t)
def V (i t : ℕ) : Stream d := send (time N P i t) (P.right R N i t)

def stream (p : Profile) := spread (m+1) p (fun i => P.H R N i 0)

theorem supply_flow {p q : Profile} (hs : Supply (m+1) p q) (hm : 1000 ≤ m)
    (hd : m < d) (hD : time N P m 0 ≤ D) :
    Route d D (P.stream R N p) (P.stream R N q) := by
  apply route_supply hs
  intro i hi r hr
  rw [H, H, (tick N P i 0).1, ← send_smul, ← send_smul]
  have ht : time N P i 0 < D := by
    rw [time_eq] at hD ⊢
    omega
  exact route_step ((P.vertical_step R N hm hd hi).smul hr) ht

end History

namespace Sweep
variable (W : Sweep m)

theorem vMass_nn {i t : ℕ} {A : Grid} {C δ : ℝ} (ha : Reserve m δ A)
    (hc : 0 ≤ C) (hi : i ≤ m) (ht : t ≤ i) : 0 ≤ W.vMass A C i t :=
  div_nonneg (add_nonneg (mul_nonneg hc (sq_nonneg _)) (W.excess_nonneg ha hc i t).2)
    (ha.pos i hi t ht).le

theorem vanishing {C δ : ℝ} {A : Grid} (ha : Reserve m δ A)
    (hc : 0 ≤ C) (h : W.Ready n) {i t : ℕ} (hi : i < m) (ht : t ≤ i) (hn : n ≤ t) :
    W.hMass A C i t = 0 ∧ W.vMass A C i t = 0 := by
  have he := W.local_budget ha C hi ht
  have hx : W.hMass A C i (t+1) = 0 := by
    rcases ht.eq_or_lt with h'|h'
    · subst t; exact W.hMass_last hi A C
    · exact (vanishing ha hc h hi h' (by omega)).1
  have hy : W.vMass A C (i+1) t = 0 := by
    rcases (show i+1 ≤ m from hi).eq_or_lt with h'|h'
    · have ho : W.V m t ^ 2 = 0 := h.sparse t hn (by omega)
      rw [h', vMass, W.excess_end, ho]; simp
    · exact (vanishing ha hc h h' (by omega : t ≤ i+1) hn).2
  have h1 := W.hMass_nn ha hc hi.le ht
  have h2 := W.vMass_nn ha hc hi.le ht
  constructor <;> linarith
termination_by 2*m-(i+t)
decreasing_by all_goals omega

variable (P : History d m) (R : Rules d) (N : ℕ)

theorem cell_flow {i t : ℕ} {C : ℝ} (hc : 0 ≤ C) (h : W.Ready n)
    (hm : 1000 ≤ m) (hd : m < d) (hi : i < m) (ht : t ≤ i)
    (hD : time N P m (n-1) ≤ D) :
    let X := W.hMass P.available C
    let Y := W.vMass P.available C
    Route d D (X i t • P.H R N i t + Y i t • P.V R N i t)
      (X i (t+1) • P.H R N i (t+1) + Y (i+1) t • P.V R N (i+1) t) := by
  dsimp only
  by_cases hn : n ≤ t
  · have ⟨hx,hy⟩ := W.vanishing (P.reserve hm) hc h hi ht hn
    have he := W.local_budget (P.reserve hm) C hi ht
    have h1 : 0 ≤ W.hMass P.available C i (t+1) := by
      rcases ht.eq_or_lt with h'|h'
      · subst t; rw [W.hMass_last hi]
      · exact W.hMass_nn (P.reserve hm) hc hi.le h'
    have h2 := W.vMass_nn (P.reserve hm) hc (show i+1 ≤ m from hi) (t := t) (by omega)
    rw [hx, hy, show W.hMass P.available C i (t+1) = 0 by linarith,
        show W.vMass P.available C (i+1) t = 0 by linarith]
    simp only [zero_smul,add_zero]
    exact route_refl _ _
  have hx : time N P i t < D := by
    rw [time_eq] at hD ⊢
    omega
  unfold History.H History.V
  rw [(tick N P i t).1, (tick N P i t).2, ← send_smul, ← send_smul, ← send_smul,
      ← send_smul, ← send_add, ← send_add]
  exact route_step (W.cell hc P R N hm hd hi ht) hx

theorem grid_flow (h : W.Ready n) (hm : 1000 ≤ m) (hd : m < d)
    (hD : time N P m (n-1) ≤ D) :
    Route d D (P.stream R N (W.inlet n P.available P.share))
      (spread n (W.delivery n P) (P.V R N m) + W.carry n P 0 • P.H R N m 0) := by
  let C := scaleExit W.output (P.available m) P.share n
  have hc := (h.stage P hm hd).exit.scale_pos.le
  let X := fun i t => W.hMass P.available C i t • P.H R N i t
  let Y := fun i t => W.vMass P.available C i t • P.V R N i t
  have hg := route_triangle X Y (fun i hi t ht => W.cell_flow P R N hc h hm hd hi ht hD)
    (fun i hi => by simp [X,W.hMass_last hi]) (fun i hi => by simp [Y,W.vMass_first hi])
  have hi : P.stream R N (W.inlet n P.available P.share) =
      (∑ i ∈ range m, X i 0) + W.carry n P 0 • P.H R N m 0 := by
    rw [History.stream, spread, sum_range_succ, h.carry_start P hm hd]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [inlet, W.entry_before _ _ _ (mem_range.mp hi)]
  have ho : spread n (W.delivery n P) (P.V R N m) = ∑ t ∈ range m, Y m t := by
    unfold spread Y C
    simp_rw [W.delivery_eq n P]
    apply sum_subset (range_mono h.extent)
    intro t ht hn
    have hz : W.V m t ^ 2 = 0 := h.sparse t (by simpa using hn) (mem_range.mp ht)
    simp [vMass,hz]
  rw [hi, ho]
  exact route_pad hg _

end Sweep
end Transpose.Freeze
