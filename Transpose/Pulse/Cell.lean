module

public import Transpose.Pulse.Shape

@[expose] public section

/-! Each occupied cell is one actual Gram step. Zero amplitudes
pad the grid and remove all query activity outside the stated clock. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Pulse
open Compiler Cells Sweep
variable {d i x y N b : ℕ}

def horK (r : Rules d) (i : ℕ) (u : ℕ → ℝ) (x y : ℕ) : Kernel d :=
  (horiz d u x y)^2 • r.mark (board d i x y) i

def verK (r : Rules d) (i : ℕ) (u : ℕ → ℝ) (x y : ℕ) : Kernel d :=
  (vert d u x y)^2 • r.mark (board d i x y) (i+1)

theorem query_cell (r : Rules d) (i : ℕ) (u : ℕ → ℝ)
    (hx : 1 ≤ x) (hxy : x ≤ y) (hd : y ≤ d) (hb : 0 < i ∨ x = 1) :
    Step (horK r i u x y + verK r i u x y) (horK r i u x (y-1) + verK r i u (x-1) y) := by
  have hv : Valid d (board d i x y) := board_valid hxy hb
  have hl : Legal d (board d i x y) i := legal_left hx (hxy.trans hd)
  rcases hxy.eq_or_lt with he | he
  · subst y
    have hr := r.horizontal hv hl (by rw [board_left,board_right])
    rw [grow_left hx hd] at hr
    obtain ⟨ha,hb,hc⟩ := diagonal (slopes d u) hx
    unfold horK verK horiz vert
    rw [ha,hb,hc]
    rw [show (0:ℝ)^2 = 0 by norm_num,zero_smul,zero_smul,add_zero,zero_add]
    exact hr.scale _
  · have hr := r.pair hv (Nat.lt_succ_self _) hl (legal_right he hd)
      (horiz d u x y) (vert d u x y)
    rw [grow_right (hx.trans hxy) hd, grow_left hx (hxy.trans hd), board_gap (hxy.trans hd) hd] at hr
    obtain ⟨ha,hb⟩ := rotation (slopes d u) hx he
    unfold horK verK horiz vert
    rw [ha,hb]
    exact hr

def horT (r : Rules d) (i : ℕ) (u : ℕ → ℝ) (x y : ℕ) : ℤ → Kernel d :=
  atTick (tick d i x y) (horK r i u x y)

def verT (r : Rules d) (i : ℕ) (u : ℕ → ℝ) (x y : ℕ) : ℤ → Kernel d :=
  atTick (tick d i x y) (verK r i u x y)

def finish (d N b : ℕ) : ℤ := ((N*d+1+(d-b):ℕ):ℤ)

theorem cell_flow (r : Rules d) (P : Program d N b)
    (hi : i ≤ N) (hx : 1 ≤ x) (hy : 1 ≤ y) (hd : y ≤ d) :
    Flow d 0 (finish d N b) (horT r i (P.f i) x y + verT r i (P.f i) x y)
      (horT r i (P.f i) x (y-1) + verT r i (P.f i) (x-1) y) := by
  by_cases h : horiz d (P.f i) x y ≠ 0 ∨ vert d (P.f i) x y ≠ 0
  · have hxy : x ≤ y := by
      by_contra! he
      obtain ⟨h₁,h₂⟩ := below_diagonal d (P.f i) he
      exact h.elim (· h₁) (· h₂)
    have hb : 0 < i ∨ x = 1 := by
      by_contra! hn
      have he : i = 0 := by omega
      rw [he,P.first] at h
      obtain ⟨h₁,h₂⟩ := atom_outside (y := y) hx P.dim (Or.inl (by omega))
      exact h.elim (· h₁) (· h₂)
    obtain ⟨hl,hu⟩ := tick_range P.first P.last P.bound hi hx hxy hd h
    unfold horT verT
    rw [tick_horizontal d i x hy, tick_vertical d i y hx, ← atTick_add, ← atTick_add]
    exact Flow.single (query_cell r i (P.f i) hx hxy hd hb) hl hu
  · push Not at h
    have he := cell_energy d (P.f i) hx hy
    rw [h.1,h.2] at he
    have h₁ : horiz d (P.f i) x (y-1) = 0 := by nlinarith [sq_nonneg (vert d (P.f i) (x-1) y)]
    have h₂ : vert d (P.f i) (x-1) y = 0 := by nlinarith [sq_nonneg (horiz d (P.f i) x (y-1))]
    simp only [horT,verT,horK,verK,h.1,h.2,h₁,h₂,sq,zero_mul,zero_smul,atTick_zero,add_zero]
    exact Flow.zero

end Transpose.Pulse
