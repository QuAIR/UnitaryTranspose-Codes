module

public import Transpose.Comparison.Robin.Delta

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Transpose.Robin.Fit.Hills
open Finset
variable {I : Type} [Fintype I] {d e : Hills I} {x σ : ℝ} {u : I → ℝ}

def Inside (d : Hills I) (u : I → ℝ) : Prop :=
  ∀ i k, d.Region i (u i) k → d.top k ≤ d.top i

def bonus (e : Hills I) (x : ℝ) (u : I → ℝ) (i : I) : ℝ :=
  if x < u i then (e.top i - e.h (u i))/2 else 0

theorem bonus_le (h : d.Consistent e x) (hu : d.Inside u) {i : I} (hi : i ∈ d.Z x) :
    e.bonus x u i ≤ e.gain x (e.impulse i) := by
  have hp := e.gain_nonneg x _ (e.impulse_pos i)
  unfold bonus
  split_ifs with h1
  · rw [h.same.2] at hi
    obtain ⟨⟨ha,_⟩,hz⟩ := e.mem_chain.mp hi
    rcases le_or_gt (e.h (u i)) (e.top i) with hv|hv
    · apply e.gain_bound ha h1 hz hv
      intro k hk
      apply (h.order k i).mp
      exact hu i k (by unfold Region;rw [h.coord];exact hk)
    · exact le_trans (by linarith) hp
  · exact hp

def spend (d e : Hills I) (x σ : ℝ) : ℝ :=
  σ * d.correction e x + ∑ i, (d.γ i*(σ*(e.top i-d.top i)))*e.gain x (e.impulse i)

def rightSide (d e : Hills I) (x σ : ℝ) (u : I → ℝ) : ℝ :=
  ∑ i ∈ d.Z x, d.γ i * (σ*(e.top i-d.top i)*(2 + e.bonus x u i) +
    σ*((e.h x-d.h x)^2 - (e.top i-d.top i)^2)/2)

theorem spend_ge (h : d.Consistent e x) (hu : d.Inside u)
    (hp : ∀ i, 0 ≤ σ*(e.top i-d.top i)) :
    d.rightSide e x σ u ≤ d.spend e x σ := by
  have h1 : (∑ i ∈ d.Z x, (d.γ i*(σ*(e.top i-d.top i)))*e.bonus x u i) ≤
      ∑ i, (d.γ i*(σ*(e.top i-d.top i)))*e.gain x (e.impulse i) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (d.Z x)) _)
    · exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (bonus_le h hu hi)
        (mul_nonneg (d.γ_nonneg i) (hp i))
    · exact fun i _ _ => mul_nonneg (mul_nonneg (d.γ_nonneg i) (hp i))
        (e.gain_nonneg x _ (e.impulse_pos i))
  rw [spend]
  apply le_trans _ (add_le_add_right h1 _)
  exact le_of_eq (by
    rw [rightSide,correction,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring)

theorem total_spent (h : d.Consistent e x) (hr : d.rev.Consistent e.rev (-x)) :
    e.H x - d.H x = d.w x*(e.h x-d.h x) + d.spend e x 1 +
      d.rev.spend e.rev (-x) (-1) := by
  rw [H_change h.same hr.same,gain_diff h.same hr.same,spend,spend]
  simp only [rev_top,neg_sub_neg,neg_one_mul,one_mul,neg_sub]
  ring

theorem total_lower (h : d.Consistent e x) (hr : d.rev.Consistent e.rev (-x))
    {v : I → ℝ} (hu : d.Inside u) (hv : d.rev.Inside v)
    (hp : d.h ≤ e.h) :
    d.w x*(e.h x-d.h x) + d.rightSide e x 1 u + d.rev.rightSide e.rev (-x) (-1) v ≤
      e.H x - d.H x := by
  rw [total_spent h hr]
  apply add_le_add (add_le_add_right (spend_ge h hu _) _) (spend_ge hr hv _)
  · intro i
    rw [one_mul,sub_nonneg,top,top,←h.coord]
    exact hp _
  · intro i
    have hk : e.rev.top i ≤ d.rev.top i := by
      rw [top,top,←hr.coord]
      exact neg_le_neg (hp _)
    linarith

end Transpose.Robin.Fit.Hills
