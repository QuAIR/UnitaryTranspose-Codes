module

public import Transpose.Freeze.History
public import Transpose.Freeze.Atom

@[expose] public section

/-! Sufficient ideal-profile hypotheses and quantitative bounds for
the compensated sweep. These hypotheses contain no compensated quantities. -/
noncomputable section
open Finset
namespace Transpose.Freeze
namespace Sweep
variable {m : ℕ} (W : Sweep m)

structure Ready (n : ℕ) : Prop where
  pos : 0 < n
  extent : n ≤ m
  low : ∀ t < n, 3 * t ≤ 2 * m
  sparse : ∀ t, n ≤ t → t < m → W.output t = 0
  norm : Law n W.output
  mass : ∀ t < n, 1 / (m:ℝ) ≤ W.output t

namespace Ready
variable {W : Sweep m} {n d : ℕ} (h : W.Ready n)
include h

theorem stage (P : History d m) (hm : 1000 ≤ m) (hd : m < d) :
    W.Stage n P.available P.share (delta m) (tolerance m) := by
  refine ⟨h.extent, h.sparse, P.reserve hm, h.pos, tolerance_small hm, h.norm, ?_, ?_, ?_⟩
  · intro t ht
    exact P.available_bound (by omega) le_rfl (ht.trans_le h.extent).le
  · exact fun t ht => P.share_bound hm hd (h.low t ht)
  · intro t ht
    obtain ⟨hl, hu⟩ := P.share_step hm hd (h.low t (by omega))
    refine ⟨hl, hu.trans ?_⟩
    have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0:ℝ) < m := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.mass t (by omega)) (tolerance_small hm).1)
    unfold tolerance
    field_simp
    linarith

theorem empty_stage (hm : 1000 ≤ m) (hd : m < d) :
    W.Stage n (History.empty d m).available (History.empty d m).share 0 (tolerance m) := by
  have s := h.stage (History.empty d m) hm hd
  refine ⟨s.extent, s.sparse, ?_, s.exit⟩
  constructor
  · exact le_rfl
  · exact s.reserve.pos
  · intros; simp [History.available, History.empty, active]
  · intros; simp [History.available, History.empty, active]

theorem inlet (P : History d m) (hm : 1000 ≤ m) (hd : m < d) {i : ℕ} (hi : i ≤ m) :
    cut (W.inlet n P.available P.share) i ≤ cut W.input i + 1/(10*(m:ℝ)) := by
  have hs := h.stage P hm hd
  refine (hs.inlet_bound hi).trans (add_le_add_right ?_ _)
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hp := P.available_half hm (Nat.zero_le _) (Nat.zero_le _)
  refine (div_le_div_of_nonneg_left (by unfold delta; positivity)
    (by norm_num : (0:ℝ) < 1/2) hp).trans ?_
  unfold delta
  field_simp
  linarith

theorem outlet (P : History d m) (hm : 1000 ≤ m) (hd : m < d) {i : ℕ} (hi : i ≤ n) :
    24/25 * cut W.output i ≤ cut (W.outlet n P.available P.share) i := by
  refine le_trans ?_ ((h.stage P hm hd).outlet_cut hi)
  have hn := cut_nonneg (n := i) (p := W.output) fun j hj =>
    h.norm.nonneg j (hj.trans_le hi)
  exact mul_le_mul_of_nonneg_right (by linarith [(tolerance_small hm).2]) hn

end Ready
end Sweep

namespace Atom
variable {m u : ℕ}

theorem ready (hm : 200*(u+1) ≤ m) : (sweep m u).Ready (u+1) := by
  have hu : u < m := by omega
  refine ⟨Nat.succ_pos _, hu, ?_, fun t ht _ => output_zero ht m, output_law hu, ?_⟩
  · intros; omega
  · intro t ht
    refine le_trans ?_ (output_lower hm (Nat.le_of_lt_succ ht))
    have hm' : (200:ℝ)*(u+1) ≤ m := by exact_mod_cast hm
    have hm0 : (0:ℝ) < m := by linarith [Nat.cast_nonneg (α := ℝ) u]
    rw [div_le_div_iff₀ hm0 (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) u]

end Atom
end Transpose.Freeze
