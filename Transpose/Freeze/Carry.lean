module

public import Transpose.Freeze.Push

@[expose] public section

/-! Signed witnesses for the exit carry. All three sets of marks are
accounted for, with the next entrance represented by the pushed history. -/
noncomputable section
open Finset
namespace Transpose.Freeze

namespace Sweep
variable {d m : ℕ} (W : Sweep m)

def delivery (n : ℕ) (P : History d m) :=
  delivered W.output (P.available m) P.share n

def backlog (n : ℕ) (P : History d m) := tail (W.delivery n P) P.share n

def carry (n : ℕ) (P : History d m) : Profile :=
  fun t => P.share t * W.backlog n P t

theorem delivery_eq (n : ℕ) (P : History d m) (t : ℕ) :
    W.delivery n P t =
      W.vMass P.available (scaleExit W.output (P.available m) P.share n) m t := by
  simp [delivery, delivered, vMass, output, mul_div_assoc]

@[simp] theorem carry_end (n : ℕ) (P : History d m) : W.carry n P n = 0 := by
  simp [carry, backlog]

theorem raw_carry {n t : ℕ} (P : History d m) (hm : 1000 ≤ m) (ht : t ≤ m) :
    P.available m t * W.carry n P t = P.fresh t * W.backlog n P t := by
  have ha := (P.reserve hm).pos m le_rfl t ht
  rw [carry, ← mul_assoc, History.share, mul_div_cancel₀ _ ha.ne']

namespace Ready
variable {n k : ℕ} {W : Sweep m} (h : W.Ready n)
    (P : History d m) (hm : 1000 ≤ m) (hd : m < d)
include h hm hd

theorem carry_start : W.carry n P 0 = W.inlet n P.available P.share m := by
  have e := (h.stage P hm hd).exit
  have h0 : W.backlog n P 0 = 1 := tail_first e.delivered_sum (e.ltB 0 h.pos)
  rw [carry, h0, mul_one, Sweep.inlet, entry_last]

theorem carry_nonneg {t : ℕ} (ht : t ≤ n) : 0 ≤ W.carry n P t := by
  rcases ht.eq_or_lt with rfl|hlt
  · rw [carry_end]
  · have e := (h.stage P hm hd).exit
    exact mul_nonneg (e.share t hlt).1 (e.tail_bound hlt.le).1

theorem carry_budget {t : ℕ} (ht : t < n) :
    W.delivery n P t + W.carry n P t =
      W.outlet n P.available P.share t + W.carry n P (t+1) := by
  have e := (h.stage P hm hd).exit
  rw [Sweep.outlet, pad, ite_eq_left ht]
  exact release_budget e.ltB ht

theorem carry_raw_budget {t : ℕ} (ht : t < n) (hk : 3*k ≤ 2*m) :
    let Q := P.push hd hk
    let v := W.outlet n P.available P.share t
    let f := W.carry n P (t+1)
    let g := gap m t
    ∃ a b : ℝ,
      P.available m t * W.carry n P t = Q.old t 0 0 * v + a ^ 2 ∧
      P.available m t * W.delivery n P t = Q.available t 0 * v + b ^ 2 +
        (∑ r ∈ range P.n, (P.old m (t+1) r - P.old m t r) * f) ∧
      (c g * a - s g * b) ^ 2 = P.available m (t+1) * f ∧
      s g * a + c g * b = 0 := by
  have e := (h.stage P hm hd).exit
  have hm0 : 0 < m := by omega
  have ht' := ht.trans_le h.extent
  have hgt : (t:ℝ) < m := by exact_mod_cast ht'
  have hg : 1 < gap m t := by unfold gap; linarith
  have hp := (P.fresh_bound hm0 hd (h.low t ht)).1
  have hv : 0 ≤ W.backlog n P (t+1) := (e.tail_bound ht).1
  obtain ⟨a,b,hy,hz,ha,hb⟩ := frozen_route_mass hg hp hv
  rw [← P.fresh_next ht'] at hy hb
  let f := W.carry n P (t+1)
  let v := W.outlet n P.available P.share t
  have hs : W.backlog n P t = v + W.backlog n P (t+1) := by
    unfold v Sweep.outlet pad
    rw [ite_eq_left ht]
    unfold out release backlog delivery
    ring
  have hf : P.available m (t+1) * f = P.fresh (t+1) * W.backlog n P (t+1) :=
    W.raw_carry P hm ht'
  have hw := compensation (range P.n) (P.old m t) (P.old m (t+1)) f
  change _ + P.available m (t+1) * f = P.available m t * f at hw
  have he : P.available m t * W.carry n P t = P.fresh t * v + a ^ 2 := by
    rw [W.raw_carry P hm ht'.le, ha, hs, mul_add]
  refine ⟨a, b, ?_, ?_, hy.trans hf.symm, hz⟩
  · rw [P.push_fresh hm0 hd hk]
    exact he
  · rw [P.push_available hm0 hd hk]
    have hbal : W.delivery n P t + W.carry n P t = v + f := h.carry_budget P hm hd ht
    change P.available m t * W.delivery n P t =
      (P.available m t - P.fresh t) * v + b ^ 2 +
      (∑ r ∈ range P.n, (P.old m (t+1) r - P.old m t r) * f)
    rw [hb]
    linear_combination P.available m t * hbal - he - ha - hw + hf

theorem old_carry_budget {t r : ℕ} (ht : t < n) (hr : r < P.n) (hk : 3*k ≤ 2*m) :
    P.old m t r * W.delivery n P t + P.old m t r * W.carry n P t =
      (P.push hd hk).old t 0 (r+1) * W.outlet n P.available P.share t +
      P.old m t r * W.carry n P (t+1) := by
  rw [P.push_old (by omega) hd hk hr t, ← mul_add, ← mul_add, h.carry_budget P hm hd ht]

end Ready
end Sweep
end Transpose.Freeze
