module

public import Transpose.Freeze.Grid
public import Transpose.Freeze.Boundary

@[expose] public section

/-! At the outlet, reserve the new frozen mark for every following
height. Contributions sent to the following height consume exactly one
ordinary call. The emitted subspace is already at the correct tick. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Freeze
open Cells Compiler Finset
variable {d m n k D : ℕ}

theorem outlet_balance {q c v f A B p p' x : ℝ}
    (he : q+c = v+f) (hc : c*A = p*(v+x)) (hf : f*B = p'*x)
    (O J K : Kernel d) :
    q • (O+A • K) + c • (O+A • J) =
      v • (O+p • J+(A-p) • K) +
      (f • (O+(A-B) • K) + x • (p • J + (p'-p) • K)) := by
  have hk : q*A = v*(A-p) + f*(A-B) + x*(p'-p) := by
    linear_combination A*he - hc + hf
  rw [smul_add, smul_add c, smul_smul, smul_smul, add_add_add_comm, ← add_smul, he, hk, hc]
  module

theorem outlet_next {f B p' x : ℝ} (hf : f*B = p'*x) (O J : Kernel d) :
    f • O + x • (p' • J) = f • (O+B • J) := by
  rw [smul_add, smul_smul, smul_smul, hf, mul_comm x]

namespace Sweep.Ready
variable {W : Sweep m} (h : W.Ready n) (P : History d m) (R : Rules d)
    (N : ℕ) (hm : 1000 ≤ m) (hd : m < d) (hk : 3*k ≤ 2*m)
include h hm hd

theorem emit {t : ℕ} (ht : t < n) :
    let q := W.delivery n P t
    let c := W.carry n P t
    let f := W.carry n P (t+1)
    let v := W.outlet n P.available P.share t
    ∃ Y, q • P.right R N m t + c • P.left R N m t =
      v • (P.push hd hk).left R N t 0 + Y ∧ Step Y (f • P.left R N m (t+1)) ∧ (t+1 = n → Y = 0) := by
  let x := W.backlog n P (t+1)
  let f := W.carry n P (t+1)
  let v := W.outlet n P.available P.share t
  have ht' : t < m := ht.trans_le h.extent
  have hm0 : 0 < m := by omega
  have hx : 0 ≤ x := ((h.stage P hm hd).exit.tail_bound ht).1
  have hstep := P.pay_back R N hm0 hd le_rfl ht'
  have rh := pay_one R (P.valid N hd le_rfl ht'.le) (Nat.lt_succ_self _)
    (P.legal_front N hm0 hd le_rfl) (P.legal_back N hd le_rfl ht')
    (by rw [P.gap_pair, Freeze.gap]; linarith [show (t:ℝ) < m by exact_mod_cast ht'])
    (P.fresh_bound hm0 hd (h.low _ ht)).1
    (show P.fresh (t+1) = _ by rw [P.gap_pair]; exact P.fresh_next ht')
  rw [P.grow_back] at rh
  have hc : W.carry n P t * P.available m t = P.fresh t * (v+x) := by
    rw [mul_comm, W.raw_carry P hm ht'.le]
    have hs : W.backlog n P t = v+x := by
      unfold v Sweep.outlet pad
      rw [ite_eq_left ht]
      unfold x out release backlog delivery
      ring
    rw [hs]
  have hf : f * P.available m (t+1) = P.fresh (t+1) * x :=
    (mul_comm _ _).trans (W.raw_carry P hm ht')
  have hh := (hstep.smul (h.carry_nonneg P hm hd ht)).add (rh.smul hx)
  rw [outlet_next hf] at hh
  dsimp only
  refine ⟨_, ?_, hh, ?_⟩
  · rw [P.left_push R N hd hk hm0]
    exact outlet_balance (h.carry_budget P hm hd ht) hc hf _ _ _
  · intro eq
    simp [x,eq,backlog]

theorem emit_flow {t : ℕ} (ht : t < n) (hD : time N P m (n-1) ≤ D) :
    Route d D (W.delivery n P t • P.V R N m t + W.carry n P t • P.H R N m t)
      (W.outlet n P.available P.share t • (P.push hd hk).H R N t 0 +
       W.carry n P (t+1) • P.H R N m (t+1)) := by
  obtain ⟨Y, he, hs,hy⟩ := h.emit P R N hm hd hk ht
  unfold History.V History.H
  rw [← send_smul, ← send_smul, ← send_add, he, send_add,
    ← boundary_time N P hd hk t, ← send_smul, ← send_smul, (tick N P m t).2]
  apply (route_refl D _).add
  by_cases h' : t+1 = n
  · rw [hy h', h', W.carry_end, zero_smul]
    have e (t : ℕ) : send t (0:Kernel d) = 0 := by funext u; simp [send, atTick]
    rw [e,e]
    exact route_refl _ _
  apply route_step hs
  rw [time_eq] at hD ⊢
  omega

theorem emit_end (hl : n ≤ k+1) (hD : time N P m (n-1) ≤ D) :
    Route d D (spread n (W.delivery n P) (P.V R N m) + W.carry n P 0 • P.H R N m 0)
      ((P.push hd hk).stream R N (W.outlet n P.available P.share)) := by
  let Q := P.push hd hk
  have hr := route_line (n := n) (fun t => W.delivery n P t • P.V R N m t)
    (fun t => W.outlet n P.available P.share t • Q.H R N t 0)
    (fun t => W.carry n P t • P.H R N m t)
    (fun _ ht => h.emit_flow P R N hm hd hk ht hD)
  rw [W.carry_end, zero_smul, add_zero] at hr
  rw [History.stream, Sweep.outlet, spread_pad _ hl]
  have hq : spread n (W.outlet n P.available P.share) (fun t => Q.H R N t 0) =
      spread n (out W.output (P.available m) P.share n) (fun t => Q.H R N t 0) :=
    spread_pad _ le_rfl
  rw [← hq]
  exact hr

theorem short (hl : n ≤ k+1) (hD : time N P m (n-1) ≤ D)
    {p : Profile} (hs : Supply (m+1) p (W.inlet n P.available P.share)) :
    Route d D (P.stream R N p) ((P.push hd hk).stream R N (W.outlet n P.available P.share)) := by
  have hh : time N P m 0 ≤ D := by rw [time_eq] at hD ⊢; omega
  exact route_chain (P.supply_flow R N hs hm hd hh)
    (route_chain (W.grid_flow P R N h hm hd hD) (h.emit_end P R N hm hd hk hl hD))

end Sweep.Ready
end Transpose.Freeze
