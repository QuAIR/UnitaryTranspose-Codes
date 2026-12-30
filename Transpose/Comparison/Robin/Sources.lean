module

public import Transpose.Comparison.Robin.Band

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open scoped Classical
open Finset
variable {I : Type} [Fintype I] (d : Hills I)

def load (c : I → ℝ) : I → Line := ∑ i, c i • d.impulse i

theorem load_val (c : I → ℝ) (j : I) : d.linOp (d.load c) j = (c j,0) := by
  rw [load,map_sum]
  change (∑ k : I, (d.linOp (c k • d.impulse k) : I → Line)) j = _
  rw [Finset.sum_apply]
  rw [sum_eq_single j]
  · rw [map_smul,Pi.smul_apply,d.impulse_val]
    simp
  · intro k _ hk
    rw [map_smul,Pi.smul_apply,d.impulse_val]
    simp [Ne.symm hk]
  · simp

theorem op_flip (F : I → Line) (j : I) :
    d.linOp (flip F) j = (d.rev.linOp F j).swap := by
  apply Prod.ext
  · rw [Prod.fst_swap,lin_up,lin_dn,rev_rev]
  · rw [Prod.snd_swap,lin_dn,lin_up,flip_flip]

theorem decomposition (F : I → Line) (u v : I → ℝ)
    (hu : ∀ i, d.packet F i (d.hi i) = u i)
    (hv : ∀ i, d.rev.packet (flip F) i (d.rev.hi i) = v i) :
    F = d.load u + flip (d.rev.load v) := by
  apply d.op_injective
  funext i
  rw [map_add,Pi.add_apply,op_flip,load_val,load_val]
  exact Prod.ext (by simpa only [Prod.fst_add,Prod.fst_swap,add_zero,lin_up] using hu i)
    (by simpa only [Prod.snd_add,Prod.snd_swap,zero_add] using (d.lin_dn F i).trans (hv i))

theorem gain_rule (F : I → Line) (x : ℝ) (u v : I → ℝ)
    (hu : ∀ i, d.packet F i (d.hi i) = u i)
    (hv : ∀ i, d.rev.packet (flip F) i (d.rev.hi i) = v i) :
    d.gain x F = (∑ i, u i * d.gain x (d.impulse i)) +
      ∑ i, v i * d.rev.gain (-x) (d.rev.impulse i) := by
  rw [d.decomposition F u v hu hv,map_add,gain_rev]
  simp only [load,map_sum,map_smul,smul_eq_mul]

theorem flip_diff (e : Hills I) :
    flip (e.fit-d.fit) = -(e.rev.fit-d.rev.fit) := by
  funext i
  rw [Pi.neg_apply,Pi.sub_apply,fit_rev,fit_rev]
  change (((e.fit i).1-(d.fit i).1),-((e.fit i).2-(d.fit i).2)) = _
  simp only [mirror,Prod.mk_sub_mk,Prod.neg_mk]
  apply Prod.ext <;> simp

theorem packet_sub (F G : I → Line) (i : I) (t : ℝ) :
    d.packet (F-G) i t = d.packet F i t - d.packet G i t := by
  simp only [packet,Pi.sub_apply,at_sub]
  cases d.prev i <;> simp [at_sub]; ring

theorem packet_neg (F : I → Line) (i : I) (t : ℝ) :
    d.packet (-F) i t = - d.packet F i t := by
  simp only [packet,Pi.neg_apply,at_neg]
  cases d.prev i <;> simp [at_neg]; ring

variable {d} {e : Hills I}
def Stable (d e : Hills I) (x : ℝ) : Prop := d.prev = e.prev ∧ d.Z x = e.Z x

theorem packet_eq (h : d.prev = e.prev) (i : I) (t : ℝ) :
    e.packet (e.fit-d.fit) i t = (e.γ i-d.γ i)*(e.hi i-t) + d.γ i*(e.top i-d.top i) := by
  have he : e.packet d.fit i t = d.packet d.fit i t := by rw [packet,packet,h]
  rw [packet_sub,he,packet_value,packet_value,hi,hi]
  ring

theorem gain_diff {x : ℝ} (h : d.Stable e x) (hr : d.rev.Stable e.rev (-x)) :
    e.gain x (e.fit-d.fit) =
      (∑ i, (d.γ i*(e.top i-d.top i))*e.gain x (e.impulse i)) +
        ∑ i, (d.rev.γ i*(e.bot i-d.bot i))*e.rev.gain (-x) (e.rev.impulse i) := by
  apply e.gain_rule
  · intro i
    rw [packet_eq h.1];ring
  · intro i
    rw [flip_diff,packet_neg,packet_eq hr.1,rev_top,rev_top]
    ring

end Transpose.Robin.Fit.Hills
