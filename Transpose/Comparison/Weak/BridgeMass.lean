module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Transpose.Comparison.Weak.Basic
public import Transpose.Comparison.Robin.PayInt

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

theorem p_lim (a : ℝ) : Tendsto (p a) atTop (𝓝 1) := by
  have he : Tendsto (fun z : ℝ => (a-z)/2) atTop atBot := by
    refine tendsto_atBot.mpr fun u => ?_
    filter_upwards [eventually_ge_atTop (a - 2*u)] with z hz
    linarith
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add (Real.tendsto_exp_atBot.comp he)) (by norm_num)
  change Tendsto (fun z => p a z) atTop (𝓝 1)
  simpa only [p,Function.comp_def,add_zero,div_one] using! h₁

theorem p_bot (a : ℝ) : Tendsto (p a) atBot (𝓝 0) := by
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((p_lim (-a)).comp tendsto_neg_atBot_atTop)
  change Tendsto (fun z => p a z) atBot (𝓝 0)
  simpa only [Function.comp_def,Pay.p_mirror,sub_sub_cancel,sub_self] using hh

theorem q_mass (a : ℝ) : (∫ z, q a z) = 1 := by
  rw [integral_of_hasDerivAt_of_tendsto (p_has a) (Pay.q_int a) (p_bot a) (p_lim a),sub_zero]

theorem g_mass (a b : ℝ) : (∫ z, g a b z) ≤ 1 := by
  have hh := integral_mono ((Pay.g_int a b).const_mul 2) ((Pay.q_int a).add (Pay.q_int b))
    (Pay.g_dom a b)
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add (Pay.q_int a) (Pay.q_int b),q_mass,q_mass] at hh
  linarith

theorem p_ratio (a z : ℝ) : p a z = exp ((z-a)/2) * (1-p a z) := by
  rw [p,show (z-a)/2 = -((a-z)/2) by ring,exp_neg]
  field_simp
  ring

theorem log_p_has (a z : ℝ) :
    HasDerivAt (fun t => log (p a t)) ((1-p a z)/2) z := by
  convert (p_has a z).log (p_pos _ _).ne' using 1
  rw [q]
  have hp := p_pos a z
  field_simp

theorem g_normal (a b : ℝ) : Weak.K (b-a) * (∫ z, g a b z) = b-a := by
  let F := fun z => 2 * (log (p b z) - log (p a z))
  have hd (z : ℝ) : HasDerivAt F (Weak.K (b-a) * g a b z) z := by
    convert ((log_p_has b z).sub (log_p_has a z)).const_mul 2 using 1
    rw [Weak.K,← p_gap]; ring
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (((p_lim b).log one_ne_zero).sub
      ((p_lim a).log one_ne_zero)).const_mul 2
  have hb : Tendsto F atBot (𝓝 (a-b)) := by
    have hs (c : ℝ) : Tendsto (fun z => log (1-p c z)) atBot (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (p_bot c)).log (by simp)
    have hx (c z : ℝ) : log (p c z) = (z-c)/2 + log (1-p c z) := by
      conv_lhs => rw [p_ratio]
      rw [log_mul (exp_pos _).ne' (sub_pos.mpr (p_lt _ _)).ne',log_exp]
    have hh := (tendsto_const_nhds (x := a-b)).add (((hs b).sub (hs a)).const_mul 2)
    rw [sub_zero,mul_zero,add_zero] at hh
    refine hh.congr' (Eventually.of_forall ?_)
    intro z
    rw [show F z = 2 * (log (p b z) - log (p a z)) from rfl,hx,hx]
    ring
  rw [← integral_const_mul,integral_of_hasDerivAt_of_tendsto hd
    ((Pay.g_int a b).const_mul _) hb ht]
  ring

theorem q_gap (a b z : ℝ) : q b z - q a z = Weak.K (b-a) * (Sig.T a b z/4) := by
  have hh : p a z-p b z = Weak.K (b-a) * g a b z := p_gap a b z
  rw [q,q,Sig.T]
  calc
    _ = (p a z-p b z) * (p a z+p b z-1) / 2 := by ring
    _ = _ := by rw [hh];ring

end Transpose.Robin.Bridge
