module

public import Transpose.Paths.TraceLaw

@[expose] public section

/-! Extracting the individual mark weights. The resolvent is evaluated
off its finite set of spectral points and only a finite sum is used. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Filter Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : Sq (ι × κ)}

theorem pole_limit (a b : ℝ) :
    Tendsto (fun z => (z-b)*(z-a)⁻¹) (𝓝[≠] b) (𝓝 (if a = b then (1:ℝ) else 0)) := by
  have ht : Tendsto (fun z : ℝ => z) (𝓝[≠] b) (𝓝 b) := nhdsWithin_le_nhds
  by_cases h : a = b
  · subst a
    rw [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_cofinite_ne b).filter_mono (nhdsNE_le_cofinite b)] with z hz
    exact (mul_inv_cancel₀ (sub_ne_zero.mpr hz)).symm
  rw [ite_eq_right h]
  simpa using (ht.sub (tendsto_const_nhds (x := b))).mul
    ((ht.sub (tendsto_const_nhds (x := a))).inv₀ (sub_ne_zero.mpr (Ne.symm h)))

theorem res_limit {B : Sq ι} (s : Split B) (b : ℝ) :
    Tendsto (fun z => (z-b) • s.res z) (𝓝[≠] b) (𝓝 (s.p b)) := by
  have hh := tendsto_finsetSum s.support
    (fun a _ => (pole_limit a b).smul (tendsto_const_nhds (x := s.p a)))
  have he : (∑ a ∈ s.support, (if a = b then (1:ℝ) else 0) • s.p a) = s.p b := by
    rw [sum_eq_single b]
    · simp
    · intro a _ h; simp [h]
    · intro hn; simp [s.absent hn]
  simp only [he] at hh
  simpa only [Split.res, Finset.smul_sum, smul_smul] using hh

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem last_continuous : Continuous (last : Sq (ι × κ) → Sq ι) := by
  apply continuous_matrix
  intro i j
  apply continuous_finsetSum
  intro k _
  exact continuous_id.matrix_elem (i,k) (j,k)

theorem flux_limit (s : Split A) (b : ℝ) :
    Tendsto (fun z => (z-b) • flux s z) (𝓝[≠] b) (𝓝 (last (s.p b))) := by
  have ht : Tendsto (fun z : ℝ => z) (𝓝[≠] b) (𝓝 b) := nhdsWithin_le_nhds
  have hh := ((ht.sub (tendsto_const_nhds (x := b))).smul
    (tendsto_const_nhds (x := (1 : Sq ι)))).add
    ((last_continuous.tendsto _).comp (res_limit s b))
  simpa only [Function.comp_def, flux, smul_add, last_smul, sub_self, zero_smul, zero_add]
    using hh

theorem Law.trace {s : Split A} {P : Sq ι} {f : ℝ → ℝ} (law : Law s P f) {b r : ℝ}
    (h : Tendsto (fun z => (z-b)*f z) (𝓝[≠] b) (𝓝 r)) :
    last (up κ P * s.p b) = r • P := by
  rw [last_left]
  have h1 := (tendsto_const_nhds (x := P)).mul (flux_limit s b)
  apply tendsto_nhds_unique h1
  apply (h.smul (tendsto_const_nhds (x := P))).congr'
  unfold Law at law
  filter_upwards [law.filter_mono (nhdsNE_le_cofinite b)] with z hz
  simp only [Matrix.mul_smul, hz, smul_smul]

end Transpose.Paths
