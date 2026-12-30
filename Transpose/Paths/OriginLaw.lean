module

public import Transpose.Paths.Initial
public import Transpose.Cells.Branch

@[expose] public section

/-! Initialization of the rational partial trace law. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Cells Filter
variable {d : ℕ}

theorem seed_content (hd : 1 ≤ d) : ct (seed d) 0 = 1 - (d:ℝ) := by
  simp [ct,seed,Nat.cast_sub hd]


theorem origin_p (hd : 1 ≤ d) (s : Split (originA d)) :
    s.p (ct (seed d) 0) = (d:ℝ)⁻¹ • ent d := by
  rw [seed_content hd]
  have ht : originA d * ent d = (1-(d:ℝ)) • ent d := by
    rw [originA,Matrix.sub_mul,Matrix.one_mul,ent_sq,sub_smul,one_smul]
  have hs := s.select ht
  have hh := congrArg Matrix.conjTranspose hs
  simp only [conjTranspose_mul,ent_adj,(s.proj _).adj] at hh
  have he := s.act (1 - (d:ℝ))
  change (1-ent d) * s.p (1-(d:ℝ)) = (1-(d:ℝ)) • s.p (1-(d:ℝ)) at he
  rw [Matrix.sub_mul, Matrix.one_mul, hh, sub_smul, one_smul,
    sub_right_inj] at he
  rw [he,inv_smul_smul₀ (by exact_mod_cast (Nat.ne_of_gt hd) : (d:ℝ) ≠ 0)]

theorem origin_res (s : Split (originA d)) {z : ℝ} (hz : z ∉ s.support)
    (h1 : z ≠ 1) (h2 : z ≠ 1 - (d:ℝ)) :
    s.res z = (z-1)⁻¹ • (1 : Sq (Fin d × Fin d)) -
      ((z-1)⁻¹ * (z-(1-(d:ℝ)))⁻¹) • ent d := by
  have h := s.inverse hz
  change (z • (1:Sq (Fin d × Fin d)) - (1 - ent d)) * s.res z = 1 at h
  rw [sub_sub_eq_add_sub,add_sub_right_comm,
    show z • (1:Sq (Fin d × Fin d)) - 1 = (z-1) • (1:Sq (Fin d × Fin d)) by
      rw [sub_smul,one_smul], Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at h
  have he := congrArg (fun Y => ent d * Y) h
  change ent d * ((z-1) • s.res z + ent d * s.res z) = ent d * 1 at he
  rw [Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc, ent_sq,Matrix.smul_mul,
    Matrix.mul_one,← add_smul, show z-1+d = z-(1-(d:ℝ)) by ring] at he
  have he' := (eq_inv_smul_iff₀ (sub_ne_zero.mpr h2)).mpr he
  rw [he'] at h
  rw [← smul_smul,← smul_sub,eq_inv_smul_iff₀ (sub_ne_zero.mpr h1)]
  exact eq_sub_of_add_eq h

theorem origin_law_one (hd : 1 ≤ d) (s : Split (originA d)) :
    Law s 1 (branch d (seed d) 1) := by
  unfold Law
  filter_upwards [avoid_fin s.support, eventually_cofinite_ne (1:ℝ),
    eventually_cofinite_ne (1 - (d:ℝ))] with z hz h1 h2
  have hi : last (1 : Sq (Fin d × Fin d)) = (d:ℝ) • (1 : Op d) := by
    simpa only [up_one,Fintype.card_fin] using last_up (κ := Fin d) (1 : Op d)
  rw [Matrix.one_mul,flux, origin_res s hz h1 h2,last_sub,last_smul,last_smul,
    last_ent,hi,smul_smul, ← sub_smul]
  have he : branch d (seed d) 1 z =
      1 + ((z-1)⁻¹ * d - (z-1)⁻¹ * (z-(1-(d:ℝ)))⁻¹) := by
    rw [branch,prod_range_one, seed_content hd,factor,Nat.cast_one]
    have hm := sub_ne_zero.mpr h1
    have hn := sub_ne_zero.mpr h2
    field_simp
    ring
  rw [he,add_smul,one_smul]

theorem Law.change {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Sq (ι × κ)} {s : Split A} {P : Sq ι} {f g : ℝ → ℝ}
    (h : Law s P f) (he : g =ᶠ[cofinite] f) : Law s P g := by
  unfold Law at *
  filter_upwards [h,he] with z hz he'
  rw [he',hz]

theorem origin_law (hd : 2 ≤ d) (s : Split (originA d)) {w : ℕ}
    (hw : seed d w = 0) : Law s 1 (branch d (seed d) w) := by
  have hw1 : 1 ≤ w := by
    by_contra! h
    rw [show w = 0 by omega,seed,ite_eq_left rfl] at hw
    omega
  clear hw
  induction w,hw1 using Nat.le_induction with
  | base => exact origin_law_one (by omega) s
  | succ w hw ih =>
    exact Law.change ih (branch_pad d (w := w) (by simp [seed,show w ≠ 0 by omega]))

end Transpose.Paths
