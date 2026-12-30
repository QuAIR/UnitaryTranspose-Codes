module

public import Transpose.Cells.TowerPathSeparate

@[expose] public section

/-! Scalar resolvents distinguish different shapes even inside a
sesquilinear form whose matrix need not commute with individual paths. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset Filter Cells
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : Sq (ι × κ)} {s : Split A} {P Q X : Sq ι}
variable {d w k : ℕ} {h g : Columns}

theorem flux_adjoint (s : Split A) (z : ℝ) : (flux s z)ᴴ = flux s z := by
  have hr : (s.res z)ᴴ = s.res z := by
    rw [Split.res,conjTranspose_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [conjTranspose_smul,star_trivial,(s.proj a).adj]
  have hl : (last (s.res z))ᴴ = last (s.res z)ᴴ := by
    ext i j
    simp [star_sum]
  rw [flux,conjTranspose_add,conjTranspose_one,hl,hr]

theorem flux_commutes (s : Split A) (hx : up κ X * A = A * up κ X) (z : ℝ) :
    X * flux s z = flux s z * X := by
  have he := congrArg last (s.commute_res z hx)
  rw [last_left,last_right] at he
  rw [flux, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, he]

theorem Law.separate (v : Valid d h) (u : Valid d g) (hw : h w = 0) (gk : g k = 0)
    (hp : Law s P (branch d h w)) (hq : Law s Q (branch d g k))
    (pq : Proj Q) (hx : up κ X * A = A * up κ X) (hne : h ≠ g) : P * X * Q = 0 := by
  unfold Law at hp hq
  obtain ⟨z,⟨ha,hb⟩,hn⟩ := Branch.distinguish v u hw gk hne (hp.and hq)
  have hh := congrArg Matrix.conjTranspose hb
  rw [conjTranspose_mul, flux_adjoint, pq.adj, conjTranspose_smul, star_trivial, pq.adj] at hh
  have he := congrArg (fun M => P*M*Q) (flux_commutes s hx z)
  change P*(X * flux s z)*Q = P*(flux s z * X)*Q at he
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (P * X), hh, Matrix.mul_smul,
    ← Matrix.mul_assoc P, ha, Matrix.smul_mul, Matrix.smul_mul] at he
  exact (smul_eq_zero.mp (show (branch d h w z - branch d g k z) • (P * X * Q) = 0
    by rw [sub_smul,he,sub_self])).resolve_left (sub_ne_zero.mpr hn)

end Transpose.Paths
