module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Transpose.Paths.SectorTower
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-! A trace-one orthogonal projection splits through a single coordinate.
The same splitting computes the determinant of every line rotation. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Cells
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι}

theorem Line.factor (h : Line P) :
    ∃ (X : Matrix ι (Fin 1) ℂ) (Y : Matrix (Fin 1) ι ℂ), P = X * Y ∧ Y * X = 1 := by
  have hcol : ∃ x, P *ᵥ x ≠ 0 := by
    by_contra! hn
    have hz : P = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [hn, Matrix.zero_mulVec]
    have ht := h.unit
    simp [hz] at ht
  obtain ⟨v, hv⟩ := hcol
  let w := P *ᵥ v
  have hw : P *ᵥ w = w := by rw [show w = P *ᵥ v from rfl, mulVec_mulVec, h.idempotent]
  let Q := point w
  have hq : Line Q := point_line hv
  have h₁ : P * Q = Q := by
    unfold Q point
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hw]
  have h₂ : Q * P = Q := by
    simpa only [conjTranspose_mul, hq.adj, h.adj] using congrArg Matrix.conjTranspose h₁
  have hpq : Proj (P-Q) := by
    constructor
    · rw [conjTranspose_sub, h.adj, hq.adj]
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h.idempotent,
        h₁, h₂, hq.idempotent, sub_self, sub_zero]
  have he : P = Q := by
    by_contra hn
    have ht := hpq.pos_trace (sub_ne_zero.mpr hn)
    simp [Matrix.trace_sub, h.unit, hq.unit] at ht
  let X : Matrix ι (Fin 1) ℂ := Matrix.of fun i _ => (star w ⬝ᵥ w)⁻¹ * w i
  let Y : Matrix (Fin 1) ι ℂ := Matrix.of fun _ i => star (w i)
  have hxy : P = X * Y := by
    rw [he]
    ext i j
    simp [Q, point, Matrix.vecMulVec_apply, X, Y, Matrix.mul_apply, mul_assoc]
  refine ⟨X,Y,hxy,?_⟩
  have ht := h.unit
  rw [hxy, trace_mul_comm] at ht
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  rw [hi, hj, Matrix.one_apply, ite_eq_left rfl]
  simpa [Matrix.trace] using ht

theorem Line.rank_one (h : Line P) : P.rank = 1 := by
  obtain ⟨X,Y,hxy,hyx⟩ := h.factor
  have h₁ : P.rank ≤ 1 := by
    rw [hxy]
    exact (rank_mul_le_left X Y).trans (by simpa using X.rank_le_card_width)
  have h₂ : Y * P * X = 1 := by
    rw [hxy, ← Matrix.mul_assoc Y X Y, hyx, Matrix.one_mul, hyx]
  have h₃ := (rank_mul_le_left (Y*P) X).trans (rank_mul_le_right Y P)
  rw [h₂, Matrix.rank_one, Fintype.card_fin] at h₃
  exact le_antisymm h₁ h₃

theorem Line.det_turn (h : Line P) (z : ℂ) : (turn P z).det = z := by
  obtain ⟨X,Y,hxy,hyx⟩ := h.factor
  have he : turn P z = 1 + ((z-1) • X) * Y := by
    rw [turn, Matrix.smul_mul, ← hxy, sub_smul, one_smul]
    abel
  rw [he, det_one_add_mul_comm, Matrix.mul_smul, hyx, Matrix.det_fin_one]
  simp

variable {d k : ℕ} {T : Theory d}

theorem Sector.det_rect (p : Sector T) (he : p.h = rect d k) (hk : 1 ≤ k)
    {U : Op d} (hu : Iso U) : T.R U * p.P = U.det^(k-1) • p.P := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  apply turn_induction (fun X => T.R X * p.P = X.det^n • p.P) _ _ hu
  · rw [T.one, Matrix.one_mul, det_one, one_pow, one_smul]
  · intro Q z V hq hz _ hv
    have hrot : T.R (turn Q z) * p.P = z^n • p.P := by
      have h₁ := (T.modes hq).eigen_phase (p.gen_rect he hq) hz
      have h₂ := congrArg (fun M => star z • M) h₁
      rw [Matrix.smul_mul,smul_smul, show star z * z = 1 from hz, one_smul,
        smul_smul, pow_succ', ← mul_assoc, show star z * z = 1 from hz, one_mul] at h₂
      exact h₂
    rw [T.mul, Matrix.mul_assoc, hv, Matrix.mul_smul, hrot, det_mul,
      hq.det_turn, mul_pow, smul_smul, mul_comm]

end Transpose.Paths
