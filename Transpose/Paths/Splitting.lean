module

public import Transpose.Paths.Swap
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-! Finite spectral resolutions indexed by all reals with zero off the support. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Finset Matrix
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B S : Sq ι}

structure Split (A : Sq ι) where
  p : ℝ → Sq ι
  support : Finset ℝ
  herm : Aᴴ = A
  proj : ∀ a, Proj (p a)
  act : ∀ a, A * p a = a • p a
  total : ∑ a ∈ support, p a = 1

theorem split_exists (ha : Aᴴ = A) : Nonempty (Split A) := by
  classical
  have h : A.IsHermitian := ha
  let u := Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary
  let x := h.eigenvalues
  let e (a : ℝ) (i : ι) : ℂ := if x i = a then 1 else 0
  let s := univ.image x
  refine ⟨⟨fun a => u (diagonal (e a)), s, ha, ?_, ?_, ?_⟩⟩
  · intro a
    constructor
    · rw [← star_eq_conjTranspose, ← map_star]
      congr 1
      ext i j
      rw [star_eq_conjTranspose, conjTranspose_apply]
      by_cases h : i = j
      · subst j; simp [e]
      simp [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
    · rw [← map_mul, diagonal_mul_diagonal]
      congr 2
      funext i
      by_cases hi : x i = a <;> simp [e,hi]
  · intro a
    have ha' : A = u (diagonal fun i => (x i : ℂ)) := h.spectral_theorem
    conv_lhs => lhs; rw [ha']
    rw [← map_mul, diagonal_mul_diagonal, ← Complex.coe_smul, ← map_smul, ← diagonal_smul]
    congr 2
    funext i
    by_cases hi : x i = a <;> simp [e,hi]
  · rw [← map_sum, ← map_one u]
    congr 1
    ext i j
    rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst j
      have hm : x i ∈ s := mem_image_of_mem x (mem_univ i)
      simp [e,hm]
    · simp [hij]

namespace Split
variable (s : Split A) {a b : ℝ}

theorem orth (hn : a ≠ b) : s.p a * s.p b = 0 :=
  sep s.herm (s.proj a) (s.act a) (s.act b) hn

theorem select {Q : Sq ι} (hv : A*Q = a • Q) : s.p a * Q = Q := by
  have h : (∑ b ∈ s.support, s.p b * Q) = Q := by
    rw [← Matrix.sum_mul, s.total, Matrix.one_mul]
  by_cases ha : a ∈ s.support
  · rw [sum_eq_single_of_mem a ha (fun b _ hn => sep s.herm (s.proj b) (s.act b) hv hn)] at h
    exact h
  · have hz : Q = 0 := by
      refine h.symm.trans (sum_eq_zero ?_)
      intro b hb
      exact sep s.herm (s.proj b) (s.act b) hv (by rintro rfl; contradiction)
    simp [hz]

theorem absent (hn : a ∉ s.support) : s.p a = 0 := by
  calc
    _ = (∑ b ∈ s.support, s.p b) * s.p a := by rw [s.total, Matrix.one_mul]
    _ = 0 := by
      rw [Matrix.sum_mul]
      exact sum_eq_zero fun b hb => s.orth (by rintro rfl; contradiction)

theorem commutes (a : ℝ) (hc : B*A = A*B) : B * s.p a = s.p a * B := by
  have hx {C : Sq ι} (h : C*A = A*C) : s.p a * (C*s.p a) = C*s.p a := by
    apply s.select
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, s.act, Matrix.mul_smul]
  have h' : Bᴴ*A = A*Bᴴ := by
    simpa only [conjTranspose_mul, s.herm] using congrArg Matrix.conjTranspose hc.symm
  have hy := congrArg Matrix.conjTranspose (hx h')
  simp only [conjTranspose_mul, (s.proj a).adj, conjTranspose_conjTranspose] at hy
  rw [← hx hc, ← Matrix.mul_assoc, hy]

theorem unique (s' : Split A) (a : ℝ) : s.p a = s'.p a := by
  have h := congrArg Matrix.conjTranspose (s'.select (s.act a))
  simp only [conjTranspose_mul, (s'.proj a).adj, (s.proj a).adj] at h
  exact h.symm.trans (s.select (s'.act a))

end Split

omit [DecidableEq ι] in
theorem Proj.product {P Q : Sq ι} (hp : Proj P) (hq : Proj Q) (hc : P*Q = Q*P) :
    Proj (P*Q) := by
  constructor
  · rw [conjTranspose_mul, hp.adj, hq.adj, hc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q P, ← hc, Matrix.mul_assoc P Q Q,
      hq.idempotent, ← Matrix.mul_assoc, hp.idempotent]

theorem joint_of_split (s : Split A) (t : Split B) (hc : A*B = B*A) (a b : ℝ) :
    Joint A B (s.p a * t.p b) a b := by
  have h1 : B * s.p a = s.p a * B := s.commutes a hc.symm
  have h2 : s.p a * t.p b = t.p b * s.p a := t.commutes _ h1.symm
  exact ⟨(s.proj a).product (t.proj b) h2, by rw [← Matrix.mul_assoc, s.act, Matrix.smul_mul],
    by rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, t.act, Matrix.mul_smul]⟩

end Transpose.Paths
