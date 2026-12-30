module

public import Transpose.Paths.Route.Basic
public import Transpose.Paths.Resolve

@[expose] public section

/-! Kernels only depend on the intertwining class. In particular the cross
terms supported between different first children vanish after the query. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Compiler Matrix Finset
open scoped Kronecker ComplexOrder
variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] {d : ℕ}
variable {R : Op d → Sq α} {R' : Op d → Sq γ}

omit [DecidableEq α] [DecidableEq γ] in
theorem bare_move {D : Matrix γ α ℂ}
    (hD : ∀ U V, Iso U → Iso V → (R' U)ᴴ * R' V * D = D * ((R U)ᴴ * R V))
    (M : Matrix (α × Fin d) (γ × Fin d) ℂ) :
    EqOn (bare R' ((D ⊗ₖ (1 : Op d))*M)) (bare R (M*(D ⊗ₖ (1 : Op d)))) := by
  intro U V hu hv
  ext i j
  let E := Matrix.single i j (1:ℂ)
  change trace ((((R' U)ᴴ * R' V) ⊗ₖ E) * ((D ⊗ₖ (1 : Op d)) * M)) =
    trace ((((R U)ᴴ * R V) ⊗ₖ E) * (M * (D ⊗ₖ (1 : Op d))))
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hD U V hu hv,
    ← Matrix.mul_assoc _ M, Matrix.trace_mul_cycle _ M, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq α] [DecidableEq γ] in
theorem edge_congr {D : Matrix γ α ℂ} {P : Sq (α × Fin d)} {Q : Sq (γ × Fin d)}
    (hD : ∀ U, Iso U → R' U * D = D * R U)
    (hA : ∀ U, Iso U → R U * Dᴴ = Dᴴ * R' U)
    (hp : ((Dᴴ * D) ⊗ₖ (1 : Op d))*P = P)
    (hq : Q = (D ⊗ₖ (1 : Op d))*P*(Dᴴ ⊗ₖ (1 : Op d))) :
    EqOn (edge R P) (edge R' Q) := by
  have h (U V : Op d) (hu : Iso U) (hv : Iso V) :
      (R U)ᴴ * R V * Dᴴ = Dᴴ * ((R' U)ᴴ * R' V) := by
    have he := congrArg Matrix.conjTranspose (hD U hu)
    rw [conjTranspose_mul,conjTranspose_mul] at he
    rw [Matrix.mul_assoc, hA V hv, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc]
  have hq' : trace Q = trace P := by
    rw [hq, Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hp]
  have h' := bare_move h ((D ⊗ₖ (1 : Op d))*P)
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hp, ← hq] at h'
  intro U V hu hv
  simp only [edge, Pi.smul_apply, hq', h' U V hu hv]

omit [DecidableEq α] in
theorem bare_slide {P : Sq α} (hp : Proj P)
    (hR : ∀ U, Iso U → R U * P = P * R U) (M : Sq (α × Fin d)) :
    EqOn (bare R (up (Fin d) P * M)) (bare R (M * up (Fin d) P)) := by
  apply bare_move
  intro U V hu hv
  have he := congrArg Matrix.conjTranspose (hR U hu)
  rw [conjTranspose_mul,conjTranspose_mul,hp.adj] at he
  rw [Matrix.mul_assoc, hR V hv, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc]

omit [Fintype α] [DecidableEq α] in
theorem route_last_adj {κ : Type} [Fintype κ] (M : Sq (α × κ)) :
    last Mᴴ = (last M)ᴴ := by
  ext i j
  simp [star_sum]

omit [DecidableEq α] in
theorem support_of_gram {T L : Sq α} (p : Proj L) (h : Tᴴ*T = L) :
    T * L = T := by
  have hh : Tᴴ * (T*L - T) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, h, p.idempotent, sub_self]
  rw [← sub_eq_zero, ← Matrix.conjTranspose_mul_self_eq_zero,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    Matrix.mul_assoc, hh, Matrix.mul_zero, sub_self]

theorem route_off {P Q : Sq α} {L L' T : Sq (α × Fin d)}
    (hP : Proj P) (ho : P*Q = 0) (hR : ∀ U, Iso U → R U * P = P * R U)
    (hL : Proj L) (hPL : up (Fin d) P * L = L) (hQL : up (Fin d) Q * L' = L')
    (hT : Tᴴ*T = L) (hT' : T*Tᴴ = L') :
    EqOn (bare R T) 0 ∧ EqOn (bare R Tᴴ) 0 := by
  have tl := support_of_gram hL hT
  have tl' : L'*T=T := by rw [← hT', Matrix.mul_assoc, hT, tl]
  have left : up (Fin d) P * T = 0 := by
    have h : up (Fin d) Q * T = T := by
      calc
        _ = up (Fin d) Q * (L' * T) := by rw [tl']
        _ = T := by rw [← Matrix.mul_assoc, hQL, tl']
    calc
      _ = up (Fin d) P * (up (Fin d) Q * T) := by rw [h]
      _ = 0 := by rw [← Matrix.mul_assoc, ← up_mul, ho, up_zero, Matrix.zero_mul]
  have right : T * up (Fin d) P = T := by
    have h := congrArg Matrix.conjTranspose hPL
    rw [conjTranspose_mul, hL.adj, up_adj, hP.adj] at h
    calc
      _ = T * L * up (Fin d) P := by rw [tl]
      _ = T := by rw [Matrix.mul_assoc, h, tl]
  constructor
  · have h := bare_slide hP hR T
    rw [left, right, bare_zero] at h
    exact h.symm
  · have ha := congrArg Matrix.conjTranspose left
    have hb := congrArg Matrix.conjTranspose right
    rw [conjTranspose_mul,up_adj,hP.adj,conjTranspose_zero] at ha
    rw [conjTranspose_mul,up_adj,hP.adj] at hb
    have h := bare_slide hP hR Tᴴ
    rw [ha,hb,bare_zero] at h
    exact h

end Transpose.Paths
