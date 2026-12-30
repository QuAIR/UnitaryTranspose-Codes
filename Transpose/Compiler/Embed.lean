module

public import Transpose.Compiler.House
public import Transpose.Compiler.Sum

@[expose] public section

/-! Memory enlargement and specialization of the common Gram isometry
to the unknown-unitary indexed frames. -/
noncomputable section
set_option autoImplicit false
open Matrix
open scoped Kronecker
namespace Transpose.Compiler
variable {m n d q : ℕ}

def emb (h : m ≤ n) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j => if i = Fin.castLE h j then 1 else 0

theorem emb_iso (h : m ≤ n) : Iso (emb h) := by
  unfold Iso
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp [emb, (Fin.castLE_injective h).eq_iff, eq_comm]

def widen (d : ℕ) (A : Matrix (Fin n) (Fin m) ℂ) :
    Matrix (Register d n) (Register d m) ℂ := A ⊗ₖ (1 : Op d)

theorem widen_iso (d : ℕ) {A : Matrix (Fin n) (Fin m) ℂ} (ha : Iso A) :
    Iso (widen d A) := by
  unfold Iso at *
  unfold widen
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ha,
    conjTranspose_one, Matrix.one_mul, one_kronecker_one]

theorem widen_forward (A : Matrix (Fin n) (Fin m) ℂ) (U : Op d) :
    forward n U * widen d A = widen d A * forward m U := by
  unfold forward widen
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_one]

theorem gram_iso {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    {A : Matrix β α ℂ} (ha : Iso A) (W : Op d → Matrix α (Fin d) ℂ) :
    gram (fun U => A * W U) = gram W := by
  funext U V
  unfold gram
  rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (W U)ᴴ, show Aᴴ*A=1 from ha,
    Matrix.mul_one]

theorem transport_frames {A B : Op d → Frame d m} (h : EqOn (gram A) (gram B)) :
    ∃ M : Matrix (Register d m) (Register d m) ℂ, Iso M ∧
      ∀ U : Op d, Iso U → M * A U = B U := by
  let I := {U : Op d // Iso U} × Fin d
  let f (W : Op d → Frame d m) (i : I) := (W i.1.val).col i.2
  have he : ∀ i j, star (f A i) ⬝ᵥ f A j = star (f B i) ⬝ᵥ f B j := by
    intro i j
    exact congrArg (fun T => T i.2 j.2) (h i.1.val j.1.val i.1.property j.1.property)
  obtain ⟨M,hM,hm⟩ := transport_unitary (f A) (f B) he
  refine ⟨M,hM,?_⟩
  intro U hu
  ext a j
  exact congrFun (hm (⟨U,hu⟩,j)) a

theorem bridge {A : Op d → Frame d m} {B : Op d → Frame d n}
    (h : EqOn (gram A) (gram B)) :
    ∃ M : Matrix (Register d (m+n)) (Register d m) ℂ, Iso M ∧
      ∀ U : Op d, Iso U → M * A U = widen d (emb (Nat.le_add_left n m)) * B U := by
  let X := widen d (emb (Nat.le_add_right m n))
  let Y := widen d (emb (Nat.le_add_left n m))
  have hx : Iso X := widen_iso d (emb_iso _)
  have hy : Iso Y := widen_iso d (emb_iso _)
  have he : EqOn (gram (fun U => X * A U)) (gram (fun U => Y * B U)) := by
    rw [gram_iso hx, gram_iso hy]; exact h
  obtain ⟨M,hM,hm⟩ := transport_frames he
  refine ⟨M*X,hM.comp hx,?_⟩
  intro U hu
  rw [Matrix.mul_assoc]
  exact hm U hu

theorem post {W : Op d → Frame d m} (hw : Realizes d q m W)
    {A : Matrix (Register d n) (Register d m) ℂ} (ha : Iso A) :
    Realizes d q n (fun U => A * W U) := by
  induction hw with
  | initial _ h => exact .initial _ (ha.comp h)
  | next prev B hb _ =>
    simp only [← Matrix.mul_assoc A B]
    exact .next prev _ (ha.comp hb)

def env (d : ℕ) (e : Fin m → ℂ) : Frame d m :=
  Matrix.of fun ai j => e ai.1 * (1 : Op d) ai.2 j

theorem env_gram (d : ℕ) (e f : Fin m → ℂ) :
    (env d e)ᴴ * env d f = (∑ i, star (e i) * f i) • (1 : Op d) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp [env, Matrix.one_apply, mul_ite, ite_mul, eq_comm]

theorem env_iso (d : ℕ) {e : Fin m → ℂ} (he : Normalized e) : Iso (env d e) := by
  unfold Iso
  rw [env_gram, show (∑ i, star (e i) * e i) = 1 from he, one_smul]

theorem widen_env (d : ℕ) (A : Matrix (Fin n) (Fin m) ℂ) (e : Fin m → ℂ) :
    widen d A * env d e = env d (A *ᵥ e) := by
  ext ⟨a,i⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [widen, env, Matrix.one_apply, mul_ite, ite_mul, Matrix.mulVec, dotProduct]

theorem env_target (U : Op d) (e : Fin m → ℂ) : env d e * Uᵀ = target U e := by
  ext ⟨a,i⟩ j
  simp [env, target, Matrix.mul_apply, Matrix.one_apply, mul_ite, ite_mul]

theorem norm_pad {A : Matrix (Fin n) (Fin m) ℂ} (ha : Iso A) {e : Fin m → ℂ}
    (he : Normalized e) : Normalized (A *ᵥ e) :=
  (iso_mv ha e e).trans he

theorem bar_right {U : Op d} (hu : Iso U) : bar U * Uᵀ = 1 := by
  have he : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  rw [bar, ← Matrix.conjTranspose_transpose, ← transpose_mul, he, transpose_one]

theorem bar_gram (d : ℕ) : gram (@bar d) = start d := by
  funext U V
  unfold gram start bar
  have h : (Uᴴ * V).map star = Uᴴ.map star * V.map star :=
    Matrix.map_mul (f := starRingEnd ℂ)
  rw [h]
  rfl

end Transpose.Compiler
