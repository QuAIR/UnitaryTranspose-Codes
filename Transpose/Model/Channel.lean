module

public import Transpose.Compiler.Embed

@[expose] public section

/-! Relating equality of the data channel to input-independent final memory. -/
noncomputable section
set_option autoImplicit false
namespace Transpose
open Matrix Compiler
variable {d m q : ℕ} {W : Op d → Frame d m} {A : Frame d m} {U : Op d}

/-- The output channel after tracing out the memory. On basis matrices
the coefficients are the entries of the unnormalized Choi matrix. -/
def data (A : Frame d m) (X : Op d) : Op d :=
  Matrix.of fun i k => ∑ j, ∑ l, (∑ a, A (a,i) j * star (A (a,k) l)) * X j l

def ChoiExact (A : Frame d m) (U : Op d) : Prop :=
  ∀ i k j l, (∑ a, A (a,i) j * star (A (a,k) l)) = U j i * star (U l k)

theorem data_iff : (∀ X, data A X = Uᵀ * X * bar U) ↔ ChoiExact A U := by
  constructor
  · intro hd i k j l
    let X : Op d := Matrix.of fun p q => if p=j ∧ q=l then 1 else 0
    have he := congrFun (congrFun (hd X) i) k
    simpa [data,X,Matrix.mul_apply,bar,ite_and,mul_ite,ite_mul] using he
  · intro hc X
    ext i k
    unfold ChoiExact at hc
    simp only [data,Matrix.of_apply,hc]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,bar,Matrix.map_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem target_choi {e : Fin m → ℂ} (he : Normalized e) (U : Op d) :
    ChoiExact (target U e) U := by
  intro i k j l
  have h : (∑ a, star (e a) * e a) = 1 := he
  calc
    _ = (∑ a, star (e a) * e a) * (U j i * star (U l k)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [target,Matrix.of_apply,star_mul]
      ring
    _ = _ := by rw [h,one_mul]

def basisEnv (b : Fin m) (a : Fin m) : ℂ := if a=b then 1 else 0

theorem norm_basisEnv (b : Fin m) : Normalized (basisEnv b) := by
  simp [Normalized,basisEnv]

theorem choi_target (b : Fin m) (h : ChoiExact A U) :
    ∃ e : Fin m → ℂ, Normalized e ∧ A = target U e := by
  let V (B : Frame d m) (p : Fin d × Fin d) := fun a : Fin m => B (a,p.1) p.2
  have he (B : Frame d m) (hb : ChoiExact B U) (p r : Fin d × Fin d) :
      star (V B p) ⬝ᵥ V B r = U r.2 r.1 * star (U p.2 p.1) := by
    rw [← hb r.1 p.1 r.2 p.2]
    exact Finset.sum_congr rfl (fun a _ => mul_comm _ _)
  obtain ⟨M,hm,hv⟩ := transport_unitary (V (target U (basisEnv b))) (V A)
    (fun p r => (he _ (target_choi (norm_basisEnv b) U) p r).trans (he A h p r).symm)
  refine ⟨M *ᵥ basisEnv b,norm_pad hm (norm_basisEnv b),?_⟩
  ext ⟨a,i⟩ j
  have hh := congrFun (hv (i,j)) a
  simp only [V,target,Matrix.of_apply,Matrix.mulVec,dotProduct] at hh ⊢
  rw [←hh,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem memory_nonempty (hd : 0 < d) (hw : Realizes d q m W) : 0 < m := by
  by_contra! hy
  obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hy
  let i : Fin d := ⟨0,hd⟩
  have hx := hw.iso (U := 1) (by simp [Iso])
  unfold Iso at hx
  have hh := congrFun (congrFun hx i) i
  simp [Matrix.mul_apply] at hh

theorem exact_free_iff (hd : 0 < d) (hw : Realizes d q m W) :
    Exact .free W ↔ ∀ U, Iso U → ∀ X, data (W U) X = Uᵀ * X * bar U := by
  constructor
  · intro h U hu
    obtain ⟨e,he,ha⟩ := h U hu
    rw [ha]
    exact data_iff.mpr (target_choi he _)
  · intro h U hu
    exact choi_target ⟨0,memory_nonempty hd hw⟩ (data_iff.mp (h U hu))

end Transpose
