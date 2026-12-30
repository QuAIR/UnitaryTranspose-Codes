module

public import Transpose.Paths.SwapBlock

@[expose] public section

/-! Partial trace over a final finite factor and the adjacent swap. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths
open Matrix Finset
open scoped Kronecker
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def up (κ : Type) [DecidableEq κ] (X : Sq ι) : Sq (ι × κ) :=
  X ⊗ₖ (1 : Sq κ)

def last (M : Sq (ι × κ)) : Sq ι :=
  Matrix.of fun i j => ∑ k, M (i,k) (j,k)

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] in
@[simp] theorem last_apply (M : Sq (ι × κ)) (i j : ι) :
    last M i j = ∑ k, M (i,k) (j,k) := rfl

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
@[simp] theorem up_apply (X : Sq ι) (i j : ι) (k l : κ) :
    up κ X (i,k) (j,l) = if k = l then X i j else 0 := by
  simp [up, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [DecidableEq ι] in
@[simp] theorem up_mul (X Y : Sq ι) : up κ (X * Y) = up κ X * up κ Y := by
  rw [up, up, up, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
@[simp] theorem up_adj (X : Sq ι) : (up κ X)ᴴ = up κ Xᴴ := by
  rw [up, conjTranspose_kronecker, conjTranspose_one]; rfl

omit [Fintype ι] [Fintype κ] in
@[simp] theorem up_one : up κ (1 : Sq ι) = 1 := by rw [up, one_kronecker_one]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
@[simp] theorem up_zero : up κ (0 : Sq ι) = 0 := by ext ⟨i,k⟩ ⟨j,l⟩; simp

omit [DecidableEq ι] in
theorem up_left (X : Sq ι) (M : Sq (ι × κ)) (i j : ι) (k l : κ) :
    (up κ X * M) (i,k) (j,l) = ∑ x, X i x * M (x,k) (j,l) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [ite_mul]

omit [DecidableEq ι] in
theorem up_right (X : Sq ι) (M : Sq (ι × κ)) (i j : ι) (k l : κ) :
    (M * up κ X) (i,k) (j,l) = ∑ x, M (i,k) (x,l) * X x j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [mul_ite]

omit [DecidableEq ι] in
@[simp] theorem last_left (X : Sq ι) (M : Sq (ι × κ)) :
    last (up κ X * M) = X * last M := by
  ext i j
  simp only [last_apply, up_left]
  rw [Matrix.mul_apply]
  simp only [last_apply, Finset.mul_sum]
  rw [sum_comm]

omit [DecidableEq ι] in
@[simp] theorem last_right (X : Sq ι) (M : Sq (ι × κ)) :
    last (M * up κ X) = last M * X := by
  ext i j
  simp only [last_apply, up_right]
  rw [Matrix.mul_apply]
  simp only [last_apply, Finset.sum_mul]
  rw [sum_comm]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem last_up (X : Sq ι) : last (up κ X) = (Fintype.card κ : ℝ) • X := by
  ext i j
  simp [Complex.real_smul]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem last_zero : last (0 : Sq (ι × κ)) = 0 := by ext; simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem last_smul (a : ℝ) (M : Sq (ι × κ)) : last (a • M) = a • last M := by
  ext i j
  simp [Finset.smul_sum]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem last_sum {α : Type} (s : Finset α) (F : α → Sq (ι × κ)) :
    last (∑ a ∈ s, F a) = ∑ a ∈ s, last (F a) := by
  ext i j
  simp only [last_apply, Matrix.sum_apply]
  rw [sum_comm]

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_last (M : Sq (ι × κ)) : trace (last M) = trace M := by
  simp [Matrix.trace, Fintype.sum_prod_type]

def flipIdx (x : (ι × κ) × κ) := ((x.1.1,x.2),x.1.2)

def swap (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : Sq ((ι × κ) × κ) :=
  Matrix.of fun x y => if flipIdx x = y then 1 else 0

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem flip_twice (x : (ι × κ) × κ) : flipIdx (flipIdx x) = x := rfl

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem flip_eq (x y : (ι × κ) × κ) : flipIdx x = y ↔ flipIdx y = x :=
  ⟨fun h => by rw [← h, flip_twice], fun h => by rw [← h, flip_twice]⟩

@[simp] theorem swap_left (M : Sq ((ι × κ) × κ)) (x y : (ι × κ) × κ) :
    (swap ι κ * M) x y = M (flipIdx x) y := by
  rw [Matrix.mul_apply]
  simp [swap, ite_mul]

@[simp] theorem swap_right (M : Sq ((ι × κ) × κ)) (x y : (ι × κ) × κ) :
    (M * swap ι κ) x y = M x (flipIdx y) := by
  rw [Matrix.mul_apply]
  simp only [swap, of_apply, flip_eq _ y, mul_ite, mul_one, mul_zero]
  simp

omit [Fintype ι] [Fintype κ] in
@[simp] theorem swap_adj : (swap ι κ)ᴴ = swap ι κ := by
  ext x y
  simp only [conjTranspose_apply, swap, of_apply, flip_eq y x]
  split <;> simp

@[simp] theorem swap_swap : swap ι κ * swap ι κ = 1 := by
  ext x y
  rw [swap_left]
  by_cases hh : x = y <;> simp [swap, Matrix.one_apply, hh]

omit [Fintype ι] in
@[simp] theorem last_swap : last (swap ι κ) = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  rw [last_apply, Finset.sum_eq_single k]
  · simp [swap, flipIdx, Matrix.one_apply]
  · intro m _ hn
    simp [swap,flipIdx, Ne.symm hn]
  · simp

theorem last_interchange (X : Sq (ι × κ)) :
    last (swap ι κ * up κ X * swap ι κ) = up κ (last X) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  by_cases h : k = l <;> simp [flipIdx, h]

end Transpose.Paths
