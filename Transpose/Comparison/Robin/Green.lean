module

public import Transpose.Comparison.Robin.Spatial

@[expose] public section

/-! The response to a single positive source at an upper endpoint. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open scoped Classical
variable {I : Type} (d : Hills I)

def flip : (I → Line) →ₗ[ℝ] (I → Line) where
  toFun F j := ((F j).1,-(F j).2)
  map_add' F G := by ext <;> simp [add_comm]
  map_smul' c F := by ext <;> simp

variable (F : I → Line)
@[simp] theorem flip_flip : flip (flip F) = F := by
  funext i
  change ((F i).1, - -(F i).2) = F i
  rw [neg_neg]
@[simp] theorem at_flip (i : I) (t : ℝ) : atL (flip F i) t = atL (F i) (-t) := by
  change (F i).1 - -(F i).2 * t = _
  rw [neg_mul,atL,mul_neg]

theorem read_flip (o : Option I) (t : ℝ) : read (flip F) o t 0 = read F o (-t) 0 := by
  cases o <;> simp

variable [Fintype I]
theorem lin_up (i : I) : (d.linOp F i).1 = d.packet F i (d.hi i) := rfl
theorem lin_dn (i : I) : (d.linOp F i).2 = d.rev.packet (flip F) i (d.rev.hi i) := by
  change atL (F i) (d.lo i)-read F (d.rev.prev i) (d.lo i) 0 = _
  rw [packet,at_flip,read_flip,rev_hi,neg_neg]

def impulse (i : I) : I → Line :=
  ((LinearMap.surjective_of_injective d.op_injective)
    (fun j => ((if j=i then 1 else 0 : ℝ),(0:ℝ)))).choose

theorem impulse_val (i j : I) :
    d.linOp (d.impulse i) j = ((if j=i then 1 else 0 : ℝ),(0:ℝ)) :=
  congrFun ((LinearMap.surjective_of_injective d.op_injective)
    (fun k => ((if k=i then 1 else 0 : ℝ),(0:ℝ)))).choose_spec j

theorem impulse_up (i j : I) : d.packet (d.impulse i) j (d.hi j) = if j=i then 1 else 0 :=
  congrArg Prod.fst (d.impulse_val i j)
theorem impulse_dn (i j : I) :
    atL (d.impulse i j) (d.lo j) = read (d.impulse i) (d.nextR j) (d.lo j) 0 :=
  sub_eq_zero.mp (congrArg Prod.snd (d.impulse_val i j))

def Positive := ∀ i t, d.lo i ≤ t → t ≤ d.hi i → 0 ≤ atL (F i) t

omit [Fintype I] in
theorem positive_flip (h : d.Positive F) : d.rev.Positive (flip F) := by
  intro i t ht hu
  rw [rev_lo] at ht
  rw [rev_hi] at hu
  rw [at_flip]
  exact h i _ (by linarith) (by linarith)

theorem impulse_pos (i : I) : d.Positive (d.impulse i) := by
  have hu (j : I) : atL ((-d.impulse i) j) (d.hi j) ≤
      read (-d.impulse i) (d.prev j) (d.hi j) 0 := by
    apply sub_nonpos.mp
    change (d.linOp (-d.impulse i) j).1 ≤ 0
    rw [map_neg,Pi.neg_apply,d.impulse_val,Prod.fst_neg]
    simp only [neg_nonpos]
    split_ifs <;> norm_num
  have hl (j : I) : atL ((-d.impulse i) j) (d.lo j) ≤
      read (-d.impulse i) (d.nextR j) (d.lo j) 0 := by
    apply sub_nonpos.mp
    change (d.linOp (-d.impulse i) j).2 ≤ 0
    rw [map_neg,Pi.neg_apply,d.impulse_val,Prod.snd_neg,neg_zero]
  intro j t ht hu'
  have he := d.nonpos hu hl j t ht hu'
  rwa [Pi.neg_apply,at_neg,neg_nonpos] at he

theorem impulse_hi (i : I) : 1 ≤ atL (d.impulse i i) (d.hi i) := by
  have h := d.impulse_up i i
  rw [packet,ite_eq_left rfl] at h
  cases he : d.prev i with
  | none => rw [he,read_none] at h;linarith
  | some j =>
    rw [he,read_some] at h
    obtain ⟨_,h1,h2⟩ := d.prev_some he
    linarith only [h,d.impulse_pos i j _ h1.le h2]
end Transpose.Robin.Fit.Hills
