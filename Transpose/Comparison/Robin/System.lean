module

public import Transpose.Comparison.Robin.Hills
public import Transpose.Comparison.Robin.Maximum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! The finite affine system, including the empty system. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit
variable {I : Type}

def read (F : I → Line) (i : Option I) (x k : ℝ) : ℝ :=
  i.elim k fun j => atL (F j) x
@[simp] theorem read_none (F : I → Line) (x k : ℝ) : read F none x k = k := rfl
@[simp] theorem read_some (F : I → Line) (j : I) (x k : ℝ) :
    read F (some j) x k = atL (F j) x := rfl

namespace Hills
variable [Fintype I] (d : Hills I)

theorem nonpos {F : I → Line}
    (hu : ∀ i, atL (F i) (d.hi i) ≤ read F (d.prev i) (d.hi i) 0)
    (hl : ∀ i, atL (F i) (d.lo i) ≤ read F (d.nextR i) (d.lo i) 0) :
    ∀ i t, d.lo i ≤ t → t ≤ d.hi i → atL (F i) t ≤ 0 := by
  have h := maximum (fun _ : I => True) d.lo d.hi d.a F
  suffices h' : ∀ i, True → ∀ x, d.lo i ≤ x → x ≤ d.hi i → atL (F i) x ≤ 0 from
    fun i => h' i trivial
  apply h
  · intro i _ hp
    have hg := hu i
    cases he : d.prev i with
    | none => rw [he,read_none] at hg;exact False.elim (hp.not_ge hg)
    | some j =>
      rw [he,read_some] at hg
      obtain ⟨h1,h2,h3⟩ := d.prev_some he
      exact ⟨j,trivial,h1,h2,h3,hg⟩
  · intro i _ hp
    have hg := hl i
    cases he : d.nextR i with
    | none => rw [he,read_none] at hg;exact False.elim (hp.not_ge hg)
    | some j =>
      rw [he,read_some] at hg
      obtain ⟨h1,h2,h3⟩ := d.next_some he
      exact ⟨j,trivial,h1,h2,h3,hg⟩

def linOp : (I → Line) →ₗ[ℝ] (I → Line) where
  toFun F i := (atL (F i) (d.hi i) - read F (d.prev i) (d.hi i) 0,
                atL (F i) (d.lo i) - read F (d.nextR i) (d.lo i) 0)
  map_add' f g := by
    funext i
    apply Prod.ext
    · cases he : d.prev i <;> simp [read,atL,he] <;> ring
    · cases he : d.nextR i <;> simp [read,atL,he] <;> ring
  map_smul' c f := by
    funext i
    apply Prod.ext
    · cases he : d.prev i <;> simp [read,atL,he] <;> ring
    · cases he : d.nextR i <;> simp [read,atL,he] <;> ring

theorem op_zero (F : I → Line) (h : d.linOp F = 0) :
    ∀ i t, d.lo i ≤ t → t ≤ d.hi i → atL (F i) t ≤ 0 := by
  apply d.nonpos
  · intro i
    exact sub_nonpos.mp (le_of_eq (congrArg Prod.fst (congrFun h i)))
  · intro i
    exact sub_nonpos.mp (le_of_eq (congrArg Prod.snd (congrFun h i)))

theorem op_injective : Function.Injective d.linOp := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro F he
  have h := d.op_zero F he
  have g := d.op_zero (-F) (by rw [map_neg,he,neg_zero])
  funext i
  have hc (t : ℝ) (hl : d.lo i ≤ t) (hu : t ≤ d.hi i) : atL (F i) t = 0 := by
    have hk := g i t hl hu
    rw [Pi.neg_apply,at_neg] at hk
    exact le_antisymm (h i t hl hu) (neg_nonpos.mp hk)
  exact at_zero _ (d.width i) (hc _ le_rfl (d.width i).le) (hc _ (d.width i).le le_rfl)

structure Solution (F : I → Line) : Prop where
  top : ∀ i, atL (F i) (d.hi i) = read F (d.prev i) (d.hi i) 0
  bot : ∀ i, atL (F i) (d.lo i) = read F (d.nextR i) (d.lo i) 1

theorem exists_solution : ∃ F, d.Solution F := by
  obtain ⟨F,hF⟩ := (LinearMap.surjective_of_injective d.op_injective)
    (fun i => ((0:ℝ),(d.nextR i).elim (1:ℝ) (fun _ => 0)))
  refine ⟨F,fun i => sub_eq_zero.mp (congrArg Prod.fst (congrFun hF i)),?_⟩
  intro i
  have hg : atL (F i) (d.lo i) - read F (d.nextR i) (d.lo i) 0 =
      (d.nextR i).elim (1:ℝ) (fun _ => 0) := congrArg Prod.snd (congrFun hF i)
  cases he : d.nextR i <;> rw [he] at hg <;> simpa only [read_none,read_some,Option.elim_none,
    Option.elim_some,sub_zero,sub_eq_zero] using hg

def fit : I → Line := d.exists_solution.choose
theorem solves : d.Solution d.fit := d.exists_solution.choose_spec

end Hills
end Transpose.Robin.Fit
