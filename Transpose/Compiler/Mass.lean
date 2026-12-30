module

public import Transpose.Compiler.Schedule
public import Transpose.Cells.Dual

@[expose] public section

/-! Every layer preserves mass, and every occupied label at time t
comes from a level-t parent. All assertions concern individual
schedules, including layers made from several copies of the same move. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Schedule
open Cells Finset

def total : Weights →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ (fun _ => 1)

theorem total_atom (h : Columns) (i : ℕ) : total (atom h i) = 1 := by
  simp [total,atom,Finsupp.linearCombination_single]

def Nonnegative (a : Weights) : Prop := ∀ p, 0 ≤ a p

def OnLevel (d t : ℕ) (a : Weights) : Prop :=
  ∀ h i, a (h,i) ≠ 0 → Level d t h ∧ Legal d h i

variable {d q t i : ℕ} {h : Columns} {a b : Weights} {r : ℝ} {f : ℕ → Weights}

theorem Nonnegative.add (ha : Nonnegative a) (hb : Nonnegative b) :
    Nonnegative (a+b) := fun p => add_nonneg (ha p) (hb p)

theorem nonnegative_atom (h : Columns) (i : ℕ) (hr : 0 ≤ r) :
    Nonnegative (r • atom h i) := by
  classical
  intro p
  simp only [smul_apply,smul_eq_mul,atom,Finsupp.single_apply]
  split <;> simp [hr]

theorem Layer.nonnegative (x : Layer d a b) : Nonnegative a ∧ Nonnegative b := by
  induction x with
  | zero => exact ⟨fun _ => le_rfl,fun _ => le_rfl⟩
  | add _ _ x y => exact ⟨x.1.add y.1,x.2.add y.2⟩
  | vertical _ _ _ hr | horizontal _ _ _ hr =>
    exact ⟨nonnegative_atom _ _ hr,nonnegative_atom _ _ hr⟩
  | pair =>
    constructor <;> exact (nonnegative_atom _ _ (sq_nonneg _)).add
      (nonnegative_atom _ _ (sq_nonneg _))

theorem Layer.total_eq (x : Layer d a b) : total b = total a := by
  induction x with
  | zero => rfl
  | add _ _ x y => rw [map_add,map_add,x,y]
  | vertical | horizontal => simp only [map_smul,total_atom]
  | @pair h i j hv hij _ hj x y =>
    have hg : 1 < gap h i j := hv.gap hj hij
    have hw : 1 / gap h i j ≤ 1 := (div_le_one (by linarith)).mpr hg.le
    have hz : 0 ≤ 1 / gap h i j := one_div_nonneg.mpr (by linarith)
    have hc : cosine (gap h i j)^2 + (1/gap h i j)^2 = 1 := by
      rw [cosine,Real.sq_sqrt (by nlinarith),sub_add_cancel]
    simp only [map_add,map_smul,total_atom,smul_eq_mul,mul_one]
    linear_combination (x^2 + y^2) * hc

theorem OnLevel.add (ha : OnLevel d t a) (hb : OnLevel d t b) : OnLevel d t (a+b) := by
  intro h i hne
  by_cases hx : a (h,i) = 0
  · exact hb h i (by simpa [hx] using hne)
  exact ha h i hx

theorem OnLevel.parts (h : OnLevel d t (a+b)) (ha : Nonnegative a) (hb : Nonnegative b) :
    OnLevel d t a ∧ OnLevel d t b := by
  constructor <;> intro g i hi <;> apply h <;> rw [add_apply] <;>
    intro he <;> apply hi <;> linarith only [ha (g,i),hb (g,i),he]

theorem onLevel_atom : OnLevel d t (r • atom h i) ↔
    (r ≠ 0 → Level d t h ∧ Legal d h i) := by
  classical
  constructor
  · intro h₁ h₂
    exact h₁ h i (by simp [atom,h₂])
  intro hp g j he
  by_cases hx : (h,i) = (g,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
    exact hp (by simpa [atom] using he)
  simp [atom,hx] at he

theorem Layer.advance (x : Layer d a b) (ha : OnLevel d t a) : OnLevel d (t+1) b := by
  induction x with
  | zero => exact fun _ _ h => (h rfl).elim
  | add x y u v =>
    have h' := ha.parts x.nonnegative.1 y.nonnegative.1
    exact (u h'.1).add (v h'.2)
  | vertical _ hi hj _ =>
    exact onLevel_atom.mpr fun hr => ⟨(onLevel_atom.mp ha hr).1.child hi,hj⟩
  | horizontal _ hi he _ =>
    exact onLevel_atom.mpr fun hr => ⟨(onLevel_atom.mp ha hr).1.child hi,(hi.right he).1⟩
  | @pair h i j _ hij hi hj x y =>
    by_cases hz : x = 0 ∧ y = 0
    · intro g k hn
      simp [hz.1,hz.2] at hn
    have h' := ha.parts (nonnegative_atom _ _ (sq_nonneg _)) (nonnegative_atom _ _ (sq_nonneg _))
    have hl : Level d t h := by
      by_cases hx : x = 0
      · have hy : y ≠ 0 := fun he => hz ⟨hx,he⟩
        exact (onLevel_atom.mp h'.2 (pow_ne_zero _ hy)).1
      exact (onLevel_atom.mp h'.1 (pow_ne_zero _ hx)).1
    exact OnLevel.add (onLevel_atom.mpr fun _ => ⟨hl.child hj,hi.stays hij.ne⟩)
      (onLevel_atom.mpr fun _ => ⟨hl.child hi,hj.stays hij.ne'⟩)

theorem Run.law (s : Run d q f) (hd : 2 ≤ d) (ht : t ≤ q) :
    Nonnegative (f t) ∧ total (f t) = 1 ∧ OnLevel d t (f t) := by
  induction t with
  | zero =>
    rw [s.1]
    refine ⟨by simpa using nonnegative_atom (seed d) 0 zero_le_one,total_atom _ _,?_⟩
    rw [← one_smul ℝ (atom _ _),onLevel_atom]
    intro _
    have hv : Valid d (seed d) := by
      refine ⟨le_rfl,by simp [seed],?_,1,by simp [seed]⟩
      intro i j hij
      unfold seed
      split_ifs <;> omega
    exact ⟨⟨hv,by simp [seed],by simp [seed]⟩,by simp [Legal,seed]; omega⟩
  | succ t ih =>
    obtain ⟨_,hm,hv⟩ := ih (by omega)
    have h := s.2 t ht
    exact ⟨h.nonnegative.2,h.total_eq.trans hm,h.advance hv⟩

end Transpose.Schedule
