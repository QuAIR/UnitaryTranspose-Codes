module

public import Transpose.Compiler.Mass

@[expose] public section

/-! The conditional mark law and its finite convex decomposition.
The parent set and the coefficients come from the terminal vector.
No normalization, positivity or diagram hypotheses are needed in
addition to the run and the conditional probabilities. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Schedule
open Cells Finset
open scoped Classical

def parents (a : Weights) : Finset Columns := by
  classical
  exact a.support.image Prod.fst

def parentWeight (a : Weights) (q : ℕ) (h : Columns) : ℝ :=
  ∑ i ∈ range (q+2), a (h,i)

/-- Only occupied parents and legal marks need to be tested. -/
def Conditional (d q : ℕ) (a : Weights) : Prop :=
  ∀ h ∈ parents a, ∀ i, Legal d h i →
    a (h,i) = parentWeight a q h * prob d h (q+1) i

variable {a : Weights} {d q i : ℕ} {h : Columns} {f : ℕ → Weights}

theorem mem_parents : h ∈ parents a ↔ ∃ i, a (h,i) ≠ 0 := by
  classical
  constructor
  · intro hm
    obtain ⟨⟨h',i⟩,hp,he⟩ := mem_image.mp hm
    change h' = h at he
    subst h'
    exact ⟨i,Finsupp.mem_support_iff.mp hp⟩
  rintro ⟨i,hi⟩
  exact mem_image.mpr ⟨(h,i),Finsupp.mem_support_iff.mpr hi,rfl⟩

theorem OnLevel.parent (ha : OnLevel d q a) (hh : h ∈ parents a) : Level d q h := by
  obtain ⟨i,hi⟩ := mem_parents.mp hh
  exact (ha h i hi).1

theorem OnLevel.index (ha : OnLevel d q a) (hi : a (h,i) ≠ 0) : i ≤ q+1 := by
  obtain ⟨v,hl⟩ := ha h i hi
  exact hl.le v.toValid v.width

theorem OnLevel.weight_pos (ha : OnLevel d q a) (hn : Nonnegative a) (hh : h ∈ parents a) :
    0 < parentWeight a q h := by
  obtain ⟨i,hi⟩ := mem_parents.mp hh
  exact lt_of_lt_of_le ((hn _).lt_of_ne hi.symm)
    (single_le_sum (f := fun j => a (h,j)) (fun _ _ => hn _)
      (mem_range.mpr (Nat.lt_succ_of_le (ha.index hi))))

private theorem group_apply (s : Finset Columns) (w : ℕ) (p : Columns → ℕ → ℝ)
    (g : Columns) (j : ℕ) :
    (∑ h ∈ s, ∑ i ∈ range (w+1), p h i • atom h i) (g,j) =
      if g ∈ s ∧ j ≤ w then p g j else 0 := by
  let ev : Weights →ₗ[ℝ] ℝ :=
    { toFun := fun a => a (g,j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he (h : Columns) (i : ℕ) : ev (atom h i) = if h = g ∧ i = j then 1 else 0 := by
    change atom h i (g,j) = _
    simp only [atom,Finsupp.single_apply,Prod.mk.injEq,eq_comm]
  change ev (∑ h ∈ s, ∑ i ∈ range (w+1), p h i • atom h i) = _
  simp only [map_sum,map_smul,smul_eq_mul,he,mul_ite,mul_one,mul_zero]
  by_cases hg : g ∈ s
  · rw [sum_eq_single_of_mem g hg]
    · simp [hg]
    intro h _ hne
    simp [hne]
  rw [ite_eq_right (by simp [hg])]
  exact sum_eq_zero fun h hh => by simp [show h ≠ g from fun e => hg (e ▸ hh)]

theorem OnLevel.expand (ha : OnLevel d q a) :
    a = ∑ h ∈ parents a, ∑ i ∈ range (q+2), a (h,i) • atom h i := by
  ext ⟨g,j⟩
  rw [group_apply]
  split
  · rfl
  next h => exact by_contra fun e => h ⟨mem_parents.mpr ⟨j,e⟩,ha.index e⟩

theorem OnLevel.sum_weights (ha : OnLevel d q a) :
    ∑ h ∈ parents a, parentWeight a q h = total a := by
  have he := congrArg total ha.expand
  simpa only [map_sum,map_smul,total_atom,smul_eq_mul,mul_one,parentWeight] using he.symm

theorem OnLevel.conditional_iff (ha : OnLevel d q a) :
    Conditional d q a ↔
      a = ∑ h ∈ parents a, parentWeight a q h • distribution d h (q+1) := by
  have he : (∑ h ∈ parents a, parentWeight a q h • distribution d h (q+1)) =
      ∑ h ∈ parents a, ∑ i ∈ range (q+2),
        (parentWeight a q h * prob d h (q+1) i) • atom h i := by
    simp only [distribution,Finset.smul_sum,smul_smul]
  rw [he]
  constructor
  · intro hc
    refine ha.expand.trans (sum_congr rfl fun h hh => sum_congr rfl fun i hi => ?_)
    by_cases hl : Legal d h i
    · rw [hc h hh i hl]
    have hz : a (h,i) = 0 := by_contra fun hn => hl (ha h i hn).2
    rw [prob_zero (ha.parent hh).toValid hl (Nat.le_of_lt_succ (mem_range.mp hi)),hz,mul_zero]
  intro he h hh i hl
  have hv := ha.parent hh
  have hi := hl.le hv.toValid hv.width
  have he' := congrArg (fun w : Weights => w (h,i)) he
  rwa [group_apply,ite_eq_left ⟨hh,hi⟩] at he'

/-- The variable-environment endpoint of the compilation theorem. -/
theorem Run.free_on_parents (s : Run d q f) (hd : 2 ≤ d) (hc : Conditional d q (f q)) :
    Feasible .free d q := by
  classical
  obtain ⟨hn,ht,hv⟩ := s.law hd le_rfl
  have hs := hv.sum_weights.trans ht
  have he := hv.conditional_iff.mp hc
  let I := ↥(parents (f q))
  let p (i : I) := i.val
  let b (i : I) := parentWeight (f q) q (p i)
  have hl (i : I) : Level d q (p i) := hv.parent i.property
  refine s.free hd b p (fun _ => q+1) (fun i => (hv.weight_pos hn i.property).le) ?_
    (fun i => (hl i).toValid) (fun i => (hl i).width) ?_
  · rw [← sum_subtype (parents (f q)) (fun _ => Iff.rfl) (parentWeight (f q) q)]
    exact hs
  rw [← sum_subtype (parents (f q)) (fun _ => Iff.rfl)
    (fun h => parentWeight (f q) q h • distribution d h (q+1))]
  exact he

end Transpose.Schedule
