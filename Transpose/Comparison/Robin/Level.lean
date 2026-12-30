module

public import Transpose.Comparison.Robin.Records
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Elementary level integration of a chain of affine functions. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Finset MeasureTheory
open scoped Classical
variable {I : Type} [Fintype I] (d : Hills I) (F : I → Line)

def lane (x t : ℝ) := read F (d.latest x t) t 0
def part (i : I) := (Set.Iic (d.top i)).indicator (d.packet F i)
def levels (x : ℝ) := univ.filter (d.Record x)

theorem lane_sum (x t : ℝ) :
    d.lane F x t = ∑ i ∈ d.levels x, d.part F i t := by
  have h : d.chain x t = (d.levels x).filter (fun i => t ≤ d.top i) := by
    ext i; simp [levels,d.mem_chain]
  rw [lane,← d.packet_sum,h,Finset.sum_filter]
  exact sum_congr rfl (fun i _ => by simp [part,Set.indicator])

theorem packet_cont (i : I) : Continuous (d.packet F i) := by
  unfold packet
  cases d.prev i <;> simp only [read_none,read_some,atL] <;> fun_prop

theorem part_int (i : I) (a b : ℝ) : IntervalIntegrable (d.part F i) volume a b :=
  intervalIntegrable_iff.mpr (((d.packet_cont F i).intervalIntegrable a b).def'.indicator
    measurableSet_Iic)

theorem lane_int (x a b : ℝ) : IntervalIntegrable (d.lane F x) volume a b := by
  rw [show d.lane F x = fun t => ∑ i ∈ d.levels x, d.part F i t from funext (d.lane_sum F x)]
  rw [intervalIntegrable_iff]
  exact integrable_finsetSum _ (fun i _ => (d.part_int F i a b).def')

theorem part_val {a b : ℝ} (hab : a ≤ b) (i : I) (hi : d.top i ≤ b) :
    (∫ t in a..b, d.part F i t) =
    if a ≤ d.top i then (∫ t in a..d.top i, d.packet F i t) else 0 := by
  split_ifs with he
  · exact intervalIntegral.integral_indicator (Set.mem_Icc.mpr ⟨he,hi⟩)
  · rw [part,intervalIntegral.integral_of_le hab,setIntegral_indicator measurableSet_Iic,
      Set.Ioc_inter_Iic,inf_eq_right.mpr hi,Set.Ioc_eq_empty (not_lt_of_ge (le_of_not_ge he))]
    simp

theorem lane_val (x a b : ℝ) (hab : a ≤ b) (hh : ∀ i, d.top i ≤ b) :
    (∫ t in a..b, d.lane F x t) =
    ∑ i ∈ d.chain x a, ∫ t in a..d.top i, d.packet F i t := by
  have he : d.chain x a = (d.levels x).filter (fun i => a ≤ d.top i) := by
    ext i;simp [levels,d.mem_chain]
  rw [show d.lane F x = fun t => ∑ i ∈ d.levels x, d.part F i t from funext (d.lane_sum F x)]
  rw [intervalIntegral.integral_finsetSum (fun i _ => d.part_int F i a b),he,Finset.sum_filter]
  exact sum_congr rfl fun i _ => d.part_val F hab i (hh i)

def Φ (t : ℝ) := 2*t + t^2/2
def upper (x : ℝ) := ∑ i ∈ d.chain x (d.h x), d.γ i * Φ (d.top i - d.h x)
def H (x : ℝ) := d.h x + d.upper x - d.rev.upper (-x)

theorem phi_val (a b : ℝ) : (∫ t in a..b, b+2-t) = Φ (b-a) := by
  have hh : IntervalIntegrable (fun t : ℝ => t) volume a b := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hh,intervalIntegral.integral_const,smul_eq_mul,integral_id]
  unfold Φ;ring

theorem upper_val (x b : ℝ) (hab : d.h x ≤ b) (hh : ∀ i, d.top i ≤ b) :
    (∫ t in d.h x..b, d.lane d.fit x t) = d.upper x := by
  rw [d.lane_val d.fit x (d.h x) b hab hh,upper]
  apply sum_congr rfl
  intro i _
  rw [show d.packet d.fit i = fun y => d.γ i*(d.top i+2-y) from
    funext (d.packet_value i), intervalIntegral.integral_const_mul,phi_val]

theorem H_rev (x : ℝ) : d.rev.H (-x) = -d.H x := by
  have h : d.rev.h (-x) = -d.h x := by simp [rev]
  rw [H,h,rev_rev,neg_neg,H]
  ring
end Transpose.Robin.Fit.Hills
