module

public import Transpose.Cells.Columns
public import Transpose.Paths.Residue

@[expose] public section

/-! Rational function of a diagram. Padding by empty columns is immaterial.
A single cell multiplies the function by the resolvent correction.
The residues are exactly d times the terminal probabilities. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
open Paths Finset Filter Topology
variable {d i j w : ℕ} {h : Columns}

def factor (a z : ℝ) := 1 - 1/(z-a)

def branch (d : ℕ) (h : Columns) (w : ℕ) (z : ℝ) :=
  (z + d) / (z - w) * ∏ i ∈ range w, factor (ct h i) z

theorem branch_pad (d : ℕ) (hw : h w = 0) :
    branch d h (w+1) =ᶠ[cofinite] branch d h w := by
  filter_upwards [eventually_cofinite_ne (w:ℝ), eventually_cofinite_ne ((w:ℝ)+1)]
    with z hz hz'
  have h1 := sub_ne_zero.mpr hz
  have h2 := sub_ne_zero.mpr hz'
  rw [branch, branch, prod_range_succ, Nat.cast_succ, show ct h w = (w:ℝ) by simp [ct,hw]]
  unfold factor
  field_simp
  ring

theorem branch_shift (d : ℕ) (h : Columns) (hi : i < w) :
    branch d (grow h i) w =ᶠ[cofinite]
      (fun z => correction (ct h i) z * branch d h w z) := by
  filter_upwards [eventually_cofinite_ne (ct h i), eventually_cofinite_ne (ct h i-1),
    correction_ok (ct h i)] with z hz hp hq
  have he : factor (ct (grow h i) i) z =
      correction (ct h i) z * factor (ct h i) z := by
    rw [ct_grow, factor, factor, correction]
    have h₁ := sub_ne_zero.mpr hz
    have h₂ := sub_ne_zero.mpr hp
    rw [← div_eq_inv_mul, eq_div_iff hq]
    field_simp
    ring
  have hs : (∏ j ∈ (range w).erase i, factor (ct (grow h i) j) z) =
      ∏ j ∈ (range w).erase i, factor (ct h j) z := by
    exact prod_congr rfl fun j hj => by rw [ct_ne h (mem_erase.mp hj).1]
  rw [branch,branch, ← mul_prod_erase _ _ (mem_range.mpr hi), he, hs,
    ← mul_prod_erase (range w) (fun j => factor (ct h j) z) (mem_range.mpr hi)]
  ring

theorem product_cont (s : Finset ℕ) (h : Columns) (b : ℝ)
    (hn : ∀ j ∈ s, b ≠ ct h j) :
    ContinuousAt (fun z => ∏ j ∈ s, factor (ct h j) z) b := by
  refine tendsto_finsetProd (f := fun j => factor (ct h j))
    (a := fun j => factor (ct h j) b) s ?_
  intro j hj
  have hh : ContinuousAt (factor (ct h j)) b :=
    continuousAt_const.sub
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr (hn j hj)))
  exact hh

theorem branch_cont (d : ℕ) (hw : h w = 0) (b : ℝ)
    (hb : ∀ i ≤ w, b ≠ ct h i) : ContinuousAt (branch d h w) b := by
  have h1 : b ≠ (w:ℝ) := by simpa [ct,hw] using hb w le_rfl
  unfold branch
  apply ContinuousAt.mul
  · exact (continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr h1)
  · exact product_cont (range w) h b fun j hj => hb j (mem_range.mp hj).le

theorem branch_zero (d : ℕ) (hw : h w = 0) (b : ℝ)
    (hb : ∀ i ≤ w, b ≠ ct h i) :
    Tendsto (fun z => (z-b)*branch d h w z) (𝓝[≠] b) (𝓝 0) := by
  simpa [Pi.mul_def,Pi.sub_def] using tendsto_nhdsWithin_of_tendsto_nhds (s := ({b}ᶜ : Set ℝ))
    ((continuousAt_id.sub (continuousAt_const (y := b))).mul (branch_cont d hw b hb)).tendsto

def removed (d : ℕ) (h : Columns) (w i : ℕ) (z : ℝ) :=
  (z+d)/(z-((w:ℝ)+1)) * (z-ct h i-1) *
    ∏ j ∈ (range (w+1)).erase i, factor (ct h j) z

theorem cancel_pole (d : ℕ) (hw : h w = 0) (hi : i ≤ w) :
    (fun z => (z-ct h i)*branch d h w z) =ᶠ[cofinite] removed d h w i := by
  filter_upwards [branch_pad d hw, eventually_cofinite_ne (ct h i)] with z he hz
  have hh := sub_ne_zero.mpr hz
  rw [← he, branch, removed, Nat.cast_succ,
    ← mul_prod_erase _ _ (mem_range.mpr (show i < w+1 by omega))]
  have hx : (z-ct h i)*factor (ct h i) z = z-ct h i-1 := by
    rw [factor,mul_sub,mul_one,mul_div_cancel₀ _ hh]
  rw [← hx]
  ring

theorem pole_den (h : Columns) (hi : i ≤ w) : ct h i < (w:ℝ)+1 := by
  have h1 : (i:ℝ) ≤ w := by exact_mod_cast hi
  unfold ct
  linarith [Nat.cast_nonneg (α := ℝ) (h i)]

theorem removed_cont (v : Valid d h) (hi : i ≤ w) :
    ContinuousAt (removed d h w i) (ct h i) := by
  unfold removed
  apply ContinuousAt.mul
  · apply ContinuousAt.mul
    · exact (continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr (pole_den h hi).ne)
    · exact (continuousAt_id.sub continuousAt_const).sub continuousAt_const
  · exact product_cont ((range (w+1)).erase i) h (ct h i)
      fun j hj => v.ct_mono.injective.ne (Ne.symm (mem_erase.mp hj).1)

theorem removed_value (hd : 0 < d) (h : Columns) (hi : i ≤ w) :
    removed d h w i (ct h i) = (d:ℝ) * prob d h w i := by
  rw [removed,prob, ← mul_prod_erase (range (w+1))
      (fun j => if j = i then (1:ℝ) else 1 - 1/(ct h i - ct h j))
      (mem_range.mpr (show i < w+1 by omega)), ite_eq_left rfl, one_mul]
  have he : (∏ j ∈ (range (w+1)).erase i,
      if j = i then (1:ℝ) else 1-1/(ct h i-ct h j)) =
      ∏ j ∈ (range (w+1)).erase i, factor (ct h j) (ct h i) := by
    apply prod_congr rfl
    intro j hj
    exact ite_eq_right (mem_erase.mp hj).1
  rw [he, ← neg_sub ((w:ℝ)+1) (ct h i)]
  have hn := sub_pos.mpr (pole_den h hi)
  field_simp
  ring

theorem branch_pole (hd : 0 < d) (v : Valid d h) (hw : h w = 0) (hi : i ≤ w) :
    Tendsto (fun z => (z-ct h i)*branch d h w z) (𝓝[≠] (ct h i))
      (𝓝 ((d:ℝ) * prob d h w i)) := by
  rw [← removed_value hd h hi]
  exact ((removed_cont v hi).tendsto.mono_left nhdsWithin_le_nhds).congr'
    ((cancel_pole d hw hi).symm.filter_mono (nhdsNE_le_cofinite _))

end Transpose.Cells
