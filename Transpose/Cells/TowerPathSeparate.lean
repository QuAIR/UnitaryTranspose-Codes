module

public import Transpose.Cells.Branch

@[expose] public section

/-! Separation of shapes by their scalar resolvents. Compare the
smallest remaining contents after cancelling the common prefix. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Cells
open Finset Filter Topology
variable {d w k : ℕ} {h g : Columns}

namespace Branch

def tail (h : Columns) (w k : ℕ) (z : ℝ) :=
  ∏ i ∈ Ico k w, factor (ct h i) z

theorem split (h : Columns) (hk : k < w) (z : ℝ) :
    tail h w k z = factor (ct h k) z * tail h w (k+1) z := by
  have he : (Ico k w).erase k = Ico (k+1) w := by
    ext i
    simp only [mem_erase,mem_Ico]
    omega
  rw [tail, ← mul_prod_erase _ _ (mem_Ico.mpr ⟨le_rfl,hk⟩),he,tail]

theorem early (v : Valid d h) (u : Valid d g) (hk : k < w)
    (eq : tail h w k =ᶠ[cofinite] tail g w k) : ct g k ≤ ct h k := by
  by_contra! ha
  let b := ct h k
  have hh (j : ℕ) (hj : j ∈ Ico (k+1) w) : b < ct h j :=
    v.ct_mono (mem_Ico.mp hj).1
  have hg (j : ℕ) (hj : j ∈ Ico k w) : b < ct g j :=
    ha.trans_le (u.ct_mono.monotone (mem_Ico.mp hj).1)
  have hl : ContinuousAt (fun z => (z-b-1) * tail h w (k+1) z) b :=
    ((continuousAt_id.sub continuousAt_const).sub continuousAt_const).mul
      (product_cont _ _ _ fun j hj => (hh j hj).ne)
  have hr : ContinuousAt (fun z => (z-b) * tail g w k z) b :=
    (continuousAt_id.sub continuousAt_const).mul
      (product_cont _ _ _ fun j hj => (hg j hj).ne)
  have he : (fun z => (z-b-1) * tail h w (k+1) z) =ᶠ[cofinite]
      (fun z => (z-b) * tail g w k z) := by
    filter_upwards [eq, eventually_cofinite_ne b] with z hz hb
    rw [← hz,split h hk,← mul_assoc,factor,mul_sub,mul_one,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hb)]
  have ht := tendsto_nhds_unique
    ((hl.tendsto.mono_left nhdsWithin_le_nhds).congr' (he.filter_mono (nhdsNE_le_cofinite b)))
    (hr.tendsto.mono_left nhdsWithin_le_nhds)
  have hp : 0 < tail h w (k+1) b := by
    refine prod_pos fun i hi => ?_
    have := div_neg_of_pos_of_neg (show (0:ℝ) < 1 by norm_num) (sub_neg.mpr (hh i hi))
    unfold factor
    linarith
  simp only [sub_self,zero_sub,neg_mul,one_mul,zero_mul] at ht
  linarith

theorem factor_ne (b : ℝ) : ∀ᶠ z in cofinite, factor b z ≠ 0 := by
  filter_upwards [eventually_cofinite_ne b,eventually_cofinite_ne (b+1)] with z hz hn
  rw [factor, Ne, sub_eq_zero, eq_div_iff (sub_ne_zero.mpr hz)]
  intro he
  exact hn (by linarith)

theorem tails (v : Valid d h) (u : Valid d g)
    (eq : branch d h w =ᶠ[cofinite] branch d g w) (hk : k ≤ w) :
    tail h w k =ᶠ[cofinite] tail g w k := by
  induction k with
  | zero =>
    filter_upwards [eq, eventually_cofinite_ne (w:ℝ), eventually_cofinite_ne (-(d:ℝ))]
      with z he hw hd
    have hn := div_ne_zero (show z+(d:ℝ) ≠ 0 by exact fun h => hd (by linarith))
      (sub_ne_zero.mpr hw)
    rw [branch,branch] at he
    have hzero : Ico 0 w = range w := by ext i; simp
    rw [tail,tail,hzero]
    exact mul_left_cancel₀ hn he
  | succ k ih =>
    have he := ih (by omega)
    have hc := le_antisymm (early u v hk he.symm) (early v u hk he)
    filter_upwards [he,factor_ne (ct h k)] with z hz hn
    rw [split h hk,split g hk,← hc] at hz
    exact mul_left_cancel₀ hn hz

theorem injective (v : Valid d h) (u : Valid d g) (hw : h w = 0) (gw : g w = 0)
    (eq : branch d h w =ᶠ[cofinite] branch d g w) : h = g := by
  funext i
  rcases lt_or_ge i w with hi | hi
  · have he := tails v u eq hi.le
    have hc := le_antisymm (early u v hi he.symm) (early v u hi he)
    unfold ct at hc
    exact_mod_cast (show (h i:ℝ) = g i by linarith)
  · rw [v.zero hw hi,u.zero gw hi]

theorem widen (v : Valid d h) (hw : h w = 0) (hk : w ≤ k) :
    branch d h k =ᶠ[cofinite] branch d h w := by
  induction k, hk using Nat.le_induction with
  | base => exact Eventually.of_forall (fun _ => rfl)
  | succ k hk ih => exact (branch_pad d (v.zero hw hk)).trans ih

theorem separates (v : Valid d h) (u : Valid d g) (hw : h w = 0) (gk : g k = 0)
    (eq : branch d h w =ᶠ[cofinite] branch d g k) : h = g := by
  have hw' := le_max_left w k
  have gk' := le_max_right w k
  exact injective v u (v.zero hw hw') (u.zero gk gk')
    (((widen v hw hw').trans eq).trans (widen u gk gk').symm)

theorem distinguish (v : Valid d h) (u : Valid d g) (hw : h w = 0) (gk : g k = 0)
    (hne : h ≠ g) {P : ℝ → Prop} (hp : ∀ᶠ z in cofinite, P z) :
    ∃ z, P z ∧ branch d h w z ≠ branch d g k z := by
  by_contra! hem
  exact hne (separates v u hw gk (hp.mono (fun z hz => hem z hz)))

end Branch

end Transpose.Cells
