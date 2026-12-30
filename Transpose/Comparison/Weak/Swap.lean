module

public import Transpose.Comparison.Weak.Slope
public import Transpose.Comparison.Weak.Guard

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

variable {l : List ℕ}

theorem cube_swap (h : ∀ r : Marks, f (r ∘ Equiv.swap i j) = g r)
    (l : List ℕ) (δ : ℝ) (r : Marks) :
    cube δ (l.map (Equiv.swap i j)) f (r ∘ Equiv.swap i j) = cube δ l g r := by
  induction l generalizing r with
  | nil => exact h _
  | cons k l ih =>
    simp only [List.map_cons,cube,one]
    exact congrArg (avg δ) (funext fun z => by rw [← shift_swap,ih])

theorem map_perm {l m : List ℕ} (hl : l.Nodup) (hm : m.Nodup)
    (hs : ∀ k, Equiv.swap i j k ∈ l ↔ k ∈ m) :
    (l.map (Equiv.swap i j)).Perm m := by
  apply (List.perm_ext_iff_of_nodup (hl.map (Equiv.swap i j).injective) hm).mpr
  intro k
  rw [← hs,List.mem_map]
  refine ⟨?_,fun h => ⟨_,h,Equiv.swap_apply_self _ _ _⟩⟩
  rintro ⟨t,ht,rfl⟩
  rwa [Equiv.swap_apply_self]

theorem map_bound (hi : i ≤ n) (hj : j ≤ n) (k : ℕ) :
    Equiv.swap i j k ∈ ids n ↔ k ∈ ids n := by
  rw [ids_mem,ids_mem]
  refine ⟨fun h => ?_,swap_bound hi hj⟩
  simpa using swap_bound hi hj h

theorem mean_swap (h : Lip n a f) (hd : 0 < δ) (hi : i ≤ n) (hj : j ≤ n)
    (hs : ∀ r : Marks, f (r ∘ Equiv.swap i j) = g r) (r : Marks) :
    mean n δ f (r ∘ Equiv.swap i j) = mean n δ g r := by
  unfold mean
  rw [← cube_perm h hd (map_perm (ids_nd n) (ids_nd n) (map_bound hi hj))]
  exact cube_swap hs _ _ _

theorem mean_tie (h : Lip n a f) (hd : 0 < δ) (hi : i ≤ n) (hj : j ≤ n)
    (hs : ∀ r : Marks, f (r ∘ Equiv.swap i j) = g r) (ht : r i = r j) :
    mean n δ f r = mean n δ g r := by
  have he : r ∘ Equiv.swap i j = r := by
    ext k
    simp only [Function.comp_apply,Equiv.swap_apply_def]
    split_ifs <;> subst_vars <;> simp [ht]
  simpa only [he] using mean_swap h hd hi hj hs r

theorem slope_swap (h : Lip n a f) (hd : 0 < δ) (hi : i ≤ n) (hj : j ≤ n)
    (hs : ∀ r : Marks, f (r ∘ Equiv.swap i j) = g r) (r : Marks) :
    slope n δ f j (r ∘ Equiv.swap i j) = slope n δ g i r := by
  have hp : (((ids n).erase i).map (Equiv.swap i j)).Perm ((ids n).erase j) := by
    apply map_perm ((ids_nd _).erase _) ((ids_nd _).erase _)
    intro k
    rw [(ids_nd n).mem_erase_iff,(ids_nd n).mem_erase_iff,map_bound hi hj k]
    have he : Equiv.swap i j k = i ↔ k = j := by
      rw [← (Equiv.swap i j).injective.eq_iff,Equiv.swap_apply_self,Equiv.swap_apply_left]
    simp only [ne_eq,he]
  have hc := cube_swap hs ((ids n).erase i) δ
  rw [cube_perm h hd hp] at hc
  have he := hc (shift r i δ)
  rw [shift_swap,Equiv.swap_apply_left] at he
  unfold slope jump
  rw [he,hc]

theorem slope_change (h : Nice n f) (hd : 0 < δ) (hi : i ≤ n) (hj : j ≤ n)
    (hs : ∀ r : Marks, f (r ∘ Equiv.swap i j) = g r) (r : Marks) :
    |slope n δ f j r - slope n δ g i r| ≤ 2/δ * |r j-r i| := by
  rw [← slope_swap h.lip hd hi hj hs]
  exact h.slope hd j (near_swap _ _ _ _).symm

end Transpose.Weak
