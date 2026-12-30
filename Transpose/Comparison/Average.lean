module

public import Transpose.Comparison.Plane

@[expose] public section

/-! Average the plane comparison over all remaining coordinates.
The left side is the cube average of W itself, even when two marks agree. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paper
open Real Weak Robin.Bridge
variable {n i j : ℕ} {a b c δ : ℝ} {f g w : Marks → ℝ}

private theorem avg_root {F G U : ℝ → ℝ} (hd : 0 < δ)
    (hf : Continuous F) (hg : Continuous G) (hu : Continuous U)
    (h : ∀ z, 0 ≤ F z ∧ 0 ≤ G z ∧ U z ≤ √(F z * G z)) :
    0 ≤ avg δ F ∧ 0 ≤ avg δ G ∧ avg δ U ≤ √(avg δ F * avg δ G) := by
  have ha := avg_lower hd hf (fun z _ => (h z).1)
  have hb := avg_lower hd hg (fun z _ => (h z).2.1)
  refine ⟨ha,hb,gm_bound ha hb ?_⟩
  intro x y hx hy
  have h₁ : Continuous (fun z => x^2*F z) := continuous_const.mul hf
  have h₂ : Continuous (fun z => y^2*G z) := continuous_const.mul hg
  rw [← avg_mul,← avg_mul,← avg_mul,← avg_add δ h₁ h₂]
  apply avg_le hd (continuous_const.mul hu) (h₁.add h₂)
  exact fun z _ => gm_lin (h z).1 (h z).2.1 (h z).2.2 hx hy

private theorem cube_root (hf : Lip n a f) (hg : Lip n b g) (hw : Lip n c w)
    (hd : 0 < δ) (l : List ℕ)
    (h : ∀ s, 0 ≤ f s ∧ 0 ≤ g s ∧ w s ≤ √(f s * g s)) (r : Marks) :
    0 ≤ cube δ l f r ∧ 0 ≤ cube δ l g r ∧
      cube δ l w r ≤ √(cube δ l f r * cube δ l g r) := by
  induction l generalizing r with
  | nil => exact h r
  | cons i l ih =>
    refine avg_root hd ((hf.cube hd l).cont r i) ((hg.cube hd l).cont r i)
      ((hw.cube hd l).cont r i) ?_
    exact fun z => ih (shift r i z)

private theorem one_cube (hf : Lip n a f) (hd : 0 < δ) (i : ℕ) (l : List ℕ) :
    one δ i (cube δ l f) = cube δ l (one δ i f) := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [cube]
    rw [one_comm (hf.cube hd l) hd i k,ih]

theorem mean_pair (hf : Lip n a f) (hd : 0 < δ)
    (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) :
    mean n δ f = cube δ (((ids n).erase j).erase i) (one δ i (one δ j f)) := by
  have he := (ids_nd n).mem_erase_iff.mpr ⟨hij,ids_mem.mpr hi⟩
  rw [mean_one hf hd hj,cube_perm hf hd (List.perm_cons_erase he)]
  simp only [cube]
  rw [one_comm (hf.cube hd _) hd j i,one_cube hf hd,one_cube (hf.one hd j) hd]

/-- The averaged normalized gap is controlled by the geometric mean of
the two opposite-face differences, with no smoothing error here. -/
theorem cube_comparison_gap (r : Marks) (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j)
    (hd : 0 < δ) :
    mean n δ (gapAt n i j) r ≤
      √(slope n δ (scoreAt n i) j r * slope n δ (scoreAt n j) i r) := by
  have hf := P_nice hi
  have hg := P_nice hj
  have hw := gap_lipschitz hi hj
  rw [mean_pair hw hd hi hj hij,slope_pair hf hd hi hij,
    slope_pair hg hd hj hij.symm,List.erase_comm i j]
  refine (cube_root ((hf.jump hd j).one hd i) ((hg.jump hd i).one hd j)
    ((hw.one hd j).one hd i) hd _ ?_ r).2.2
  exact fun s => ⟨one_jump_nonneg hf hd i j s,one_jump_nonneg hg hd j i s,
    mean_plane s hi hj hij hd⟩

end Transpose.Paper
