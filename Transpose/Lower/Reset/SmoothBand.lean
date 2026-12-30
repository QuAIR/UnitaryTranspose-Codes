module

public import Transpose.Lower.Reset.SmoothError

@[expose] public section

/-! Assembly of the band comparison. The scalar correction is shared
by all marks so the pair gaps remain unchanged. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.LowReset
open Cells Real Finset

variable {c L ε : ℝ} {d q k i j : ℕ} {h : Columns}

def cost (S : Smooth c) (k : ℕ) := S.C*((k:ℝ)+1)^S.A

def test (S : Smooth c) (d k : ℕ) (L ε : ℝ) : Potential := fun h i =>
  S.P k (pos d k L h) i + 3*ε*(∑ j ∈ range (k+1), pos d k L h j)

theorem test_error (S : Smooth c) (b : Budget (cost S k) L ε) (v : Valid d h)
    (hi : i ≤ k) (hj : j ≤ k) :
    |test S d k L ε h i - test S d k L ε (grow h j) i -
        (S.J k (pos d k L h) i j + 3*ε)*weight d k L h j| ≤ ε/4*weight d k L h j := by
  have hl : 0 < L := by linarith only [b.two]
  obtain ⟨hu,he⟩ := step_estimate b.two v hj
  have hd := S.drop (pos d k L h) (pos d k L (grow h j)) hi hj
    (fun _ _ hne => (pos_ne _ _ _ _ hne).symm) (sub_nonneg.mp hu)
  have ha := S.unit (pos d k L h) hi hj
  have ht := b.error (weight_pos hl v hj).le (weight_small hl v hj) hu he ha.1 ha.2 hd.2.2
  rw [← sum_pos_drop d k L h hj] at ht
  unfold test
  convert ht using 2
  ring

theorem test_bounds (S : Smooth c) (b : Budget (cost S k) L ε) (v : Valid d h)
    (hi : i ≤ k) (hj : j ≤ k) :
    0 ≤ test S d k L ε h i - test S d k L ε (grow h j) i ∧
    (S.J k (pos d k L h) i j + 2*ε)*weight d k L h j ≤
        test S d k L ε h i - test S d k L ε (grow h j) i ∧
    test S d k L ε h i - test S d k L ε (grow h j) i ≤ 2*weight d k L h j := by
  have hl : 0 < L := by linarith only [b.two]
  have ha := S.unit (pos d k L h) hi hj
  exact b.bounds (weight_pos hl v hj).le ha.1 ha.2 (test_error S b v hi hj)

theorem test_band (S : Smooth c) (b : Budget (cost S k) L ε) (d q : ℕ) :
    Band d q k (test S d k L ε) := by
  have hl : 0 < L := by linarith only [b.two]
  have he : 1 ≤ ε*L := by linarith only [b.pad]
  apply Band.of_regular hl he
  · intro m h i _ level _ hi _ _
    exact sub_nonneg.mp (test_bounds S b level.toValid hi.le hi.le).1
  intro m h i j _ level _ hij hj _ _
  have hi := hij.le.trans hj
  have v := level.toValid
  have ha := S.unit (pos d k L h) hi hj
  have hb := S.unit (pos d k L h) hj hi
  have hx := (test_bounds S b v hi hj).2
  have hy := (test_bounds S b v hj hi).2
  refine ⟨S.J k (pos d k L h) i j,S.J k (pos d k L h) j i,
    ha.1,hb.1,?_,hx.1,hy.1,hx.2,hy.2,?_⟩
  · unfold test
    rw [add_sub_add_right_eq_sub]
    exact S.cross (pos d k L h) hi hj
  have hg : 1 ≤ gap h i j := by
    have h₁ : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have h₂ : (h j:ℝ) ≤ h i := by exact_mod_cast v.sorted hij.le
    unfold gap ct
    linarith
  have hm := b.derivative (zero_le_one.trans hg) (pos_distance hl v hij hj)
    (S.change (pos d k L h) hi hj)
  exact b.diff (weight_pos hl v hj).le (weight_pos hl v hi).le hg hb.1 hb.2 hm
    (weight_ratio hl v hij hj b.pad) (test_error S b v hi hj) (test_error S b v hj hi)

end Transpose.LowReset
