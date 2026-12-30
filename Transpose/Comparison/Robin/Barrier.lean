module

public import Transpose.Comparison.Robin.Green

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open scoped Classical
variable {I : Type} [Fintype I] (d : Hills I)

def front (m M : ℝ) : Line := ((2-m)/(M-m+4), -(1/(M-m+4)))
theorem front_eval (m M t : ℝ) : atL (front m M) t = (t-m+2)/(M-m+4) := by
  simp only [front,atL]; ring

def Region (i : I) (v : ℝ) (k : I) := d.a i ≤ d.a k ∧ d.a k < v

theorem right_hit {k : I} {v : ℝ} (hk : d.a k < v) (hm : d.h v < d.bot k) :
    ∃ j, d.nextR k = some j ∧ d.a j < v := by
  have hl : d.b k < v := by
    by_contra! hn
    exact hm.not_ge ((d.fall k).antitoneOn (Set.mem_Icc.mpr ⟨hk.le,hn⟩)
      (Set.right_mem_Icc.mpr (d.span k).le) hn)
  have h1 : d.rev.top k ≤ d.rev.h (-v) := by rw [rev_top,rv]; exact neg_le_neg hm.le
  obtain ⟨j,he,hv⟩ := latest_past (neg_lt_neg hl) h1 (show d.rev.h (-d.b k) ≤ d.rev.top k from le_rfl)
  exact ⟨j,he,neg_lt_neg_iff.mp hv⟩

theorem barrier (i : I) (v : ℝ) (hv : d.h v ≤ d.top i)
    (hd : ∀ k, d.Region i v k → d.top k ≤ d.top i) :
    ∀ k, d.Region i v k → ∀ t, d.lo k ≤ t → t ≤ d.hi k →
      atL (front (d.h v) (d.top i)) t ≤ atL (d.impulse i k) t := by
  let B := front (d.h v) (d.top i)
  have hpos : 0 < d.top i-d.h v+4 := by linarith
  suffices h : ∀ k, d.Region i v k → ∀ t, d.lo k ≤ t → t ≤ d.hi k →
      atL (B - d.impulse i k) t ≤ 0 by
    simpa only [at_sub,sub_nonpos] using h
  apply maximum (d.Region i v) d.lo d.hi d.a (fun k => B - d.impulse i k)
  · intro k hk hp
    rw [at_sub] at hp
    rcases hk.1.eq_or_lt with he|he
    · have hg : atL B (d.hi i) = 1 := by
        rw [front_eval,hi,div_eq_iff hpos.ne'];ring
      rw [←d.inj he,hg] at hp
      exact False.elim (by linarith [d.impulse_hi i])
    · have h1 : d.top k ≤ d.h (d.a i) := hd k hk
      obtain ⟨j,hj,_⟩ := latest_past he h1 le_rfl
      obtain ⟨h2,h3,h4⟩ := d.prev_some hj
      have heq := d.impulse_up i k
      rw [packet,prev,ite_eq_right (ne_of_apply_ne d.a he.ne'),hj,read_some] at heq
      refine ⟨j,⟨(d.latest_some.mp hj).2.2 i he h1,h2.trans hk.2⟩,h2,h3,h4,?_⟩
      rw [at_sub,at_sub,sub_eq_zero.mp heq]
  · intro k hk hp
    rw [at_sub] at hp
    have hs := d.impulse_pos i k (d.lo k) le_rfl (d.width k).le
    have ht : 0 < atL B (d.lo k) := by linarith
    rw [front_eval,lo,div_pos_iff_of_pos_right hpos] at ht
    obtain ⟨j,hj,hv⟩ := d.right_hit hk.2 (by linarith)
    obtain ⟨h2,h3,h4⟩ := d.next_some hj
    refine ⟨j,⟨hk.1.trans h2.le,hv⟩,h2,h3,h4,?_⟩
    rw [at_sub,at_sub,d.impulse_dn,hj,read_some]

end Transpose.Robin.Fit.Hills
