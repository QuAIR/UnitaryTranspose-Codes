module

public import Transpose.Comparison.Robin.System

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit
variable {I : Type}
def mirror (f : Line) : Line := (1-f.1,f.2)
@[simp] theorem at_mirror (f : Line) (t : ℝ) : atL (mirror f) t = 1-atL f (-t) := by
  simp only [atL,mirror]
  ring

theorem read_mirror (F : I → Line) (i : Option I) (t k : ℝ) :
    read (fun j => mirror (F j)) i t k = 1-read F i (-t) (1-k) := by
  cases i <;> simp [at_mirror]

namespace Hills
variable [Fintype I] {d : Hills I} {F : I → Line}

theorem Solution.flip (hf : d.Solution F) :
    d.rev.Solution (fun j => mirror (F j)) where
  top i := by
    rw [at_mirror,read_mirror,rev_hi,neg_neg,sub_zero,hf.bot i]
    rfl
  bot i := by
    rw [at_mirror,read_mirror,rev_lo,neg_neg,sub_self,hf.top i,nextR,rev_rev]

theorem Solution.lower (hf : d.Solution F) (i : I) (t : ℝ)
    (hl : d.lo i ≤ t) (hh : t ≤ d.hi i) : 0 ≤ atL (F i) t := by
  have hu (k : I) : atL ((-F) k) (d.hi k) ≤ read (-F) (d.prev k) (d.hi k) 0 := by
    rw [Pi.neg_apply,at_neg,hf.top]
    cases d.prev k <;> simp [at_neg]
  have hb (k : I) : atL ((-F) k) (d.lo k) ≤ read (-F) (d.nextR k) (d.lo k) 0 := by
    rw [Pi.neg_apply,at_neg,hf.bot]
    cases d.nextR k <;> simp [at_neg]
  simpa only [Pi.neg_apply,at_neg,neg_nonpos] using d.nonpos hu hb i t hl hh

theorem Solution.upper (hf : d.Solution F) (i : I) (t : ℝ)
    (hl : d.lo i ≤ t) (hh : t ≤ d.hi i) : atL (F i) t ≤ 1 := by
  have h := hf.flip.lower i (-t) (by simpa only [rev_lo,neg_le_neg_iff] using hh)
    (by simpa only [rev_hi,neg_le_neg_iff] using hl)
  rwa [at_mirror,neg_neg,sub_nonneg] at h

theorem Solution.unique {G : I → Line} (hf : d.Solution F) (hg : d.Solution G) : F = G := by
  apply d.op_injective
  funext i
  change (atL (F i) (d.hi i) - read F (d.prev i) (d.hi i) 0,
    atL (F i) (d.lo i) - read F (d.nextR i) (d.lo i) 0) =
    (atL (G i) (d.hi i) - read G (d.prev i) (d.hi i) 0,
    atL (G i) (d.lo i) - read G (d.nextR i) (d.lo i) 0)
  rw [hf.top,hg.top,hf.bot,hg.bot]
  cases d.nextR i <;> simp

theorem fit_rev (d : Hills I) (i : I) : d.rev.fit i = mirror (d.fit i) :=
  congrFun (d.rev.solves.unique d.solves.flip) i

end Hills
end Transpose.Robin.Fit
