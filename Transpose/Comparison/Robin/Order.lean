module

public import Transpose.Comparison.Robin.OrderStep

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
variable {I J : Type} [Fintype I] [Fintype J] {d : Hills I} {e : Hills J}
variable {i : I} {j : J}

omit [Fintype I] [Fintype J] in
private theorem dualhi (d : Hills I) (e : Hills J) (i : I) (j : J) :
    min (e.rev.hi j) (d.rev.hi i) = -max (d.lo i) (e.lo j) := by
  rw [rev_hi,rev_hi]
  rcases le_total (d.lo i) (e.lo j) with h|h
  · rw [max_eq_right h,min_eq_left (neg_le_neg h)]
  · rw [max_eq_left h,min_eq_right (neg_le_neg h)]
omit [Fintype I] [Fintype J] in
private theorem duallo (d : Hills I) (e : Hills J) (i : I) (j : J) :
    max (e.rev.lo j) (d.rev.lo i) = -min (d.hi i) (e.hi j) := by
  rw [rev_lo,rev_lo]
  rcases le_total (d.hi i) (e.hi j) with h|h
  · rw [min_eq_left h,max_eq_right (neg_le_neg h)]
  · rw [min_eq_right h,max_eq_left (neg_le_neg h)]
omit [Fintype I] [Fintype J] in
private theorem dualover (d : Hills I) (e : Hills J) (i : I) (j : J) :
    e.rev.overlap d.rev j i ↔ d.overlap e i j := by
  rw [overlap,overlap,dualhi,duallo,neg_lt_neg_iff]
  exact and_congr_left' neg_lt_neg_iff
private theorem dualread (d : Hills I) (e : Hills J) (i : I) (j : J) (x : ℝ) :
    atL (e.rev.fit j - d.rev.fit i) (-x) = atL (d.fit i - e.fit j) x := by
  rw [at_sub,fit_rev,fit_rev,at_mirror,at_mirror,neg_neg,at_sub];ring

theorem descend (h : d.h ≤ e.h) (ho : d.overlap e i j)
    (hp : 0 < atL (d.fit i-e.fit j) (max (d.lo i) (e.lo j))) :
    ∃ k l, d.overlap e k l ∧ d.a i + e.b j < d.a k + e.b l ∧
      max (d.lo k) (e.lo l) ≤ max (d.lo i) (e.lo j) ∧
      max (d.lo i) (e.lo j) < min (d.hi k) (e.hi l) ∧
      atL (d.fit i - e.fit j) (max (d.lo i) (e.lo j)) ≤
        atL (d.fit k - e.fit l) (max (d.lo i) (e.lo j)) := by
  have hr : e.rev.h ≤ d.rev.h := fun x => neg_le_neg (h (-x))
  obtain ⟨l,k,hkl,hn,h1,h2,h3⟩ := ascend hr ((dualover d e i j).mpr ho)
    (by rw [dualhi,dualread];exact hp)
  change -e.b l + -d.a k < -e.b j + -d.a i at hn
  rw [duallo,dualhi,neg_lt_neg_iff] at h1
  rw [dualhi,dualhi,neg_le_neg_iff] at h2
  rw [dualhi,dualread,dualread] at h3
  exact ⟨k,l,(dualover d e k l).mp hkl,by linarith,h2,h1,h3⟩

theorem ordered (h : d.h ≤ e.h) (ho : d.a i < e.b j)
    {t : ℝ} (hi : d.bot i ≤ t) (hi' : t ≤ d.top i)
    (hj : e.bot j ≤ t) (hj' : t ≤ e.top j) {x : ℝ} (hl : t-2 ≤ x) (hh : x ≤ t+2) :
    atL (d.fit i) x ≤ atL (e.fit j) x := by
  have hg := maximum (fun k : I × J => d.overlap e k.1 k.2)
    (fun k => max (d.lo k.1) (e.lo k.2)) (fun k => min (d.hi k.1) (e.hi k.2))
    (fun k => d.a k.1 + e.b k.2) (fun k => d.fit k.1 - e.fit k.2)
    (fun k h1 h2 => by
      obtain ⟨i',j',hh'⟩ := ascend h h1 h2
      exact ⟨(i',j'),hh'⟩)
    (fun k h1 h2 => by
      obtain ⟨i',j',hh'⟩ := descend h h1 h2
      exact ⟨(i',j'),hh'⟩)
  have ha : max (d.lo i) (e.lo j) ≤ t-2 := by unfold lo;apply max_le <;> linarith
  have hb : t+2 ≤ min (d.hi i) (e.hi j) := by unfold Hills.hi;apply le_min <;> linarith
  have hs : d.overlap e i j := ⟨ho,lt_of_le_of_lt ha (lt_of_lt_of_le (by linarith) hb)⟩
  have ht : atL (d.fit i - e.fit j) x ≤ 0 := hg (i,j) hs x (ha.trans hl) (hh.trans hb)
  rwa [at_sub,sub_nonpos] at ht

end Transpose.Robin.Fit.Hills
