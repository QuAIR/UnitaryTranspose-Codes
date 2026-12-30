module

public import Transpose.Comparison.Robin.Range

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills

variable {I J : Type} [Fintype I] [Fintype J] {d : Hills I} {e : Hills J}
variable {i k : I} {j : J} {x y t : ℝ}

theorem latest_past (hx : x < y) (ht : t ≤ d.h x) (hy : d.h y ≤ t) :
    ∃ i, d.latest y t = some i ∧ x < d.b i := by
  obtain ⟨j,h1,h2,h3,_⟩ := d.cut hx ht hy
  cases he : d.latest y t with
  | none => exact False.elim ((d.latest_none.mp he j h1).not_ge h3)
  | some i =>
    refine ⟨i,rfl,?_⟩
    have h := (d.latest_some.mp he).2.2 j h1 h3
    rcases h.eq_or_lt with eq|lt
    · rwa [←d.inj eq]
    · exact h2.trans ((d.separate lt).trans (d.span i))

omit [Fintype I] in
theorem pred_past (h : d.h ≤ e.h) (ho : d.a i < e.b j) (ht : e.hi j < d.hi i) :
    ∃ l, e.prev j = some l ∧ d.a i < e.b l := by
  have h1 : e.top j < e.h (d.a i) :=
    lt_of_lt_of_le (by unfold hi at ht;linarith : e.top j < d.top i) (h (d.a i))
  have h2 : d.a i < e.a j := by
    by_contra! he
    have ha : e.h (d.a i) ≤ e.top j :=
      (e.fall j).antitoneOn (Set.left_mem_Icc.mpr (e.span j).le)
        (Set.mem_Icc.mpr ⟨he,ho.le⟩) he
    exact h1.not_ge ha
  exact latest_past h2 h1.le le_rfl

def overlap (d : Hills I) (e : Hills J) (i : I) (j : J) :=
  d.a i < e.b j ∧ max (d.lo i) (e.lo j) < min (d.hi i) (e.hi j)

theorem ascend (h : d.h ≤ e.h) (ho : d.overlap e i j)
    (hp : 0 < atL (d.fit i-e.fit j) (min (d.hi i) (e.hi j))) :
    ∃ k l, d.overlap e k l ∧ d.a k + e.b l < d.a i + e.b j ∧
      max (d.lo k) (e.lo l) < min (d.hi i) (e.hi j) ∧
      min (d.hi i) (e.hi j) ≤ min (d.hi k) (e.hi l) ∧
      atL (d.fit i - e.fit j) (min (d.hi i) (e.hi j)) ≤
        atL (d.fit k - e.fit l) (min (d.hi i) (e.hi j)) := by
  obtain ⟨ho,hw⟩ := ho
  rcases le_or_gt (d.hi i) (e.hi j) with g|g
  · rw [min_eq_left g] at hp hw ⊢
    have h1 := (max_lt_iff.mp hw).2
    cases he : d.prev i with
    | none =>
      rw [at_sub,d.solves.top,he,read_none] at hp
      exact False.elim (by linarith [e.solves.lower j (d.hi i) h1.le g])
    | some k =>
      obtain ⟨he1,he2,he3⟩ := d.prev_some he
      have hh := max_lt he2 h1
      have hu := le_min he3 g
      refine ⟨k,j,⟨he1.trans ho,hh.trans_le hu⟩,by linarith,hh,hu,?_⟩
      rw [at_sub,at_sub,d.solves.top,he,read_some]
  · rw [min_eq_right g.le] at hp hw ⊢
    obtain ⟨l,he,hel⟩ := pred_past h ho g
    obtain ⟨he1,he2,he3⟩ := e.prev_some he
    have hb := (e.separate he1).trans (e.span j)
    have hh := max_lt (max_lt_iff.mp hw).1 he2
    have hu := le_min g.le he3
    refine ⟨i,l,⟨hel,hh.trans_le hu⟩,by linarith,hh,hu,?_⟩
    rw [at_sub,at_sub,e.solves.top,he,read_some]

end Transpose.Robin.Fit.Hills
