module

public import Transpose.Comparison.Robin.Monotone

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
variable {I : Type} (d : Hills I)

def move (u v : ℝ) : Hills I where
  h x := d.h (x+u) + v
  a i := d.a i - u
  b i := d.b i - u
  span i := sub_lt_sub_right (d.span i) _
  sep {i j} ne := (d.sep ne).imp (fun h => sub_lt_sub_right h _) (fun h => sub_lt_sub_right h _)
  fall i := by
    intro x hx y hy he
    simp only [Set.mem_Icc] at hx hy
    exact add_lt_add_left (d.fall i (Set.mem_Icc.mpr ⟨by linarith,by linarith⟩)
      (Set.mem_Icc.mpr ⟨by linarith,by linarith⟩) (add_lt_add_left he u)) v
  cut {x y t} h hx hy := by
    obtain ⟨i,h1,h2,h3,h4⟩ := d.cut (add_lt_add_left h u) (t := t-v)
      (by linarith) (by linarith)
    exact ⟨i,by linarith,by linarith,by rw [sub_add_cancel];linarith,
      by rw [sub_add_cancel];linarith⟩

theorem move_rev (u v : ℝ) : (d.move u v).rev = d.rev.move (-u) (-v) := by
  simp only [rev,move]
  congr 1 <;> funext _ <;> simp <;> ring_nf

@[simp] theorem move_top (u v : ℝ) (i : I) : (d.move u v).top i = d.top i + v := by
  simp [top,move]
@[simp] theorem move_bot (u v : ℝ) (i : I) : (d.move u v).bot i = d.bot i + v := by
  simp [bot,move]
@[simp] theorem move_hi (u v : ℝ) (i : I) : (d.move u v).hi i = d.hi i + v := by
  rw [hi,hi,move_top];ring
@[simp] theorem move_lo (u v : ℝ) (i : I) : (d.move u v).lo i = d.lo i + v := by
  rw [lo,lo,move_bot];ring

variable [Fintype I]
theorem move_prev (u v : ℝ) (i : I) : (d.move u v).prev i = d.prev i := by
  cases he : d.prev i with
  | none =>
    apply (d.move u v).latest_none.mpr
    intro j hj
    have ha : d.a j - u < d.a i - u := hj
    rw [move_top,move_top]
    exact add_lt_add_left (d.latest_none.mp he j (by linarith)) v
  | some j =>
    obtain ⟨h1,h2,h3⟩ := d.latest_some.mp he
    apply (d.move u v).latest_some.mpr
    simp only [move_top,add_le_add_iff_right]
    exact ⟨sub_lt_sub_right h1 _,h2,fun k hk ht =>
      sub_le_sub (h3 k (by change d.a k-u < d.a i-u at hk;linarith) ht) le_rfl⟩
theorem move_next (u v : ℝ) (i : I) : (d.move u v).nextR i = d.nextR i := by
  rw [nextR,nextR,move_rev,move_prev]

def raiseL (v : ℝ) (f : Line) : Line := (f.1 + f.2*v, f.2)

theorem at_raise (v : ℝ) (f : Line) (x : ℝ) :
    atL (raiseL v f) (x+v) = atL f x := by
  simp only [atL,raiseL];ring

theorem move_fit (u v : ℝ) (i : I) : (d.move u v).fit i = raiseL v (d.fit i) := by
  have hs : (d.move u v).Solution (fun j => raiseL v (d.fit j)) := by
    constructor
    · intro j
      rw [move_hi,move_prev,at_raise,d.solves.top]
      cases d.prev j <;> simp [at_raise]
    · intro j
      rw [move_lo,move_next,at_raise,d.solves.bot]
      cases d.nextR j <;> simp [at_raise]
  exact congrFun ((d.move u v).solves.unique hs) i

theorem move_gamma (u v : ℝ) (i : I) : (d.move u v).γ i = d.γ i := by
  have he : (d.move u v).α = d.α := by funext j;rw [α,move_fit];rfl
  rw [γ,γ,move_prev,he]

theorem move_upper (u v x : ℝ) : (d.move u v).upper x = d.upper (x+u) := by
  have eq : (d.move u v).chain x ((d.move u v).h x) = d.chain (x+u) (d.h (x+u)) := by
    ext i
    rw [mem_chain,mem_chain,Record,Record]
    simp only [move_top]
    change (d.a i - u < x ∧ ∀ j, d.a i - u < d.a j - u → d.a j - u < x →
        d.top j+v ≤ d.top i+v) ∧ d.h (x+u)+v ≤ d.top i+v ↔ _
    simp only [sub_lt_iff_lt_add,add_le_add_iff_right,sub_add_cancel]
  rw [upper,upper,eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [move_gamma,move_top,show (d.move u v).h x = d.h (x+u)+v from rfl,add_sub_add_right_eq_sub]

theorem move_H (u v x : ℝ) : (d.move u v).H x = d.H (x+u)+v := by
  rw [H,H,move_upper,move_rev,move_upper,show -x + -u = -(x+u) by ring]
  change (d.h (x+u)+v) + _ - _ = _
  ring
end Transpose.Robin.Fit.Hills
