module

public import Transpose.Comparison.Robin.Local
public import Transpose.Comparison.Robin.Rate

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Fit.Hills
open Filter Set
open scoped Topology
variable {I : Type} {d : Hills I} {x : ℝ} {r : ℝ → ℝ} {u v : I → ℝ}

def Ties (d : Hills I) (r : ℝ → ℝ) : Prop :=
  ∀ i j, d.top i = d.top j → r (d.a i) = r (d.a j)
def Away (d : Hills I) (x : ℝ) : Prop := ∀ i, d.h x ≠ d.top i

theorem lin_iff {a b c e : ℝ} (he : a=b → c=e) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), a ≤ b ↔ a+t*c ≤ b+t*e := by
  have h (a c : ℝ) : Tendsto (fun t : ℝ => a+t*c) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    have hv : Tendsto (fun t : ℝ => a+t*c) (𝓝[>] (0:ℝ)) (𝓝 (a+0*c)) :=
      (continuous_const.add (continuous_id'.mul continuous_const)).continuousWithinAt
    simpa only [zero_mul,add_zero] using hv
  rcases lt_trichotomy a b with hh|hh|hh
  · filter_upwards [((h b e).sub (h a c)).eventually_const_lt (sub_pos.mpr hh)] with t ht
    exact iff_of_true hh.le (sub_pos.mp ht).le
  · rw [he hh,hh];simp
  · filter_upwards [((h a c).sub (h b e)).eventually_const_lt (sub_pos.mpr hh)] with t ht
    exact iff_of_false hh.not_ge (sub_pos.mp ht).not_ge

variable [Fintype I]
theorem perturb_event (hi : d.Ties r) (hx : d.Away x) (u : I → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ e : Hills I, d.a = e.a →
      e.h x = d.h x + t*r x → (∀ i, e.top i = d.top i + t*r (d.a i)) →
      (∀ i, e.h (u i) = d.h (u i) + t*r (u i)) → d.Perturb e x u r t := by
  have h1 := eventually_all.mpr fun i => eventually_all.mpr fun j => lin_iff (hi i j)
  have h2 := eventually_all.mpr fun i =>
    lin_iff (c := r x) (e := r (d.a i)) ((hx i).elim)
  filter_upwards [h1,h2] with t ht ht'
  intro e ha hc hp hv
  refine ⟨⟨ha,?_,?_⟩,by linarith,hp,hv⟩
  · intro i j
    rw [hp,hp]
    exact ht i j
  · intro i
    rw [hc,hp]
    exact ht' i

theorem both (hi : d.Ties r) (hj : d.rev.Ties (refl r)) (hx : d.Away x)
    (hy : d.rev.Away (-x)) (u v : I → ℝ) (hf : ∀ p, 0 ≤ r p)
    {F : ℝ → ℝ → ℝ} (he : d.Adequate F r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ e : Hills I, d.h ≤ e.h ∧ e.h ≤ F t ∧
      d.Perturb e x u r t ∧ d.rev.Perturb e.rev (-x) v (refl r) t := by
  let S := {x} ∪ range d.a ∪ range d.b ∪ range u ∪ range (fun i => -v i)
  have hs : S.Finite := ((((finite_singleton x).union (finite_range d.a)).union
    (finite_range d.b)).union (finite_range u)).union (finite_range _)
  filter_upwards [d.tilt_le hs he,d.tilt_eq hs hf,perturb_event hi hx u,
    perturb_event hj hy v] with t hb ht hu hv
  let e := d.tilt (fun y => t*r y) hs
  have hc : e.h x = d.h x + t*r x := ht x (by simp [S])
  have ha (i : I) : e.top i = d.top i + t*r (d.a i) :=
    ht (d.a i) (by simp [S])
  have hd (i : I) : e.bot i = d.bot i + t*r (d.b i) :=
    ht (d.b i) (by simp [S])
  have hu' (i : I) : u i ∈ S := by simp [S]
  refine ⟨e,d.tilt_ge _ hs,hb,hu e rfl hc ha (fun i => ht _ (hu' i)),hv e.rev rfl ?_ ?_ ?_⟩
  · rw [rv,rv,hc,refl,neg_neg];ring
  · intro i
    rw [rev_top,hd,rev_top,refl]
    change _ = -d.bot i + t * -r (- -d.b i)
    rw [neg_neg];ring
  · intro i
    have hz : -v i ∈ S := Or.inr ⟨i,rfl⟩
    change -e.h (-v i) = -d.h (-v i) + t * -r (-v i)
    have hg : e.h (-v i) = _ := ht _ hz
    rw [hg];ring

end Transpose.Robin.Fit.Hills
