module

public import Transpose.Comparison.Robin.PayData
public import Transpose.Comparison.Robin.Spatial
public import Transpose.Comparison.Robin.SigHills

@[expose] public section

/-! Excursion intervals for a finite pressure profile. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Transpose.Robin.Fit.Hills
open MeasureTheory Real Filter Set
open scoped Topology Classical
variable {I : Type} (d : Hills I) {i : I} {x y z : ℝ}

structure Ascend : Prop where
  cont : Continuous d.h
  escape : ∀ i, ∃ x, d.a i < x ∧ d.top i < d.h x
  loc : ∀ i, IsLocalMax d.h (d.a i)

def above (i : I) := {x : ℝ | d.a i < x ∧ d.top i < d.h x}
def upperStop (i : I) := sInf (d.above i)

theorem above_late (hx : x ∈ d.above i) : d.b i < x := by
  by_contra! hn
  exact hx.2.not_ge ((d.fall i).antitoneOn (left_mem_Icc.mpr (d.span i).le)
    (mem_Icc.mpr ⟨hx.1.le,hn⟩) hx.1.le)

theorem above_bdd (i : I) : BddBelow (d.above i) :=
  ⟨d.b i,fun _ hx => (d.above_late hx).le⟩

theorem upperStop_le (hx : x ∈ d.above i) : d.upperStop i ≤ x :=
  csInf_le (d.above_bdd i) hx

theorem upperStop_span (hd : d.Ascend) (i : I) : d.a i < d.upperStop i :=
  (d.span i).trans_le (le_csInf (hd.escape i) fun _ h => (d.above_late h).le)

theorem upperStop_dom (hd : d.Ascend) (hx : x ∈ Icc (d.a i) (d.upperStop i)) :
    d.h x ≤ d.top i := by
  by_contra! hn
  have ha : d.a i < x := lt_of_le_of_ne hx.1 (by rintro rfl; exact lt_irrefl _ hn)
  have hh := (isOpen_lt continuous_const hd.cont).mem_nhds
    (show x ∈ {y | d.top i < d.h y} from hn)
  obtain ⟨t,ht,hh'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (mem_nhdsWithin_of_mem_nhds hh)
  obtain ⟨w,hw,hxw⟩ := exists_between (max_lt ha ht)
  exact hxw.not_ge (hx.2.trans (d.upperStop_le
    ⟨(max_lt_iff.mp hw).1,hh' ⟨(max_lt_iff.mp hw).2,hxw⟩⟩))

theorem upperStop_tie (hd : d.Ascend) (i : I) : d.top i = d.h (d.upperStop i) := by
  refine le_antisymm ?_ (d.upperStop_dom hd (right_mem_Icc.mpr (d.upperStop_span hd i).le))
  by_contra! hn
  have hh := (isOpen_lt hd.cont continuous_const).mem_nhds
    (show d.upperStop i ∈ {z | d.h z < d.top i} from hn)
  obtain ⟨t,ht,hh'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (mem_nhdsWithin_of_mem_nhds hh)
  have hne : (d.above i).Nonempty := hd.escape i
  obtain ⟨w,hw,hw'⟩ := exists_lt_of_csInf_lt hne ht
  have he : d.upperStop i < w := lt_of_le_of_ne (d.upperStop_le hw) (by
    intro h
    rw [h] at hn
    exact hn.not_ge hw.2.le)
  exact hw.2.not_ge (le_of_lt (hh' ⟨he,hw'⟩))

variable [Fintype I]

theorem Z_iff (hd : d.Ascend) : i ∈ d.Z x ↔ x ∈ Ioc (d.a i) (d.upperStop i) := by
  rw [Z,d.mem_chain]
  constructor
  · rintro ⟨⟨ha,hr⟩,hx⟩
    refine ⟨ha,?_⟩
    by_contra! hn
    have hne : (d.above i).Nonempty := hd.escape i
    obtain ⟨w,hw,hw'⟩ := exists_lt_of_csInf_lt hne hn
    obtain ⟨k,hk,hkw,ht,_⟩ := d.cut hw' le_rfl (hx.trans hw.2.le)
    have h1 := d.sepR ((d.above_late hw).trans hkw)
    exact hw.2.not_ge (ht.trans (hr k ((d.span i).trans h1) hk))
  · rintro ⟨ha,hx⟩
    exact ⟨⟨ha,fun k hk hk' => d.upperStop_dom hd ⟨hk.le,hk'.le.trans hx⟩⟩,
      d.upperStop_dom hd ⟨ha.le,hx⟩⟩

def upperFamily : Pay.Family I := ⟨d.a,d.upperStop,d.γ⟩
def lowerFamily : Pay.Family I := ⟨fun i => -d.rev.upperStop i,d.b,d.rev.γ⟩

theorem upperFamily_ok (hd : d.Ascend) : Pay.Top d.upperFamily d.h where
  span := d.upperStop_span hd
  pos := d.γ_nonneg
  tie := d.upperStop_tie hd
  dom _ _ := d.upperStop_dom hd
  loc := hd.loc

theorem lowerFamily_ok (hd : d.rev.Ascend) : Pay.Bot d.lowerFamily d.h where
  span i := by
    have he : -d.b i < d.rev.upperStop i := d.rev.upperStop_span hd i
    change -d.rev.upperStop i < d.b i
    linarith
  pos := d.rev.γ_nonneg
  tie i := by
    have he := d.rev.upperStop_tie hd i
    rw [rev_top] at he
    exact (neg_inj.mp (show -d.h (d.b i) = -d.h (-d.rev.upperStop i) from he)).symm
  dom i z hz := by
    change -d.rev.upperStop i ≤ z ∧ z ≤ d.b i at hz
    have hl := d.rev.upperStop_dom hd (i := i) (x := -z)
      ⟨neg_le_neg hz.2,by linarith [hz.1]⟩
    rw [rev_top,rv] at hl
    exact neg_le_neg_iff.mp hl
  loc i := by
    have ht : Tendsto (fun z : ℝ => -z) (𝓝 (d.b i)) (𝓝 (-d.b i)) :=
      continuous_neg.tendsto _
    have hf : ∀ᶠ z in 𝓝 (-d.b i), d.rev.h z ≤ d.rev.h (d.rev.a i) := hd.loc i
    change ∀ᶠ z in 𝓝 (d.b i), d.h (d.b i) ≤ d.h z
    filter_upwards [ht.eventually hf] with z hz
    rw [rv,show d.rev.h (d.rev.a i) = -d.h (d.b i) from d.rv _] at hz
    exact neg_le_neg_iff.mp hz

end Transpose.Robin.Fit.Hills
