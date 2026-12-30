module

public import Transpose.Comparison.Robin.SigTie

@[expose] public section

/-! Borel dependence of equal-height derivative agreement on a pair of
parameters. Local maximality can be expressed on rational open intervals.
The existential quantifier over the two spatial locations is a projection
of a countable union of compact sets. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Sig.Box
open MeasureTheory Set Filter
open scoped Topology

abbrev Pair := ℝ × ℝ
abbrev Config := Pair × Pair

variable (f d : Pair → ℝ → ℝ)

def exposed (A B : Port) : Set Config :=
  {u | (u.2.1 ∈ win A ∧ u.2.2 ∈ win B ∧ d u.1 u.2.1 ≠ d u.1 u.2.2) ∧
    (f u.1 u.2.1 = f u.1 u.2.2 ∧
    (∀ x ∈ win A, f u.1 x ≤ f u.1 u.2.1) ∧ (∀ y ∈ win B, f u.1 y ≤ f u.1 u.2.2))}

def upper (t : Pair) : Prop :=
  ∀ x y, IsLocalMax (f t) x → IsLocalMax (f t) y →
    f t x = f t y → d t x = d t y

theorem upper_compl :
    {t | upper f d t}ᶜ = ⋃ A, ⋃ B, Prod.fst '' exposed f d A B := by
  ext t
  constructor
  · intro ht
    change ¬upper f d t at ht
    unfold upper at ht
    push Not at ht
    obtain ⟨x,y,hx,hy,he,hd⟩ := ht
    obtain ⟨A,xa,ma⟩ := around (show {z | f t z ≤ f t x} ∈ 𝓝 x from hx)
    obtain ⟨B,yb,mb⟩ := around (show {z | f t z ≤ f t y} ∈ 𝓝 y from hy)
    exact mem_iUnion.mpr ⟨A,mem_iUnion.mpr ⟨B,(t,x,y),
      ⟨⟨xa,yb,hd⟩,he,fun _ h => ma h,fun _ h => mb h⟩,rfl⟩⟩
  intro ht hu
  obtain ⟨A,hA⟩ := mem_iUnion.mp ht
  obtain ⟨B,⟨s,x,y⟩,⟨⟨hx,hy,hd⟩,he,ma,mb⟩,rfl⟩ := mem_iUnion.mp hA
  have h₁ : IsLocalMax (f s) x :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) (fun _ hz => ma _ hz)
  have h₂ : IsLocalMax (f s) y :=
    Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2) (fun _ hz => mb _ hz)
  exact hd (hu x y h₁ h₂ he)

theorem upper_measurable (hf : Continuous (Function.uncurry f))
    (hd : Continuous (Function.uncurry d)) : MeasurableSet {t | upper f d t} := by
  rw [← compl_compl {t | upper f d t},upper_compl]
  apply MeasurableSet.compl
  apply MeasurableSet.iUnion
  intro A
  apply MeasurableSet.iUnion
  intro B
  let a := fun u : Config => (u.1,u.2.1)
  let b := fun u : Config => (u.1,u.2.2)
  have ca : Continuous a := continuous_fst.prodMk continuous_snd.fst
  have cb : Continuous b := continuous_fst.prodMk continuous_snd.snd
  have cl (V : Set ℝ) (c : Config → Pair × ℝ) (cc : Continuous c) :
      IsClosed {u : Config | ∀ x ∈ V, f u.1 x ≤ Function.uncurry f (c u)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ => isClosed_le
      (hf.comp (continuous_fst.prodMk continuous_const)) (hf.comp cc)))
  have ho : IsOpen {u : Config | u.2.1 ∈ win A ∧ u.2.2 ∈ win B ∧
      d u.1 u.2.1 ≠ d u.1 u.2.2} :=
    (isOpen_Ioo.preimage continuous_snd.fst).inter
      ((isOpen_Ioo.preimage continuous_snd.snd).inter
        (isClosed_eq (hd.comp ca) (hd.comp cb)).isOpen_compl)
  have hc : IsClosed {u : Config | f u.1 u.2.1 = f u.1 u.2.2 ∧
      (∀ x ∈ win A, f u.1 x ≤ f u.1 u.2.1) ∧ (∀ y ∈ win B, f u.1 y ≤ f u.1 u.2.2)} :=
    (isClosed_eq (hf.comp ca) (hf.comp cb)).inter
      ((cl (win A) a ca).inter (cl (win B) b cb))
  have lc : IsLocallyClosed (exposed f d A B) :=
    ho.isLocallyClosed.inter hc.isLocallyClosed
  let _ : LocallyCompactSpace (exposed f d A B) := lc.locallyCompactSpace
  have hs : IsSigmaCompact (exposed f d A B) :=
    isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,e⟩ := hs.image continuous_fst
  rw [← e]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

end Transpose.Robin.Sig.Box
