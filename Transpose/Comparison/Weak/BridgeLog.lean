module

public import Transpose.Comparison.Weak.BridgeMass

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Robin.Bridge
open Real MeasureTheory Filter Set Sig
open scoped Topology
variable {n i j : ℕ} {r s : Marks} {u v a b x y z δ : ℝ}

theorem half_lip {f f' : ℝ → ℝ} (hd : ∀ z, HasDerivAt f (f' z) z)
    (hb : ∀ z, |f' z| ≤ 1/2) (x y : ℝ) : |f x - f y| ≤ |x-y|/2 := by
  have hl (x y : ℝ) (hxy : y < x) : |f x - f y| ≤ |x-y| / 2 := by
    have hc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
    obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope f f' hxy hc.continuousOn (fun w _ => hd w)
    have hh := hb z
    rw [he,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr hxy).ne')] at hh
    linarith
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm x]
    exact hl y x h
  · simp [h]
  exact hl x y h

theorem centered (a x : ℝ) : p a x = p 0 (x-a) := by
  rw [p,p,show (0:ℝ)-(x-a) = a-x by ring]

theorem p_lip (a b x : ℝ) : |p a x - p b x| ≤ |a-b| / 2 := by
  have hp (z : ℝ) : |q 0 z| ≤ 1/2 := by
    rw [abs_of_pos (q_pos _ _)]
    linarith [q_le 0 z]
  rw [centered a,centered b]
  simpa only [sub_sub_sub_cancel_left,abs_sub_comm b] using
    half_lip (p_has 0) hp (x-a) (x-b)

theorem log_p_lip (a b x y : ℝ) :
    |log (p a x) - log (p b y)| ≤ |(x-a)-(y-b)| / 2 := by
  have hp (z : ℝ) : |(1-p 0 z)/2| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith [p_pos 0 z,p_lt 0 z]
  rw [centered a,centered b]
  exact half_lip (log_p_has 0) hp _ _

theorem log_g (a b z : ℝ) :
    log (g a b z) = log (p a z) + log (p z b) + log (p b a) := by
  have ht : p z b = 1-p b z := by
    rw [p,p,show (z-b)/2 = -((b-z)/2) by ring,Real.exp_neg]
    field_simp
    ring
  have he : g a b z = p a z * p z b * p b a := by
    rw [g_pair,ht,show p b a = 1 / (1+exp ((b-a)/2)) from rfl]
    ring
  rw [he,log_mul (mul_pos (p_pos _ _) (p_pos _ _)).ne' (p_pos _ _).ne',
    log_mul (p_pos _ _).ne' (p_pos _ _).ne']

theorem log_g_lip (ha : |a-x| ≤ u) (hb : |b-y| ≤ u) (z : ℝ) :
    |log (g a b z)-log (g x y z)| ≤ 2*u := by
  have h₁ := log_p_lip a x z z
  have h₂ := log_p_lip z z b y
  have h₃ := log_p_lip b y a x
  rw [show z-a-(z-x) = -(a-x) by ring, abs_neg] at h₁
  rw [sub_sub_sub_cancel_right] at h₂
  rw [sub_sub_sub_comm] at h₃
  have h₄ := abs_sub (a-x) (b-y)
  rw [log_g,log_g,abs_le]
  constructor <;> linarith only [ha,hb,(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2,h₄]

theorem delta_le (ha : 0 < a) (hb : 0 < b) (he : |log a-log b| ≤ u) : a-b ≤ u*a := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hh
  have hx : 1-u ≤ b/a := by linarith only [hh,(abs_le.mp he).2]
  linarith only [(le_div_iff₀ ha).mp hx]

theorem g_lip (ha : |a-x| ≤ u) (hb : |b-y| ≤ u) (z : ℝ) :
    |g a b z - g x y z| ≤ 2*u*(g a b z+g x y z) := by
  have he := log_g_lip ha hb z
  have hp := g_pos a b z
  have hq := g_pos x y z
  have h₁ := delta_le hp hq he
  rw [abs_sub_comm] at he
  have h₂ := delta_le hq hp he
  have hu : 0 ≤ u := (abs_nonneg _).trans ha
  rw [abs_le]
  constructor <;> nlinarith

theorem log_g_spatial (a b x y : ℝ) :
    |log (g a b x) - log (g a b y)| ≤ |x-y|/2 := by
  apply half_lip (fun z => (g_has a b z).log (g_pos _ _ _).ne')
  intro z
  rw [abs_div,abs_of_pos (g_pos _ _ _),abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4),
    div_le_iff₀ (g_pos _ _ _)]
  linarith only [T_abs a b z]

theorem g_move (a b z : ℝ) (ht : 0 < u) (hu : u ≤ 1) :
    |(g a b (z-u)-g a b z)/u| ≤ g a b z := by
  have he := log_g_spatial a b (z-u) z
  rw [show z-u-z = -u by ring,abs_neg,abs_of_pos ht] at he
  have hp := g_pos a b (z-u)
  have hq := g_pos a b z
  have h₁ := delta_le hp hq he
  rw [abs_sub_comm] at he
  have h₂ := delta_le hq hp he
  have hx : g a b (z-u) ≤ 2 * g a b z := by nlinarith
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,abs_le]
  constructor <;> nlinarith

end Transpose.Robin.Bridge
