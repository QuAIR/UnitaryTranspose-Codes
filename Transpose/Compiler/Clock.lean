module

public import Transpose.Compiler.Sum

@[expose] public section

/-! Direct-sum composition and clock cancellation for routes with
distributed starting and finishing times. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Compiler

variable {d : ℕ} {lo hi lo' hi' : ℤ} {I O J W : ℤ → Kernel d}

theorem Flow.widen (f : Flow d lo hi I O) (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    Flow d lo' hi' I O := by
  obtain ⟨X,Y,hs,hb,h₁,h₂⟩ := f
  exact ⟨X,Y,hs,hb,fun t ht => h₁ t (ht.trans hl), fun t ht => h₂ t (hh.trans ht)⟩

theorem Flow.add (f : Flow d lo hi I O) (g : Flow d lo hi J W) :
    Flow d lo hi (I+J) (O+W) := by
  obtain ⟨X,Y,hs,hb,h₁,h₂⟩ := f
  obtain ⟨X',Y',hs',hb',h₁',h₂'⟩ := g
  refine ⟨X+X',Y+Y',fun t => (hs t).add (hs' t),?_,?_,?_⟩
  · intro t
    simp only [Pi.add_apply]
    rw [add_sub_add_comm, hb, hb']
    abel
  · intro t ht
    rw [Pi.add_apply,h₁ _ ht,h₁' _ ht,add_zero]
  · intro t ht
    rw [Pi.add_apply,h₂ _ ht,h₂' _ ht,add_zero]

theorem Flow.change (f : Flow d lo hi I O) (h : ∀ t, I t - O t = J t - W t) :
    Flow d lo hi J W := by
  obtain ⟨X,Y,hs,hb,h₁,h₂⟩ := f
  exact ⟨X,Y,hs,fun t => (hb _).trans (h t),h₁,h₂⟩

theorem Flow.trans (f : Flow d lo hi I J) (g : Flow d lo' hi' J O) :
    Flow d (min lo lo') (max hi hi') I O := by
  have a := f.widen (min_le_left lo lo') (le_max_left hi hi')
  have b := g.widen (min_le_right lo lo') (le_max_right hi hi')
  apply (a.add b).change
  intro t
  simp only [Pi.add_apply]
  abel

theorem Flow.toPath {q : ℕ} {K L : Kernel d}
    (f : Flow d 0 q (atTick 0 K) (atTick q L)) : Path q K L := by
  obtain ⟨X,Y,hs,hb,h₁,h₂⟩ := f
  let F : ℕ → Kernel d := fun t => X t + atTick q L t
  have h₀ : F 0 = K := by
    have he := hb 0
    rw [h₁ _ le_rfl,sub_zero,show atTick 0 K 0 = K by simp [atTick]] at he
    simp only [F,Nat.cast_zero,he,sub_add_cancel]
  have he : F q = L := by simp [F,h₂ _ le_rfl,atTick]
  refine ⟨F, h₀ ▸ EqOn.refl _, he ▸ EqOn.refl _, ?_⟩
  intro t ht
  have htx : F t = X t := by
    simp [F,atTick,ht.ne]
  have hty : F (t+1) = Y ((t:ℤ)+1) := by
    have hh := hb ((t:ℤ)+1)
    rw [show atTick 0 K (t+1) = 0 by simp [atTick,show (t:ℤ)+1 ≠ 0 by omega]] at hh
    rw [show F (t+1) = X ((t:ℤ)+1) + atTick q L ((t:ℤ)+1) by simp [F]]
    exact sub_eq_sub_iff_add_eq_add.mp hh |>.trans (zero_add _)
  rw [htx,hty]
  exact hs _

end Transpose.Compiler
