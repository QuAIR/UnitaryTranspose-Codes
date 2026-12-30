module

public import Transpose.Comparison.Weak.Avg

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace Transpose.Weak
open Real MeasureTheory
variable {n i j : ℕ} {r s : Marks} {u v a b δ : ℝ} {f g : Marks → ℝ}

def cube (δ : ℝ) : List ℕ → (Marks → ℝ) → Marks → ℝ
  | [], f => f
  | i :: l, f => one δ i (cube δ l f)

variable {l m : List ℕ}

theorem Lip.cube (h : Lip n a f) (hd : 0 < δ) (l : List ℕ) :
    Lip n a (cube δ l f) := by
  induction l with
  | nil => exact h
  | cons j l ih => exact ih.one hd j

theorem Nice.cube (h : Nice n f) (hd : 0 < δ) (l : List ℕ) :
    Nice n (cube δ l f) := by
  induction l with
  | nil => exact h
  | cons j l ih => exact ih.one hd j

theorem cube_perm (h : Lip n a f) (hd : 0 < δ) (e : l.Perm m) :
    cube δ l f = cube δ m f := by
  induction e with
  | nil => rfl
  | cons i _ ih => simp only [cube,ih]
  | swap i j l => exact one_comm (h.cube hd l) hd _ _
  | trans _ _ ih ik => exact ih.trans ik

theorem cube_move (δ : ℝ) (l : List ℕ) (f : Marks → ℝ) (r : Marks) (j : ℕ) (x : ℝ) :
    cube δ l f (shift r j x) = cube δ l (fun s => f (shift s j x)) r := by
  induction l generalizing r with
  | nil => rfl
  | cons k l ih =>
    simp only [cube,one]
    exact congrArg (avg δ) (funext fun z => by rw [shift_comm,ih])

theorem cube_sub (h : Lip n a f) (k : Lip n b g) (hd : 0 < δ) (l : List ℕ)
    (r : Marks) :
    cube δ l (fun s => f s - g s) r = cube δ l f r - cube δ l g r := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih =>
    simp only [cube,one,ih]
    exact avg_sub δ ((h.cube hd l).cont r i) ((k.cube hd l).cont r i)

theorem cube_mul (δ : ℝ) (l : List ℕ) (x : ℝ) (f : Marks → ℝ) (r : Marks) :
    cube δ l (fun s => x * f s) r = x * cube δ l f r := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih =>
    simp only [cube,one,ih]
    exact avg_mul δ _ _

def Box (r : Marks) (δ : ℝ) (l : List ℕ) (s : Marks) : Prop :=
  ∀ k, if k ∈ l then r k ≤ s k ∧ s k ≤ r k+δ else s k = r k

theorem Box.start (r : Marks) (δ : ℝ) : Box r δ [] r := by
  intro k
  simp

theorem Box.next (h : Box (shift r i u) δ l s) (hi : i ∉ l) (hu : u ∈ Set.Icc (0:ℝ) δ) :
    Box r δ (i::l) s := by
  intro k
  have t := h k
  by_cases hk : k=i
  · subst k
    simp [hi,shift] at t
    simp [t,hu.1,hu.2]
  · simpa only [shift,hk,ite_false,add_zero,List.mem_cons,false_or] using t

theorem Box.near (h : Box r δ l s) (hd : 0 < δ) (n : ℕ) : Near n s r δ := by
  intro k _
  have t := h k
  split at t
  · rw [abs_of_nonneg (sub_nonneg.mpr t.1)]
    linarith [t.2]
  rw [t,sub_self,abs_zero]
  exact hd.le

theorem cube_mono_box (h : Lip n a f) (k : Lip n b g) (hd : 0 < δ)
    (hl : l.Nodup) (hb : ∀ s, Box r δ l s → f s ≤ g s) :
    cube δ l f r ≤ cube δ l g r := by
  induction l generalizing r with
  | nil => exact hb r (Box.start _ _)
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    refine avg_le hd ((h.cube hd l).cont r i) ((k.cube hd l).cont r i) ?_
    exact fun z hz => ih hl (fun s hs => hb s (hs.next hi hz))

theorem cube_const (hd : 0 < δ) (l : List ℕ) (x : ℝ) (r : Marks) :
    cube δ l (fun _ => x) r = x := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih => simp only [cube,one,ih,avg_const hd]

theorem lip_const (n : ℕ) (x : ℝ) : Lip n 0 (fun _ => x) := by
  intro _ _ _ _
  simp

theorem cube_lower (h : Lip n a f) (hd : 0 < δ) (hl : l.Nodup)
    (hb : ∀ s, Box r δ l s → v ≤ f s) : v ≤ cube δ l f r := by
  simpa only [cube_const hd] using cube_mono_box (lip_const n v) h hd hl hb

theorem cube_upper (h : Lip n a f) (hd : 0 < δ) (hl : l.Nodup)
    (hb : ∀ s, Box r δ l s → f s ≤ v) : cube δ l f r ≤ v := by
  simpa only [cube_const hd] using cube_mono_box h (lip_const n v) hd hl hb

theorem cube_abs (h : Lip n a f) (hd : 0 < δ) (hl : l.Nodup)
    (hb : ∀ s, Box r δ l s → |f s| ≤ v) : |cube δ l f r| ≤ v :=
  abs_le.mpr ⟨cube_lower h hd hl (fun s hs => (abs_le.mp (hb s hs)).1),
    cube_upper h hd hl (fun s hs => (abs_le.mp (hb s hs)).2)⟩

theorem cube_close (h : Lip n a f) (hd : 0 < δ) (hl : l.Nodup) (r : Marks) :
    |cube δ l f r - f r| ≤ a*δ := by
  have hb := cube_abs (h.sub (lip_const n (f r))) hd hl (r := r) (v := a*δ)
    (fun s hs => h (hs.near hd n))
  rwa [cube_sub h (lip_const n (f r)) hd,cube_const hd] at hb

end Transpose.Weak
