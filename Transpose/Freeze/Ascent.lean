module

public import Transpose.Freeze.Clock
public import Transpose.Pulse.Sweep.Cut
public import Transpose.Pulse.Chain

@[expose] public section

/-! Change from the full-size vacancy order to increasing heights. The
last full sweep need not be reconstructed from the single-knot formula:
the cut identity proves its output support directly. -/
noncomputable section
open Finset
namespace Transpose.Freeze
open Pulse

def heights (d : ℕ) (v : Profile) : Profile := fun t => v (d-t) ^ 2

theorem mass_back {d i : ℕ} (hi : i < d) (v : Profile) :
    mass v (d-i) = mass v (d-(i+1)) + v (d-i)^2 := by
  have h := mass_succ v (d-(i+1))
  rw [show d - (i+1) + 1 = d-i by omega] at h
  exact h

theorem heights_cut {d i : ℕ} (hi : i ≤ d) (v : Profile) :
    cut (heights d v) i = mass v d - mass v (d-i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [cut_succ, ih (by omega), heights]
    linarith [mass_back hi v]

def fullExit (d b : ℕ) := heights d (Transpose.Sweep.out d (atom d b))

theorem full_law {d u : ℕ} (hu : u < d) : Law (u+1) (fullExit d (d-u)) := by
  have h1 : 1 ≤ d-u := by omega
  have h2 : d-u ≤ d := by omega
  refine ⟨fun _ _ => sq_nonneg _, ?_⟩
  rw [fullExit, heights_cut hu, Transpose.Sweep.norm _ (by omega),
    atom_full h1 h2 h2, show d-(u+1) = d-u-1 by omega,
    Transpose.Sweep.cut _ h1 h2, atom_exit h1 h2, sub_zero]

theorem full_zero {d u i : ℕ} (hu : u < d) (hi : u < i) (hd : i < d) :
    fullExit d (d-u) i = 0 := by
  let v := Transpose.Sweep.out d (atom d (d-u))
  have h1 : 1 ≤ d-u := by omega
  have h2 : d-u ≤ d := by omega
  have hx : mass v (d-u-1) = 0 :=
    (Transpose.Sweep.cut _ h1 h2).trans (atom_exit h1 h2)
  have he := mass_mono v (show d-i ≤ d-u-1 by omega)
  have hs := mass_back hd v
  change v (d-i)^2 = 0
  linarith [sq_nonneg (v (d-i)), mass_nonneg v (d-(i+1))]

/-- Reversing the order makes the previous output prefixes larger.
This identifies the two descriptions of an adjacent full-array carry. -/
theorem full_join {d : ℕ} (hd : 1 ≤ d) {v w : Profile} (hv : mass v d = 1)
    (hw : mass w d = 1) (h : Join d v w) :
    Supply d (heights d (Transpose.Sweep.out d v)) (heights d w) := by
  apply (supply_iff _ _ _).mpr
  constructor
  · rw [heights_cut le_rfl, heights_cut le_rfl, Transpose.Sweep.norm _ hd, hv, hw]
    simp [mass]
  intro i hi
  rw [heights_cut hi, heights_cut hi, Transpose.Sweep.norm _ hd, hv, hw]
  by_cases hz : i = 0
  · rw [hz, Nat.sub_zero, Transpose.Sweep.norm _ hd, hv, hw]
  apply sub_le_sub_left
  have hh := (Transpose.Sweep.join_iff _ _).mp h (d-i+1) (by omega) (by omega)
  simpa using hh

theorem Fits.output {d j : ℕ} (h : Fits d j) :
    Law (2^j+1) (fullExit d (d-2^j)) ∧
    (∀ t, 2^j < t → t < d → fullExit d (d-2^j) t = 0) := by
  have hu : 2^j < d := by have := h.knot; omega
  exact ⟨full_law hu, fun _ ht hd => full_zero hu ht hd⟩

theorem Fits.schedule_of_ascent {d j : ℕ} (h : Fits d j) :
    ∃ T : History d 0,
      Schedule d (width j) (History.empty d (width j))
        (pad (fullExit d (d-2^j)) (2^j+1)) (shortCost j) T ∧
      T.boxes = shortCost j ∧ (∀ i < T.n, 1000 ≤ T.h i) ∧ T.boxes ≤ 2*d :=
  schedule h.1 h.output.1

end Transpose.Freeze
