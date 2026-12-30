module

public import Transpose.Freeze.Pieri
public import Transpose.Freeze.Push

@[expose] public section

/-! Equivalence between local mark products and global Weyl coordinates,
and identification of the final probability of the empty column. -/
noncomputable section
open Finset
namespace Transpose.Freeze
namespace Weyl

abbrev Columns := ℕ → ℕ
def coord (H : Columns) : Profile := fun i => (H i : ℝ) + i

theorem coord_incr {H : Columns} {n : ℕ}
    (h : ∀ i j, i < j → j < n → H i ≤ H j) : incr (coord H) n := by
  intro i j hij hj
  exact add_lt_add_of_le_of_lt (by exact_mod_cast h i j hij hj) (by exact_mod_cast hij)

theorem prod_reverse (f : Profile) (n : ℕ) :
    ∏ i ∈ range n, f (n-1-i) = ∏ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ', prod_range_succ f, ← ih]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [show n - (i+1) = n-1-i by omega]

theorem factor_left (H : Columns) (i j : ℕ) {l : Profile}
    (hl : l j = H (i+j+1)) :
    factor (coord H i) (coord H (i+1+j)) = leftFactor (H i) l j := by
  rw [factor, leftFactor, coord, coord, hl, show i+1+j = i+j+1 by omega, ← neg_div_neg_eq]
  push_cast
  congr 1 <;> ring

theorem factor_right (H : Columns) (i j : ℕ) {r : Profile}
    (hj : j < i) (hr : r j = H (i-1-j)) :
    factor (coord H i) (coord H (i-1-j)) = rightFactor (H i) r j := by
  have hx : coord H i - coord H (i-1-j) = dist (H i) r j := by
    rw [coord, coord, dist, hr, Nat.cast_sub (by omega : j ≤ i-1),
      Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
    ring
  rw [factor, hx, rightFactor]

theorem coeff_split (x : Profile) (i L : ℕ) :
    coeff x (i+1+L) i =
      (∏ j ∈ range L, factor (x i) (x (i+1+j))) *
      ∏ j ∈ range i, factor (x i) (x j) := by
  rw [coeff, prod_range_add, prod_range_succ, ite_eq_left rfl, mul_one, mul_comm]
  congr 1
  · apply prod_congr rfl
    intro j _
    exact ite_eq_right (by omega)
  · apply prod_congr rfl
    intro j hj
    exact ite_eq_right (mem_range.mp hj).ne

theorem local_mark (d : ℝ) (H : Columns) {i n L : ℕ} {l r : Profile}
    (hn : n = i+1+L) (hl : ∀ j < L, l j = H (i+j+1))
    (hr : ∀ j < i, r j = H (i-1-j)) :
    weights d (coord H) n i = mark d (H i) L i l r := by
  subst n
  have he : coeff (coord H) (i+1+L) i =
      (∏ j ∈ range L, leftFactor (H i) l j) * ∏ j ∈ range i, rightFactor (H i) r j := by
    rw [coeff_split, ← prod_reverse (fun j => factor (coord H i) (coord H j)) i]
    congr 1
    · exact prod_congr rfl fun j hj => factor_left H i j (hl j (mem_range.mp hj))
    · exact prod_congr rfl fun j hj =>
        factor_right H i j (mem_range.mp hj) (hr j (mem_range.mp hj))
  rw [weights, he, coord, mark]
  push_cast
  rw [show d + ((i:ℝ)+1+L) - 1 - ((H i:ℝ)+i) = d-H i+L by ring, mul_assoc]

end Weyl

namespace History
open Weyl
variable {d m : ℕ} (P : History d m)

def shape (a t : ℕ) : Columns
  | 0 => t
  | 1 => a
  | r+2 => P.h r

theorem ordered {a t : ℕ} (ha : a ≤ m) (ht : t ≤ a) :
    ∀ i j, i < j → j < P.n+2 → P.shape a t i ≤ P.shape a t j := by
  intro i j hij hj
  match i, j with
  | 0, 0 => omega
  | 0, 1 => exact ht
  | 0, s+2 => exact show t ≤ P.h s by have := P.high s (by omega); omega
  | 1, 0 => omega
  | 1, 1 => omega
  | 1, s+2 => exact show a ≤ P.h s by have := P.high s (by omega); omega
  | r+2, 0 => omega
  | r+2, 1 => omega
  | r+2, s+2 =>
    exact show P.h r ≤ P.h s by have := P.spaced r s (by omega) (by omega); omega

theorem old_weight {r : ℕ} (hr : r < P.n) (a t : ℕ) :
    weights d (coord (P.shape a t)) (P.n+2) (r+2) = P.old a t r := by
  unfold old
  refine local_mark d (P.shape a t) (i := r+2) (by omega) ?_ ?_
  · intro j _
    rw [show r+2+j+1 = (r+j+1)+2 by omega]
    rfl
  · intro j hj
    rcases lt_trichotomy j r with h|h|h
    · rw [younger, ite_eq_left h, show r+2-1-j = (r-1-j)+2 by omega]
      rfl
    · subst j
      rw [show r+2-1-r = 1 by omega]
      simp [younger, shape]
    · obtain rfl : j = r+1 := by omega
      rw [show r+2-1-(r+1) = 0 by omega]
      simp [younger, shape]

theorem fresh_weight (t : ℕ) :
    weights d (coord (P.shape m t)) (P.n+2) 1 = P.fresh t := by
  unfold fresh
  refine local_mark d (P.shape m t) (i := 1) (by omega) ?_ ?_
  · intro j _
    rw [show 1+j+1 = j+2 by omega]
    rfl
  · intro j hj
    obtain rfl : j = 0 := by omega
    rfl

theorem absent (a : ℕ) :
    weights d (coord (P.shape a a)) (P.n+2) 0 = 0 := by
  have hc : coeff (coord (P.shape a a)) (P.n+2) 0 = 0 := by
    unfold coeff
    apply prod_eq_zero (mem_range.mpr (show 1 < P.n+2 by omega))
    simp [factor, coord, shape]
  rw [weights, hc, mul_zero]

/-- All frozen marks at the final parent have their prescribed local
weights. The only remaining legal mark has precisely the available share. -/
theorem terminal_mark (hd : 0 < d) :
    weights d (coord (P.shape 0 0)) (P.n+2) 1 = P.available 0 0 := by
  have h := normalization (d := d) (by positivity)
    (coord_incr (P.ordered (Nat.zero_le _) le_rfl)) (by omega) (by simp [coord,shape])
  have he : ∑ r ∈ range P.n, weights d (coord (P.shape 0 0)) (P.n+2) (r+2) =
      ∑ r ∈ range P.n, P.old 0 0 r :=
    sum_congr rfl fun r hr => P.old_weight (mem_range.mp hr) 0 0
  rw [sum_range_succ', sum_range_succ', P.absent] at h
  unfold available active
  rw [← he]
  linarith

end History
end Transpose.Freeze
