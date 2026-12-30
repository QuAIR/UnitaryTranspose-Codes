module

public import Transpose.Freeze.Weight
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-! The finite hook-content product in reversed column order. The mixed
mark law and the normalization follow from the product by exact algebra.
This file does not identify a representation space with that product. -/
noncomputable section
open Finset
namespace Transpose.Freeze.Weyl

def bump (H : Columns) (i : ℕ) : Columns :=
  fun j => if j = i then H j + 1 else H j

def raise (x : Profile) (i : ℕ) : Profile :=
  fun j => if j = i then x j + 1 else x j

theorem coord_bump (H : Columns) (i : ℕ) : coord (bump H i) = raise (coord H) i := by
  funext j
  by_cases e : j = i
  · simp [coord, bump, raise, e]
    ring
  · simp [coord, bump, raise, e]

def row (x : Profile) (i : ℕ) := ∏ j ∈ range i, (x i - x j)

def vandermonde (x : Profile) (n : ℕ) := ∏ i ∈ range n, row x i

theorem row_unchanged (x : Profile) {i k : ℕ} (hk : k < i) :
    row (raise x i) k = row x k := by
  apply prod_congr rfl
  intro j hj
  have h := (mem_range.mp hj).trans hk
  simp [raise, hk.ne, h.ne]

theorem row_increase {x : Profile} {i n : ℕ} (hx : incr x n) (hi : i < n) :
    row (raise x i) i = row x i * ∏ j ∈ range i, factor (x i) (x j) := by
  unfold row
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have h := mem_range.mp hj
  have h' := sub_pos.mpr (hx j i h hi)
  simp only [raise, ite_true, ite_eq_right h.ne, factor]
  rw [mul_div_cancel₀ _ h'.ne']
  ring

theorem row_decrease {x : Profile} {i k n : ℕ} (hx : incr x n) (hi : i < k) (hk : k < n) :
    row (raise x i) k = row x k * factor (x i) (x k) := by
  have e (j : ℕ) (_ : j ∈ range k) :
      raise x i k - raise x i j =
        (x k - x j) * (if j = i then factor (x i) (x k) else 1) := by
    by_cases h : j = i
    · subst j
      have hne := sub_ne_zero.mpr (hx i k hi hk).ne
      simp only [raise, ite_true, ite_eq_right hi.ne', factor]
      field_simp
      ring
    · simp [raise, hi.ne', h]
  unfold row
  rw [prod_congr rfl e, prod_mul_distrib]
  simp [hi]

theorem vander_bump {x : Profile} {i n : ℕ} (hx : incr x n) (hi : i < n) :
    vandermonde (raise x i) n = vandermonde x n * coeff x n i := by
  obtain ⟨L, rfl⟩ : ∃ L, n = i + 1 + L := ⟨n - (i+1), by omega⟩
  have h0 : ∏ k ∈ range i, row (raise x i) k = ∏ k ∈ range i, row x k :=
    prod_congr rfl fun _ hk => row_unchanged x (mem_range.mp hk)
  have h1 : (∏ j ∈ range L, row (raise x i) (i+1+j)) =
      (∏ j ∈ range L, row x (i+1+j)) *
      ∏ j ∈ range L, factor (x i) (x (i+1+j)) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    have := mem_range.mp hj
    exact row_decrease hx (by omega) (by omega)
  unfold vandermonde
  rw [prod_range_add, prod_range_add (row x), prod_range_succ,
    prod_range_succ (row x), h0, row_increase hx hi, h1, coeff_split]
  ring

def factorialTerm (d n : ℕ) (H : Columns) (i : ℕ) : ℝ :=
  (Nat.factorial (d+n-1-i) : ℝ) /
    ((Nat.factorial (d+n-1-i-H i) : ℝ) * Nat.factorial (H i+i))

def dimension (d n : ℕ) (H : Columns) : ℝ :=
  (∏ i ∈ range n, factorialTerm d n H i) * vandermonde (coord H) n

theorem factorialStep {D h : ℕ} (i : ℕ) (hh : h < D) :
    (Nat.factorial D : ℝ) /
      ((Nat.factorial (D-(h+1)) : ℝ) * Nat.factorial (h+1+i)) =
    (Nat.factorial D : ℝ) /
      ((Nat.factorial (D-h) : ℝ) * Nat.factorial (h+i)) * (((D:ℝ)-h)/(h+i+1)) := by
  have he : (Nat.factorial (D-h) : ℝ) =
      ((D:ℝ)-h) * Nat.factorial (D-(h+1)) := by
    have e := Nat.factorial_succ (D - (h+1))
    rw [show D - (h+1) + 1 = D-h by omega] at e
    rw [e, Nat.cast_mul, Nat.cast_sub hh.le]
  have hp : (0:ℝ) < D-h := sub_pos.mpr (by exact_mod_cast hh)
  rw [he, show h+1+i = h+i+1 by omega, Nat.factorial_succ]
  push_cast
  field_simp

theorem factorialProduct {d n i : ℕ} {H : Columns} (hi : i < n) (hh : H i < d) :
    (∏ j ∈ range n, factorialTerm d n (bump H i) j) =
    (∏ j ∈ range n, factorialTerm d n H j) *
      (((d:ℝ)+n-1-coord H i)/(coord H i+1)) := by
  let z := ((d:ℝ)+n-1-coord H i)/(coord H i+1)
  have h (j : ℕ) (_ : j ∈ range n) :
      factorialTerm d n (bump H i) j = factorialTerm d n H j *
        (if j = i then z else 1) := by
    by_cases he : j = i
    · subst j
      simp only [factorialTerm, bump, ite_true]
      rw [factorialStep i (by omega)]
      have h₀ : i ≤ d+n-1 := by omega
      have h₁ : 1 ≤ d+n := by omega
      unfold z coord
      rw [Nat.cast_sub h₀, Nat.cast_sub h₁, Nat.cast_add, Nat.cast_one]
      ring
    · simp [factorialTerm, bump, he]
  rw [prod_congr rfl h, prod_mul_distrib]
  simp [hi, z]

theorem dimension_pos (d : ℕ) {H : Columns} {n : ℕ} (hx : incr (coord H) n) :
    0 < dimension d n H := by
  apply mul_pos
  · apply prod_pos
    intro i _
    unfold factorialTerm
    positivity
  · apply prod_pos
    intro i hi
    apply prod_pos
    intro j hj
    exact sub_pos.mpr (hx j i (mem_range.mp hj) (mem_range.mp hi))

/-- The mark probability formula, including zero for a nonaddable
column that would collide with its older neighbor. -/
theorem weight_ratio {d n i : ℕ} {H : Columns} (hx : incr (coord H) n)
    (hi : i < n) (hh : H i < d) :
    weights d (coord H) n i = dimension d n (bump H i) / (d * dimension d n H) := by
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he : 0 < coord H i + 1 := by unfold coord; positivity
  apply (eq_div_iff (mul_pos hd (dimension_pos d hx)).ne').mpr
  unfold dimension
  rw [coord_bump, vander_bump hx hi, factorialProduct hi hh]
  unfold weights
  field_simp

end Transpose.Freeze.Weyl
