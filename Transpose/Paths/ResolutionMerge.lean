module

public import Transpose.Cells.Resolution

@[expose] public section

/-! Summing equal histories gives projections that commute with all
row-pair Gram matrices. Distinct names are separated by the rational
branch law. -/
noncomputable section
set_option autoImplicit false
namespace Transpose.Paths.Resolution
open Matrix Finset Cells Eval Filter
open scoped Classical
variable {d q : ℕ} {T : Theory d} (D : Resolution T q)

def names : Finset Columns := univ.image (fun i => (D.part i).h)
def fiber (h : Columns) := univ.filter fun i => (D.part i).h = h
def aggregate (h : Columns) : Sq T.ι := ∑ i ∈ D.fiber h, (D.part i).P

@[simp] theorem mem_fiber {i : D.J} {h : Columns} : i ∈ D.fiber h ↔ (D.part i).h = h :=
  by simp [fiber]

theorem member (h : ↥D.names) : ∃ i, (D.part i).h = h.val := by
  simpa [names] using h.property

theorem named_level (h : ↥D.names) : Level d q h := by
  obtain ⟨i,hi⟩ := D.member h
  rw [← hi]
  exact D.level i

theorem restrict (i : D.J) (h : Columns) :
    (D.part i).P * D.aggregate h = if (D.part i).h = h then (D.part i).P else 0 := by
  rw [aggregate,Matrix.mul_sum]
  split
  next he =>
    rw [sum_eq_single_of_mem i (D.mem_fiber.mpr he) (fun j _ hn => D.orth i j hn.symm),
      (D.part i).proj.idempotent]
  next he =>
    exact sum_eq_zero fun j hj => D.orth i j (by rintro rfl; exact he (D.mem_fiber.mp hj))

theorem aggregate_proj (h : Columns) : Proj (D.aggregate h) where
  adj := by
    rw [aggregate,Matrix.conjTranspose_sum]
    exact sum_congr rfl fun i _ => (D.part i).proj.adj
  idempotent := by
    conv_lhs => lhs; rw [aggregate]
    rw [Matrix.sum_mul]
    exact sum_congr rfl fun i hi => by rw [D.restrict,ite_eq_left (D.mem_fiber.mp hi)]

theorem aggregate_orth {h g : Columns} (he : h ≠ g) : D.aggregate h * D.aggregate g = 0 := by
  conv_lhs => lhs; rw [aggregate]
  rw [Matrix.sum_mul]
  exact sum_eq_zero fun i hi => by rw [D.restrict, D.mem_fiber.mp hi,ite_eq_right he]

theorem aggregate_nz (h : ↥D.names) : D.aggregate h ≠ 0 := by
  obtain ⟨i,hi⟩ := D.member h
  intro he
  have hm := D.restrict i h
  rw [he,Matrix.mul_zero,ite_eq_left hi] at hm
  exact (D.part i).nz hm.symm

theorem aggregate_inv (h : Columns) : T.Sym (D.aggregate h) := by
  intro U hu
  rw [aggregate,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun i _ => (D.part i).inv U hu

theorem aggregate_law {h : Columns} {w : ℕ} (hw : h w = 0) :
    Law T.sp (D.aggregate h) (branch d h w) := by
  have hs : ∀ᶠ z in cofinite, ∀ i ∈ D.fiber h,
      (D.part i).P * flux T.sp z = branch d h w z • (D.part i).P := by
    rw [eventually_all_finset]
    intro i hi
    have he := D.mem_fiber.mp hi
    rw [← he]
    exact (D.part i).law (by rwa [he])
  unfold Law
  filter_upwards [hs] with z hz
  rw [aggregate,Matrix.sum_mul,Finset.smul_sum]
  exact sum_congr rfl hz

theorem aggregate_comm (h : Columns) : Centered T (D.aggregate h) := by
  intro X hx
  exact sector_commutes _ (fun i => (D.part i).P) (fun i => (D.part i).h)
    D.total (fun i _ => (D.part i).v) (fun i _ => (D.part i).proj)
    (fun i _ => ⟨_,(D.level i).width,(D.part i).law (D.level i).width⟩) (T.natural hx) h

theorem fiber_sum {α : Type} [AddCommMonoid α] (f : D.J → α) :
    ∑ h : ↥D.names, ∑ i ∈ D.fiber h, f i = ∑ i, f i := by
  rw [← sum_subtype D.names (fun _ => Iff.rfl) (fun h => ∑ i ∈ D.fiber h, f i)]
  exact sum_fiberwise_of_maps_to (g := fun i => (D.part i).h) (fun i hi =>
    mem_image_of_mem (fun j => (D.part j).h) hi) f

def combined (h : ↥D.names) : Sector T where
  dim := (D.part (D.member h).choose).dim
  h := h
  v := (D.named_level h).toValid
  P := D.aggregate h
  proj := D.aggregate_proj h
  nz := D.aggregate_nz h
  inv := D.aggregate_inv h
  law := D.aggregate_law

def merge : Resolution T q where
  J := ↥D.names
  part := D.combined
  level := D.named_level
  total := (D.fiber_sum (fun i => (D.part i).P)).trans D.total
  orth := fun _ _ hn => D.aggregate_orth (fun he => hn (Subtype.ext he))

theorem merge_central : D.merge.central := fun _ => D.aggregate_comm _

end Transpose.Paths.Resolution
