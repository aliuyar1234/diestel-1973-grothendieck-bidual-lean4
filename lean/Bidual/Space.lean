module

public import Bidual.Tests

@[expose] public section

/-!
The space consists of all arrays whose finite tests are uniformly bounded.
We construct its norm directly, without using a representation theorem.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

def arrays : Submodule ℝ MatrixRows where
  carrier := {x | ∃ C : ℝ, ∀ t : Test, t.size x ≤ C}
  zero_mem' := ⟨0,fun t => (t.size_zero).le⟩
  add_mem' := by
    rintro x y ⟨C,hC⟩ ⟨B,hB⟩
    exact ⟨C+B,fun t => (t.size_add x y).trans (add_le_add (hC t) (hB t))⟩
  smul_mem' := by
    rintro c x ⟨C,hC⟩
    refine ⟨|c| * C,fun t => ?_⟩
    rw [t.size_smul]
    exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg c)

/-- A separate type keeps the array norm independent of any product topology. -/
def Grid := ↥arrays

namespace Grid

instance instGroup : AddCommGroup Grid := inferInstanceAs (AddCommGroup ↥arrays)
instance instModule : Module ℝ Grid := inferInstanceAs (Module ℝ ↥arrays)

def make (x : MatrixRows) (C : ℝ) (h : ∀ t : Test, t.size x ≤ C) : Grid :=
  (⟨x,C,h⟩ : ↥arrays)

def data (x : Grid) : MatrixRows := (show ↥arrays from x).val

@[simp] lemma data_make (x : MatrixRows) (C : ℝ) (h : ∀ t : Test, t.size x ≤ C) :
    (make x C h).data = x := rfl
@[simp] lemma data_zero : data 0 = 0 := rfl
@[simp] lemma data_add (x y : Grid) : data (x+y) = data x + data y := rfl
@[simp] lemma data_sub (x y : Grid) : data (x-y) = data x - data y := rfl
@[simp] lemma data_neg (x : Grid) : data (-x) = -data x := rfl
@[simp] lemma data_smul (c : ℝ) (x : Grid) : data (c • x) = c • data x := rfl

@[ext] lemma ext {x y : Grid} (h : ∀ i, data x i = data y i) : x = y :=
  Subtype.ext (funext h)

def width (x : Grid) := sSup (Set.range fun t : Test => t.size x.data)

lemma size_bound (x : Grid) (t : Test) : t.size x.data ≤ width x := by
  obtain ⟨C,hC⟩ : ∃ C, ∀ t : Test, t.size x.data ≤ C := (show ↥arrays from x).property
  refine le_csSup ⟨C,?_⟩ (Set.mem_range_self t)
  rintro _ ⟨a,rfl⟩
  exact hC a

lemma width_le (x : Grid) {C : ℝ} (h : ∀ t : Test, t.size x.data ≤ C) : width x ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t,rfl⟩
  exact h t

lemma width_smul (x : Grid) (c : ℝ) : width (c • x) ≤ |c| * width x := by
  apply width_le
  intro t
  rw [data_smul,t.size_smul]
  exact mul_le_mul_of_nonneg_left (x.size_bound t) (abs_nonneg c)

lemma slot (x : Grid) (i k : ℕ) (u : Free) :
    |entry i k u (x.data i)| ≤ width x := by
  have h := size_bound x (Test.atColumn k {i} u)
  rwa [Test.size_atColumn, Finset.sum_singleton] at h

lemma norm_row_le_width (x : Grid) (i : ℕ) : ‖x.data i‖ ≤ width x := by
  apply Row.bound
  intro j
  have h := slot x i (j+(i+1)) default
  rwa [entry_lt (by omega : i < j+(i+1)),Nat.add_sub_cancel] at h

def realNorm : AddGroupNorm Grid where
  toFun := width
  map_zero' := by
    refine le_antisymm (width_le 0 (C := 0) fun t => by rw [data_zero, t.size_zero]) ?_
    exact (Test.size_nonneg default (data 0)).trans (size_bound 0 default)
  add_le' := fun x y => width_le (x+y) fun t => by
    rw [data_add]
    exact (t.size_add x.data y.data).trans (add_le_add (x.size_bound t) (y.size_bound t))
  neg' := by
    intro x
    have h (y : Grid) : width (-y) ≤ width y := by simpa using width_smul y (-1)
    exact le_antisymm (h x) (by simpa using h (-x))
  eq_zero_of_map_eq_zero' := by
    intro x hx
    apply ext
    intro i
    change width x = 0 at hx
    rw [data_zero,Pi.zero_apply]
    exact norm_le_zero_iff.mp ((x.norm_row_le_width i).trans hx.le)

instance instNormed : NormedAddCommGroup Grid := realNorm.toNormedAddCommGroup

instance instSpace : NormedSpace ℝ Grid where
  norm_smul_le c x := by rw [Real.norm_eq_abs]; exact width_smul x c

lemma test_le (x : Grid) (t : Test) : t.size x.data ≤ ‖x‖ := x.size_bound t

lemma norm_le (x : Grid) {C : ℝ} (h : ∀ t : Test, t.size x.data ≤ C) : ‖x‖ ≤ C :=
  x.width_le h

lemma energy_le (x : Grid) (t : Test) : t.energy x.data ≤ ‖x‖^2 := by
  rw [← Test.size_sq]
  exact pow_le_pow_left₀ (t.size_nonneg _) (x.test_le t) _

lemma norm_sq_le (x : Grid) {C : ℝ} (h : ∀ t : Test, t.energy x.data ≤ C) : ‖x‖^2 ≤ C := by
  have hC := (Test.energy_nonneg default _).trans (h default)
  apply (Real.le_sqrt (norm_nonneg x) hC).mp
  exact x.norm_le fun t => Real.sqrt_le_sqrt (h t)

lemma row_le (x : Grid) (i : ℕ) : ‖x.data i‖ ≤ ‖x‖ := x.norm_row_le_width i

def row (i : ℕ) : Grid →L[ℝ] Row :=
  LinearMap.mkContinuous
    ({ toFun := fun x : Grid => x.data i
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Grid →ₗ[ℝ] Row) 1 fun x => by
        rw [one_mul]
        exact x.row_le i

@[simp] lemma row_val (i : ℕ) (x : Grid) : row i x = x.data i := rfl

lemma col_bound (x : Grid) (s : Finset ℕ) (k : ℕ) (u : Free) :
    (∑ i ∈ s, |entry i k u (x.data i)|) ≤ ‖x‖ := by
  simpa only [Test.size_atColumn] using x.test_le (Test.atColumn k s u)

end Grid
end Diestel
