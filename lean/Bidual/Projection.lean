module

public import Bidual.Complete

@[expose] public section

/-! Row insertions and coordinate projections. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Test

def oneRow (i : ℕ) (v : Row) : MatrixRows := fun j => if j = i then v else 0

lemma load_one (t : Test) (i k : ℕ) (v : Row) : t.load (oneRow i v) k =
    if i ∈ t.rows k then |entry i k (t.dir i) v| else 0 := by
  unfold load
  by_cases hi : i ∈ t.rows k
  · rw [ite_eq_left hi,Finset.sum_eq_single_of_mem i hi]
    · simp [oneRow]
    · intro j _ hj
      simp [oneRow,hj]
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [oneRow,hji]

lemma size_one_le (t : Test) {i : ℕ} {v : Row} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k u, |entry i k u v| ≤ B) : t.size (oneRow i v) ≤ B := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨hB,?_⟩
  unfold energy
  by_cases hmem : ∃ k ∈ t.cols, i ∈ t.rows k
  · obtain ⟨k,hk,hik⟩ := hmem
    rw [Finset.sum_eq_single_of_mem k hk,load_one,ite_eq_left hik]
    · exact pow_le_pow_left₀ (abs_nonneg _) (h k _) 2
    · intro l _ hl
      have hli : i ∉ t.rows l := fun h' => hl (t.once h' hik)
      rw [load_one,ite_eq_right hli]
      norm_num
  · rw [Finset.sum_eq_zero (fun k hk => by
      rw [load_one,ite_eq_right (show i ∉ t.rows k from fun hi => hmem ⟨k,hk,hi⟩)]
      norm_num)]
    exact sq_nonneg _

end Test

namespace Grid

def putAt (i : ℕ) (v : Row) : Grid :=
  make (Test.oneRow i v) ((2:ℝ)^i * ‖v‖) fun t =>
    t.size_one_le (by positivity) fun k u => entry_le i k u v

lemma putAt_le (i : ℕ) (v : Row) : ‖putAt i v‖ ≤ (2:ℝ)^i * ‖v‖ :=
  (putAt i v).norm_le fun t => t.size_one_le (by positivity) fun k u => entry_le i k u v

@[simp] lemma putAt_data (i : ℕ) (v : Row) (j : ℕ) :
    (putAt i v).data j = if j = i then v else 0 := rfl

def put (i : ℕ) : Row →L[ℝ] Grid :=
  LinearMap.mkContinuous
    ({ toFun := putAt i
       map_add' := fun x y => by
         apply ext
         intro j
         by_cases h : j = i <;> simp [h]
       map_smul' := fun c x => by
         apply ext
         intro j
         by_cases h : j = i <;> simp [h] } : Row →ₗ[ℝ] Grid)
    ((2:ℝ)^i) (putAt_le i)

@[simp] lemma put_data (i : ℕ) (v : Row) (j : ℕ) :
    (put i v).data j = if j = i then v else 0 := rfl

lemma put_bound {v : Row} (i : ℕ) (hv : ‖v‖ ≤ 1) (hz : ∀ u : Free, u.read v = 0) :
    ‖put i v‖ ≤ 1 := by
  apply norm_le
  intro t
  refine t.size_one_le (i := i) (v := v) zero_le_one fun k u => ?_
  rcases lt_trichotomy i k with h | h | h
  · rw [entry_lt h]
    exact (Row.coord v _).trans hv
  · subst k
    simp [entry_diag,hz]
  · simp [entry_gt h]

open scoped Classical

def piece (s : Set ℕ) (x : Grid) : MatrixRows := fun i => if i ∈ s then x.data i else 0

lemma piece_bound (s : Set ℕ) (x : Grid) (t : Test) : t.size (piece s x) ≤ ‖x‖ := by
  refine le_trans (Real.sqrt_le_sqrt (show t.energy (piece s x) ≤ t.energy x.data from ?_))
    (x.test_le t)
  unfold Test.energy
  refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (t.load_nonneg _ _) ?_ 2
  unfold Test.load
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : i ∈ s
  · simp [piece,h]
  · simp [piece,h,abs_nonneg]

def keepAt (s : Set ℕ) (x : Grid) : Grid := make (piece s x) ‖x‖ (piece_bound s x)

@[simp] lemma keepAt_data (s : Set ℕ) (x : Grid) (i : ℕ) :
    (keepAt s x).data i = if i ∈ s then x.data i else 0 := rfl

def keep (s : Set ℕ) : Grid →L[ℝ] Grid :=
  LinearMap.mkContinuous
    ({ toFun := keepAt s
       map_add' := fun x y => by
         apply ext
         intro i
         by_cases h : i ∈ s <;> simp [h]
       map_smul' := fun c x => by
         apply ext
         intro i
         by_cases h : i ∈ s <;> simp [h] } : Grid →ₗ[ℝ] Grid)
    1 fun x => by
      rw [one_mul]
      exact (keepAt s x).norm_le (piece_bound s x)

@[simp] lemma keep_data (s : Set ℕ) (x : Grid) (i : ℕ) :
    (keep s x).data i = if i ∈ s then x.data i else 0 := rfl

lemma keep_le (s : Set ℕ) (x : Grid) : ‖keep s x‖ ≤ ‖x‖ :=
  (keep s x).norm_le (piece_bound s x)

abbrev front (m : ℕ) := keep {i | i < m}
abbrev back (m : ℕ) := keep {i | m ≤ i}

lemma front_val (m : ℕ) (x : Grid) (i : ℕ) :
    (front m x).data i = if i < m then x.data i else 0 := by simp [front]

lemma back_val (m : ℕ) (x : Grid) (i : ℕ) :
    (back m x).data i = if m ≤ i then x.data i else 0 := by simp [back]

lemma split (m : ℕ) (x : Grid) : front m x + back m x = x := by
  apply ext
  intro i
  rw [data_add,Pi.add_apply,front_val,back_val]
  rcases lt_or_ge i m with h | h
  · rw [ite_eq_left h,ite_eq_right h.not_ge,add_zero]
  · rw [ite_eq_left h,ite_eq_right h.not_gt,zero_add]

lemma front_succ (m : ℕ) (x : Grid) :
    front (m+1) x = front m x + put m (row m x) := by
  apply ext
  intro i
  rw [data_add, Pi.add_apply, front_val,front_val,put_data,row_val]
  rcases lt_trichotomy i m with h | h | h
  · rw [ite_eq_left (by omega : i < m+1),ite_eq_left h,ite_eq_right h.ne,add_zero]
  · subst i
    simp
  · rw [ite_eq_right (by omega : ¬ i < m+1),ite_eq_right h.not_gt,ite_eq_right h.ne',zero_add]

lemma back_back {m l : ℕ} (h : m ≤ l) (x : Grid) : back m (back l x) = back l x := by
  apply ext
  intro i
  rw [back_val,back_val]
  by_cases hi : l ≤ i
  · rw [ite_eq_left (h.trans hi)]
  · rw [ite_eq_right hi,ite_self]

end Grid
end Diestel
