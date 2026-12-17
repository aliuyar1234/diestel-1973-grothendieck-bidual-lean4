module

public import Bidual.Variation

@[expose] public section

/-!
Each row has ordinary readings strictly to the right of its index, plus a
weighted limiting reading at its index. A test assigns any finite set of
rows to each of finitely many columns, with no row used twice. Column
loads are measured together in Euclidean norm.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel


abbrev MatrixRows := ℕ → Row

def entry (i k : ℕ) (u : Free) : D Row :=
  if i < k then Row.ev (k-(i+1)) else if i = k then (2:ℝ)^i • u.read else 0

lemma entry_lt {i k : ℕ} (h : i < k) (u : Free) (x : Row) :
    entry i k u x = x (k-(i+1)) := by simp [entry,h]

lemma entry_diag (i : ℕ) (u : Free) (x : Row) :
    entry i i u x = (2:ℝ)^i * u.read x := by simp [entry]

lemma entry_gt {i k : ℕ} (h : k < i) (u : Free) (x : Row) :
    entry i k u x = 0 := by simp [entry,h.ne',h.not_gt]

lemma entry_le (i k : ℕ) (u : Free) (x : Row) :
    |entry i k u x| ≤ (2:ℝ)^i * ‖x‖ := by
  rcases lt_trichotomy i k with h | h | h
  · rw [entry_lt h]
    exact (Row.coord x _).trans (le_mul_of_one_le_left (norm_nonneg _)
      (one_le_pow₀ (by norm_num)))
  · subst k
    rw [entry_diag,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^i)]
    exact mul_le_mul_of_nonneg_left ((abs_apply _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) u.norm_read)) (by positivity)
  · rw [entry_gt h,abs_zero]
    positivity

structure Test where
  cols : Finset ℕ
  rows : ℕ → Finset ℕ
  once : ∀ {i k l : ℕ}, i ∈ rows k → i ∈ rows l → k = l
  dir : ℕ → Free

namespace Test

def atColumn (k : ℕ) (s : Finset ℕ) (u : Free) : Test where
  cols := {k}
  rows l := if l = k then s else ∅
  once := by
    intro i a b ha hb
    by_cases h : a = k
    · by_cases h' : b = k
      · exact h.trans h'.symm
      · simp [h'] at hb
    · simp [h] at ha
  dir _ := u

instance : Inhabited Test := ⟨atColumn 0 ∅ default⟩

def load (t : Test) (x : MatrixRows) (k : ℕ) : ℝ :=
  ∑ i ∈ t.rows k, |entry i k (t.dir i) (x i)|

def energy (t : Test) (x : MatrixRows) : ℝ := ∑ k ∈ t.cols, (t.load x k)^2

def size (t : Test) (x : MatrixRows) : ℝ := Real.sqrt (t.energy x)

variable (t : Test) (x y : MatrixRows) (k : ℕ)

lemma load_nonneg : 0 ≤ t.load x k := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma energy_nonneg : 0 ≤ t.energy x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma size_nonneg : 0 ≤ t.size x := Real.sqrt_nonneg _

lemma size_sq : (t.size x)^2 = t.energy x := Real.sq_sqrt (t.energy_nonneg x)

@[simp] lemma size_atColumn (s : Finset ℕ) (u : Free) :
    (atColumn k s u).size x = ∑ i ∈ s, |entry i k u (x i)| := by
  simp only [size,energy,atColumn,Finset.sum_singleton,load,↓reduceIte]
  exact Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)

@[simp] lemma size_zero : t.size 0 = 0 := by simp [size,energy,load]

lemma load_le (hk : k ∈ t.cols) : t.load x k ≤ t.size x := by
  rw [size,Real.le_sqrt (t.load_nonneg ..) (t.energy_nonneg x)]
  exact Finset.single_le_sum (f := fun j => t.load x j ^ 2) (fun _ _ => sq_nonneg _) hk

lemma load_add : t.load (x+y) k ≤ t.load x k + t.load y k := by
  unfold load
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Pi.add_apply, map_add]; exact abs_add_le ..

lemma energy_add :
    t.energy (x+y) ≤ t.energy x + t.energy y +
      2 * ∑ k ∈ t.cols, t.load x k * t.load y k := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := pow_le_pow_left₀ (t.load_nonneg (x+y) j) (t.load_add x y j) 2
  linarith

lemma size_add : t.size (x+y) ≤ t.size x + t.size y := by
  have hc : (∑ j ∈ t.cols, t.load x j * t.load y j) ≤ t.size x * t.size y := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun j _ => mul_nonneg (t.load_nonneg x j)
      (t.load_nonneg y j)) (mul_nonneg (t.size_nonneg x) (t.size_nonneg y))).mp
    rw [mul_pow,size_sq,size_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  apply (sq_le_sq₀ (t.size_nonneg _) (add_nonneg (t.size_nonneg _) (t.size_nonneg _))).mp
  rw [size_sq,add_sq,size_sq,size_sq]
  linarith [t.energy_add x y]

lemma size_smul (c : ℝ) : t.size (c • x) = |c| * t.size x := by
  have he (j : ℕ) : t.load (c • x) j = |c| * t.load x j := by
    simp only [load, Pi.smul_apply, map_smul, smul_eq_mul, abs_mul, Finset.mul_sum]
  apply (sq_eq_sq₀ (t.size_nonneg _) (mul_nonneg (abs_nonneg _) (t.size_nonneg _))).mp
  simp only [size_sq, mul_pow, energy, he, Finset.mul_sum]

lemma size_tendsto {a : ℕ → MatrixRows} {b : MatrixRows}
    (h : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i))) :
    Tendsto (fun n => t.size (a n)) atTop (𝓝 (t.size b)) := by
  apply Filter.Tendsto.sqrt
  unfold energy
  refine tendsto_finsetSum _ fun j _ => Filter.Tendsto.pow ?_ 2
  unfold load
  refine tendsto_finsetSum _ fun i _ => ?_
  exact ((entry i j (t.dir i)).continuous.continuousAt.tendsto.comp (h i)).abs

end Test
end Diestel
