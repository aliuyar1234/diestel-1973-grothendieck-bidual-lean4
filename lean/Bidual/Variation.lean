module

public import Bidual.Base

@[expose] public section

/-! Positive majorants on bounded sequences, obtained from nearly norming vectors. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Row

@[simp] lemma add_val (x y : Row) (i : ℕ) : (x+y) i = x i + y i := rfl
@[simp] lemma sub_val (x y : Row) (i : ℕ) : (x-y) i = x i - y i := rfl
@[simp] lemma neg_val (x : Row) (i : ℕ) : (-x) i = -x i := rfl
@[simp] lemma zero_val (i : ℕ) : (0 : Row) i = 0 := rfl
@[simp] lemma smul_val (c : ℝ) (x : Row) (i : ℕ) : (c • x) i = c * x i := rfl
@[simp] lemma one_val (i : ℕ) : (1 : Row) i = 1 := rfl
@[simp] lemma mul_val (x y : Row) (i : ℕ) : (x*y) i = x i * y i := rfl

def twist (f : D Row) (a : Row) : D Row :=
  LinearMap.mkContinuous
    { toFun := fun x => f (a*x)
      map_add' := fun x y => by simp only [mul_add,map_add]
      map_smul' := fun c x => by simp only [mul_smul_comm,map_smul,RingHom.id_apply] }
    (‖f‖ * ‖a‖) fun x => by
      change ‖f (a*x)‖ ≤ _
      rw [mul_assoc]
      exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le a x) (norm_nonneg f))

lemma twist_le (f : D Row) {a : Row} (ha : ‖a‖ ≤ 1) : ‖twist f a‖ ≤ ‖f‖ := by
  apply (twist f a).opNorm_le_bound (norm_nonneg f)
  intro x
  exact (f.le_opNorm (a*x)).trans (mul_le_mul_of_nonneg_left
    ((norm_mul_le a x).trans (mul_le_of_le_one_left (norm_nonneg x) ha)) (norm_nonneg f))

def Positive (μ : D Row) : Prop := ∀ y : Row, (∀ i, 0 ≤ y i) → 0 ≤ μ y

lemma Positive.mono {μ : D Row} (h : Positive μ) {x y : Row} (hxy : ∀ i, x i ≤ y i) :
    μ x ≤ μ y := by
  have ht := h (y-x) (fun i => sub_nonneg.mpr (hxy i))
  rwa [map_sub,sub_nonneg] at ht

lemma Positive.sq {μ : D Row} (h : Positive μ) (x : Row) : 0 ≤ μ (x*x) :=
  h _ fun i => mul_self_nonneg (x i)

def Dominates (f μ : D Row) : Prop :=
  ∀ x y : Row, (∀ i, |x i| ≤ y i) → |f x| ≤ μ y

lemma Dominates.positive {f μ : D Row} (h : Dominates f μ) : Positive μ := by
  intro y hy
  simpa using h 0 y (by simpa using hy)

lemma twist_estimate (f : D Row) {a : Row} (ha : ‖a‖ ≤ 1)
    (x y : Row) (hxy : ∀ i, |x i| ≤ y i) :
    f x ≤ twist f a y + ‖y‖ * (‖f‖ - f a) := by
  have hn : ‖x + (‖y‖ • a - a*y)‖ ≤ ‖y‖ := by
    refine bound fun i => ?_
    have hi := hxy i
    have hu := (le_abs_self (y i)).trans (coord y i)
    simp only [add_val, sub_val, smul_val, mul_val]
    refine (abs_add_le ..).trans ?_
    rw [mul_comm (a i), ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu)]
    have hb := mul_le_of_le_one_right (sub_nonneg.mpr hu) ((coord a i).trans ha)
    linarith
  have hv := (le_abs_self _).trans ((abs_apply f _).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg f)))
  rw [map_add, map_sub, map_smul, smul_eq_mul] at hv
  change f x ≤ f (a*y) + ‖y‖ * (‖f‖ - f a)
  linarith

lemma majorant (f : D Row) : ∃ μ : D Row, ‖μ‖ ≤ ‖f‖ ∧ Dominates f μ := by
  choose a ha hfa using fun n : ℕ =>
    pos_test f (show ‖f‖ - 1 / ((n:ℝ) + 1) < ‖f‖ from sub_lt_self _ (by positivity))
  let u : Free := default
  have hp (n : ℕ) := twist_le f (ha n)
  let μ := u.weakLim (fun n => twist f (a n)) ‖f‖ hp
  have h (x y : Row) (hxy : ∀ i, |x i| ≤ y i) : f x ≤ μ y := by
    have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) u.filt (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mono_left u.2
    have hlim : Tendsto (fun n => twist f (a n) y + ‖y‖ * (1 / ((n:ℝ)+1)))
        u.filt (𝓝 (μ y)) := by
      simpa only [mul_zero,add_zero] using
        (u.tendsto_weakLim (fun n => twist f (a n)) ‖f‖ hp y).add (ht.const_mul ‖y‖)
    refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    exact (twist_estimate f (ha n) x y hxy).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (by linarith [hfa n]) (norm_nonneg y)) _)
  refine ⟨μ,u.norm_weakLim _ _ _ (norm_nonneg f), fun x y hxy => abs_le.mpr ⟨?_,h x y hxy⟩⟩
  have hl := h (-x) y (by simpa using hxy)
  rw [map_neg] at hl
  linarith

end Row
end Diestel
