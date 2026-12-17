module

public import Bidual.Columns

@[expose] public section

/-!
Constant initial segments of one row have norm one or zero. In the bidual
their weak-star limit has every ordinary entry of that row equal to one.
The prefix functionals converge pointwise, but a fourth-dual functional
distinguishes all of them from their limit.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Grid

def segment (m : ℕ) : Row :=
  Row.make (fun j => if j < m then 1 else 0) 1 fun j => by split <;> norm_num

lemma segment_val (m j : ℕ) : segment m j = if j < m then 1 else 0 := rfl

lemma segment_le (m : ℕ) : ‖segment m‖ ≤ 1 := by
  apply Row.bound
  intro j
  rw [segment_val]
  split <;> norm_num

lemma segment_zero (m : ℕ) (u : Free) : u.read (segment m) = 0 := by
  apply u.read_of_tendsto
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [segment_val,ite_eq_right hj.not_gt]

lemma segment_test_le (i m : ℕ) : ‖Free.evalAt (put i (segment m))‖ ≤ 1 :=
  (Free.evalAt_le _).trans (put_bound i (segment_le _) (segment_zero _))

def liftRow (i : ℕ) : D (D Grid) :=
  U.weakLim (fun m => Free.evalAt (put i (segment m))) 1 (segment_test_le i)

lemma lift_le (i : ℕ) : ‖liftRow i‖ ≤ 1 :=
  U.norm_weakLim _ _ _ zero_le_one

lemma lift_limit (i : ℕ) (f : D Grid) :
    Tendsto (fun m => f (put i (segment m))) U.filt (𝓝 (liftRow i f)) :=
  U.tendsto_weakLim _ _ (segment_test_le i) f

lemma cell_lift (i j k : ℕ) (h : j < k) :
    liftRow i (cell j k) = if j = i then 1 else 0 := by
  apply tendsto_nhds_unique (lift_limit i (cell j k))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop k).filter_mono U.2] with m hm
  rw [cell_val,put_data,entry_lt h]
  by_cases hji : j = i
  · rw [ite_eq_left hji,ite_eq_left hji,segment_val,ite_eq_left (by omega : k-(j+1) < m)]
  · rw [ite_eq_right hji,ite_eq_right hji,Row.zero_val]

lemma signal_lift (j i : ℕ) : signal j (liftRow i) = if j = i then 1 else 0 := by
  apply tendsto_nhds_unique (read_signal j (liftRow i))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop j).filter_mono U.2] with k hk
  exact (cell_lift i j k hk).symm

lemma prefix_lift (n i : ℕ) : prefixTest n (liftRow i) = if i < n then 1 else 0 := by
  simp [prefixTest,sum_apply,signal_lift]

lemma all_lift (i : ℕ) : allTest (liftRow i) = 1 := by
  apply tendsto_nhds_unique (prefix_converges (liftRow i))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  rw [prefix_lift,ite_eq_left hn]

lemma lift_test_le (i : ℕ) : ‖Free.evalAt (liftRow i)‖ ≤ 1 :=
  (Free.evalAt_le _).trans (lift_le _)

def detector : D (D (D (D Grid))) :=
  U.weakLim (fun i => Free.evalAt (liftRow i)) 1 lift_test_le

lemma detector_limit (f : D (D (D Grid))) :
    Tendsto (fun i => f (liftRow i)) U.filt (𝓝 (detector f)) :=
  U.tendsto_weakLim _ _ lift_test_le f

lemma detector_prefix (n : ℕ) : detector (prefixTest n) = 0 := by
  apply tendsto_nhds_unique (detector_limit (prefixTest n))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_ge_atTop n).filter_mono U.2] with i hi
  rw [prefix_lift,ite_eq_right hi.not_gt]

lemma detector_all : detector allTest = 1 := by
  apply tendsto_nhds_unique (detector_limit allTest)
  simpa only [all_lift] using (tendsto_const_nhds (x := (1:ℝ)) (f := U.filt))

theorem not_groth_bidual : ¬ Groth (D (D Grid)) := by
  intro h
  have ht := h prefixTest allTest prefix_converges detector
  simp only [detector_prefix,detector_all] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

end Grid
end Diestel
