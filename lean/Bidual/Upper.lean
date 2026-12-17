module

public import Bidual.Lower

@[expose] public section

/-!
A finite initial group of rows has a small total contribution in far columns
if each weighted diagonal reading is bounded by one. This controls the
interaction term when a new block is added far enough out.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Grid

def Before (x : Grid) (m : ℕ) : Prop := ∀ i ≥ m, x.data i = 0

def After (x : Grid) (m : ℕ) : Prop := ∀ i < m, x.data i = 0

def Capped (x : Grid) : Prop := ∀ i u, |entry i i u (x.data i)| ≤ 1

lemma front_before (x : Grid) (m : ℕ) : Before (front m x) m := by
  intro i hi
  rw [front_val,ite_eq_right hi.not_gt]

lemma back_after (x : Grid) (m : ℕ) : After (back m x) m := by
  intro i hi
  rw [back_val,ite_eq_right hi.not_ge]

lemma unit_capped {x : Grid} (hx : ‖x‖ ≤ 1) : Capped x :=
  fun i u => (x.slot i i u).trans hx

lemma cap_add {x y : Grid} {m : ℕ} (hx : Capped x) (hy : Capped y)
    (hxm : Before x m) (hym : After y m) : Capped (x+y) := by
  intro i u
  rw [data_add,Pi.add_apply]
  rcases lt_or_ge i m with h | h
  · rw [hym i h,add_zero]
    exact hx i u
  · rw [hxm i h,zero_add]
    exact hy i u

lemma eventual_reading {x : Grid} (hc : Capped x) (i : ℕ) :
    ∀ᶠ k in atTop, ∀ u, |entry i k u (x.data i)| ≤ 2*(1/2:ℝ)^i := by
  have hh (u : Free) : |u.read (x.data i)| < 2*(1/2:ℝ)^i := by
    have hu := hc i u
    rw [entry_diag,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^i)] at hu
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact lt_of_le_of_lt hu (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Free.eventually_small hh)
  filter_upwards [eventually_ge_atTop (N+i+1)] with k hk
  intro u
  rw [entry_lt (by omega : i < k)]
  exact (hN _ (by omega)).le

lemma late_bound {x : Grid} {m : ℕ} (hx : Before x m) (hc : Capped x) :
    ∃ N ≥ m, ∀ k ≥ N, ∀ i u, |entry i k u (x.data i)| ≤ 2*(1/2:ℝ)^i := by
  have h : ∀ᶠ k in atTop, ∀ i ∈ Finset.range m,
      ∀ u, |entry i k u (x.data i)| ≤ 2*(1/2:ℝ)^i :=
    (Finset.eventually_all _).mpr fun i _ => eventual_reading hc i
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨max m N,le_max_left ..,fun k hk i u => ?_⟩
  rcases lt_or_ge i m with hi | hi
  · exact hN k ((le_max_right ..).trans hk) i (Finset.mem_range.mpr hi) u
  · rw [hx i hi,map_zero,abs_zero]
    positivity

lemma load_early {y : Grid} {m k : ℕ} (hy : After y m) (hk : k < m) (t : Test) :
    t.load y.data k = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases lt_or_ge i m with hi | hi
  · rw [hy i hi,map_zero,abs_zero]
  · rw [entry_gt (hk.trans_le hi),abs_zero]

lemma weight_sum (s : Finset ℕ) : (∑ i ∈ s, 2*(1/2:ℝ)^i) ≤ 4 := by
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have ht := h.summable.sum_le_tsum s (fun i _ => by positivity)
  rw [h.tsum_eq] at ht
  rw [← Finset.mul_sum]
  linarith

lemma interaction {x y : Grid} {m : ℕ}
    (hx : ∀ k ≥ m, ∀ i u, |entry i k u (x.data i)| ≤ 2*(1/2:ℝ)^i)
    (hy : After y m) (hn : ‖y‖ ≤ 1) (t : Test) :
    ∑ k ∈ t.cols, t.load x.data k * t.load y.data k ≤ 4 := by
  have hd : Set.PairwiseDisjoint (↑t.cols) t.rows := by
    intro k _ l _ hk
    exact Finset.disjoint_left.mpr fun _ h h' => hk (t.once h h')
  have hs := weight_sum (t.cols.biUnion t.rows)
  rw [Finset.sum_biUnion hd] at hs
  refine le_trans (Finset.sum_le_sum ?_) hs
  intro k hk
  rcases lt_or_ge k m with h | h
  · rw [load_early hy h,mul_zero]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · have hb := (t.load_le y.data k hk).trans ((y.test_le t).trans hn)
    exact (mul_le_of_le_one_right (t.load_nonneg _ _) hb).trans
      (Finset.sum_le_sum fun i _ => hx k h i _)

lemma upper {x : Grid} {m : ℕ} (hx : Before x m) (hc : Capped x) :
    ∃ N ≥ m, ∀ y : Grid, After y N → ‖y‖ ≤ 1 → ‖x+y‖^2 ≤ ‖x‖^2 + 9 := by
  obtain ⟨N,hN,he⟩ := late_bound hx hc
  refine ⟨N,hN,fun y hy hn => ?_⟩
  apply norm_sq_le
  intro t
  rw [data_add]
  have hb : ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg y]
  linarith [t.energy_add x.data y.data, interaction he hy hn t, x.energy_le t, y.energy_le t]

end Grid
end Diestel
