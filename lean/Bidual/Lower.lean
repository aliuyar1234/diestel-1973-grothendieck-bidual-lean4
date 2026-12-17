module

public import Bidual.Projection

@[expose] public section

/-! Gluing tests at a row cut yields a lower square-sum estimate.
In particular finite row truncations converge in the array norm. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Test

open Grid

def merge (a b : Test) (m : ℕ) : Test where
  cols := a.cols ∪ b.cols
  rows k := ((a.rows k).filter (· < m)) ∪ ((b.rows k).filter (m ≤ ·))
  once := by
    intro i k l hk hl
    simp only [Finset.mem_union,Finset.mem_filter] at hk hl
    rcases hk with ⟨hk,hi⟩ | ⟨hk,hi⟩ <;> rcases hl with ⟨hl,hj⟩ | ⟨hl,hj⟩
    · exact a.once hk hl
    · omega
    · omega
    · exact b.once hk hl
  dir i := if i < m then a.dir i else b.dir i

lemma load_merge (a b : Test) (m k : ℕ) (x : Grid) :
    (merge a b m).load x.data k =
    a.load (front m x).data k + b.load (back m x).data k := by
  have hd : Disjoint ((a.rows k).filter (· < m)) ((b.rows k).filter (m ≤ ·)) := by
    rw [Finset.disjoint_left]
    exact fun _ ha hb => (Finset.mem_filter.mp ha).2.not_ge (Finset.mem_filter.mp hb).2
  simp only [load,merge,Finset.sum_union hd,Finset.sum_filter]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [front_val]
    by_cases h : i < m <;> simp [h]
  · apply Finset.sum_congr rfl
    intro i _
    rw [back_val]
    rcases lt_or_ge i m with h | h
    · simp [h.not_ge]
    · rw [ite_eq_right h.not_gt,ite_eq_left h,ite_eq_left h]

lemma merge_lower (a b : Test) (m : ℕ) (x : Grid) :
    a.energy (front m x).data + b.energy (back m x).data ≤ (merge a b m).energy x.data := by
  let f := a.load (front m x).data
  let g := b.load (back m x).data
  have ha := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => f k ^ 2)
    (Finset.subset_union_left (s₂ := b.cols) (s₁ := a.cols)) (fun k _ _ => sq_nonneg _)
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => g k ^ 2)
    (Finset.subset_union_right (s₂ := b.cols) (s₁ := a.cols)) (fun k _ _ => sq_nonneg _)
  refine (add_le_add ha hb).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [load_merge]
  dsimp only [f,g]
  nlinarith [mul_nonneg (a.load_nonneg (front m x).data k) (b.load_nonneg (back m x).data k)]

end Test

namespace Grid

lemma lower (x : Grid) (m : ℕ) :
    ‖front m x‖^2 + ‖back m x‖^2 ≤ ‖x‖^2 := by
  apply le_sub_iff_add_le.mp
  apply norm_sq_le
  intro a
  rw [le_sub_iff_add_le,add_comm]
  apply le_sub_iff_add_le.mp
  apply norm_sq_le
  intro b
  rw [le_sub_iff_add_le,add_comm]
  exact (a.merge_lower b m x).trans (x.energy_le _)

lemma front_converges (x : Grid) : Tendsto (fun m => front m x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have near : ∃ t : Test, ‖x‖^2 - ε^2 < t.energy x.data := by
    by_contra! h
    have := norm_sq_le x h
    nlinarith
  obtain ⟨t,ht⟩ := near
  have hpt (i : ℕ) : Tendsto (fun m => (front m x).data i) atTop (𝓝 (x.data i)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with m hm
    rw [front_val,ite_eq_left hm]
  have hlim := (t.size_tendsto (a := fun m => (front m x).data) hpt).pow 2
  simp only [Test.size_sq] at hlim
  filter_upwards [hlim.eventually_const_lt ht] with m hm
  rw [dist_comm,dist_eq_norm,show x - front m x = back m x by
    exact sub_eq_of_eq_add' (split m x).symm]
  nlinarith [lower x m,energy_le (front m x) t]

end Grid
end Diestel
