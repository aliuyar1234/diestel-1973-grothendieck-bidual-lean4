module

public import Bidual.DualBlocks
public import Bidual.RowsGroth

@[expose] public section

/-! The finite row argument and uniform tail estimate give the positive half. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Grid

lemma rows_vanish {f : ℕ → D Grid} (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    (z : D (D Grid)) (m : ℕ) :
    Tendsto (fun n => z (pull (front m) (f n))) atTop (𝓝 0) := by
  induction m with
  | zero =>
    have h0 (g : D Grid) : pull (front 0) g = 0 := by
      have hh (x : Grid) : front 0 x = 0 := by
        apply ext
        intro i
        rw [front_val,ite_eq_right (Nat.not_lt_zero i)]
        rfl
      ext x
      simp only [pull_val,hh,map_zero,zero_apply]
    simp only [h0,map_zero]
    exact tendsto_const_nhds
  | succ m ih =>
    have hs (g : D Grid) : pull (front (m+1)) g =
        pull (front m) g + pull (row m) (pull (put m) g) := by
      ext x
      simp only [add_apply,pull_val,front_succ,map_add]
    have ht := Row.groth (fun n => pull (put m) (f n)) 0
      (fun x => hf (put m x)) (z.comp (pull (row m)))
    have hh : Tendsto (fun n => z (pull (row m) (pull (put m) (f n)))) atTop (𝓝 0) := by
      rw [map_zero] at ht
      exact ht
    simpa only [hs,map_add,add_zero] using ih.add hh

theorem groth : Groth Grid := by
  apply groth_of_zero
  intro f hf z
  obtain ⟨C,hC,hb⟩ := null_bound hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := small_dual_back z (show 0 < (ε/2)/C by positivity)
  have he := (rows_vanish hf z m).abs.eventually_lt_const
    (show |(0:ℝ)| < ε/2 by rw [abs_zero]; positivity)
  filter_upwards [he] with n hn
  have ht : |z (pull (back m) (f n))| ≤ ε/2 := by
    refine (abs_apply (pull (pull (back m)) z) (f n)).trans ?_
    have h := mul_le_mul hm (hb n) (norm_nonneg _) (by positivity)
    rwa [div_mul_cancel₀ _ hC.ne'] at h
  rw [Real.dist_eq,sub_zero,← pull_split m (f n),map_add]
  exact (abs_add_le ..).trans_lt (by linarith)

end Grid
end Diestel
