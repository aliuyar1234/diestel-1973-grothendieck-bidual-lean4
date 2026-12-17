module

public import Bidual.Space

@[expose] public section

/-! Completeness follows by taking a norm limit separately in each row,
then passing the Cauchy estimates through each finite test. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Grid

lemma rows_cauchy {a : ℕ → Grid} (h : CauchySeq a) (i : ℕ) :
    CauchySeq (fun n => (a n).data i) := by
  rw [Metric.cauchySeq_iff] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  have hh := hN m hm n hn
  rw [dist_eq_norm] at hh ⊢
  exact ((a m - a n).row_le i).trans_lt hh

lemma limit_tests {a : ℕ → Grid} {v : MatrixRows}
    (h : CauchySeq a) (hv : ∀ i, Tendsto (fun n => (a n).data i) atTop (𝓝 (v i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ t : Test, t.size ((a m).data - v) ≤ ε := by
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h ε hε
  refine ⟨N,fun m hm t => ?_⟩
  have ht := t.size_tendsto (a := fun n => (a m).data - (a n).data)
    (b := (a m).data - v) (fun i => (tendsto_const_nhds (x := (a m).data i)).sub (hv i))
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hh := hN m hm n hn
  rw [dist_eq_norm] at hh
  exact ((a m - a n).test_le t).trans hh.le

instance instComplete : CompleteSpace Grid := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro a ha
  choose v hv using fun i => cauchySeq_tendsto_of_complete (rows_cauchy ha i)
  obtain ⟨N,hN⟩ := limit_tests ha hv zero_lt_one
  have hb (t : Test) : t.size v ≤ ‖a N‖ + 1 := by
    have h := hN N le_rfl t
    have hn : t.size (-((a N).data - v)) = t.size ((a N).data - v) := by
      simpa using t.size_smul ((a N).data - v) (-1)
    have h' := (t.size_add (a N).data (-((a N).data - v))).trans
      (add_le_add ((a N).test_le t) (hn.le.trans h))
    simpa using h'
  let x := make v (‖a N‖ + 1) hb
  refine ⟨x,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨m,hm⟩ := limit_tests ha hv (half_pos hε)
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [dist_eq_norm]
  exact ((a j - x).norm_le (hm j hj)).trans_lt (half_lt_self hε)

end Grid
end Diestel
