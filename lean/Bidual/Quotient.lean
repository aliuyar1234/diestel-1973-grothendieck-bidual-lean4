module

public import Bidual.Retract
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

@[expose] public section

/-!
The restriction of each coordinate to X has a canonical extension to X**.
Subtracting the extension leaves the lifted rows unchanged and makes the map
vanish on X. It therefore factors through the actual normed quotient.
-/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel
namespace Grid
open NormedSpace

abbrev canonical : Grid →L[ℝ] D (D Grid) := inclusionInDoubleDual ℝ Grid

abbrev original : Submodule ℝ (D (D Grid)) := canonical.range

instance original_closed : IsClosed (original : Set (D (D Grid))) :=
  (inclusionInDoubleDualLi ℝ (E := Grid)).isometry.isClosedEmbedding.isClosed_range

abbrev Residue := D (D Grid) ⧸ original

def baseReading (j : ℕ) : D Grid := (signal j).comp canonical

lemma base_sum (x : Grid) (s : Finset ℕ) :
    (∑ j ∈ s, |baseReading j x|) ≤ ‖x‖ :=
  (signal_bound (canonical x) s).trans (double_dual_bound ℝ Grid x)

def correction : D (D Grid) →L[ℝ] SeqOne :=
  asSeqMap (fun j => Free.evalAt (baseReading j)) (transfer baseReading base_sum)

lemma correction_val (z : D (D Grid)) (j : ℕ) : correction z j = z (baseReading j) := rfl

lemma base_zero (i m j : ℕ) : baseReading j (put i (segment m)) = 0 := by
  apply tendsto_nhds_unique (read_signal j (canonical (put i (segment m))))
  apply tendsto_const_nhds.congr'
  filter_upwards [(eventually_gt_atTop (j+m)).filter_mono U.2] with k hk
  change (0 : ℝ) = cell j k (put i (segment m))
  rw [cell_val,put_data,entry_lt (by omega : j < k)]
  by_cases h : j = i
  · rw [ite_eq_left h,segment_val,ite_eq_right (by omega : ¬ k - (j+1) < m)]
  · rw [ite_eq_right h,Row.zero_val]

lemma correction_lift (i : ℕ) : correction (liftRow i) = 0 := by
  apply lp.ext
  funext j
  rw [correction_val]
  apply tendsto_nhds_unique (lift_limit i (baseReading j))
  simp only [base_zero]
  exact tendsto_const_nhds

lemma correction_insert (x : SeqOne) : correction (insertRows x) = 0 := by
  change correction (∑' i, x i • liftRow i) = 0
  rw [correction.map_tsum (lifted_summable x)]
  simp [correction_lift]

lemma vanishes : original ≤ (readRows - correction).ker := by
  rintro z ⟨x,rfl⟩
  change readRows (canonical x) - correction (canonical x) = 0
  exact sub_eq_zero.mpr (lp.ext (by funext i; rfl))

def readQuotient : Residue →L[ℝ] SeqOne := original.liftQL (readRows - correction) vanishes

def insertQuotient : SeqOne →L[ℝ] Residue := original.mkQL.comp insertRows.toContinuousLinearMap

lemma quotient_retract (x : SeqOne) : readQuotient (insertQuotient x) = x := by
  change readRows (insertRows x) - correction (insertRows x) = x
  rw [correction_insert,sub_zero,read_insert]

theorem quotient_l1 :
    ∃ (I : SeqOne →L[ℝ] Residue) (R : Residue →L[ℝ] SeqOne), ∀ x, R (I x) = x :=
  ⟨insertQuotient,readQuotient,quotient_retract⟩

end Grid
end Diestel
