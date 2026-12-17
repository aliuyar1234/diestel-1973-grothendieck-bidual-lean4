module

public import Bidual.Quotient
public import Bidual.Shrinking

@[expose] public section

/-!
The second proposed condition on the quotient asserts weak sequential
completeness of its dual. The prefix functionals give a direct counterexample.
-/
noncomputable section
open Filter Topology
namespace Diestel
namespace Grid

lemma projOne_lift (i : ℕ) : insertRows (readRows (liftRow i)) = liftRow i := by
  change (∑' j, readRows (liftRow i) j • liftRow j) = liftRow i
  simp [readRows_val,signal_lift]

def fromQuotient : Residue →L[ℝ] D (D Grid) :=
  insertRows.toContinuousLinearMap.comp readQuotient

lemma fromQuotient_lift (i : ℕ) : fromQuotient (original.mkQL (liftRow i)) = liftRow i := by
  change insertRows (readRows (liftRow i) - correction (liftRow i)) = liftRow i
  rw [correction_lift,sub_zero,projOne_lift]

def quotientPrefix (n : ℕ) : D Residue := pull fromQuotient (prefixTest n)

def quotientTotal : D Residue := pull fromQuotient allTest

lemma quotient_pointwise (x : Residue) :
    Tendsto (fun n => quotientPrefix n x) atTop (𝓝 (quotientTotal x)) :=
  prefix_converges (fromQuotient x)

lemma prefix_cauchy (L : D (D (D (D Grid)))) :
    CauchySeq (fun n => L (prefixTest n)) := by
  have hh : Summable (fun i => |L (signal i)|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) (transfer signal signal_bound L)
  simp only [prefixTest,map_sum]
  exact hh.of_abs.hasSum.tendsto_sum_nat.cauchySeq

lemma quotient_cauchy (L : D (D Residue)) : CauchySeq (fun n => L (quotientPrefix n)) :=
  prefix_cauchy (L.comp (pull fromQuotient))

def quotientDetector : D (D Residue) := detector.comp (pull original.mkQL)

lemma detect_quotient (f : D (D (D Grid))) :
    quotientDetector (pull fromQuotient f) = detector f := by
  have ht := detector_limit (pull (E := D (D Grid)) (F := Residue) original.mkQL
    (pull (E := Residue) (F := D (D Grid)) fromQuotient f))
  simp only [pull_val,fromQuotient_lift] at ht
  rw [quotientDetector,ContinuousLinearMap.comp_apply]
  exact tendsto_nhds_unique ht (detector_limit f)

lemma quotient_not_weak : ¬ Tendsto (fun n => quotientDetector (quotientPrefix n))
    atTop (𝓝 (quotientDetector quotientTotal)) := by
  simp only [quotientPrefix,quotientTotal,detect_quotient,detector_prefix,detector_all]
  exact fun ht => zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)

theorem not_groth_quotient : ¬ Groth Residue :=
  fun h => quotient_not_weak (h quotientPrefix quotientTotal quotient_pointwise quotientDetector)

theorem quotient_incomplete :
    ¬ ∀ f : ℕ → D Residue, (∀ L : D (D Residue), CauchySeq (fun n => L (f n))) →
      ∃ g : D Residue, ∀ L : D (D Residue), Tendsto (fun n => L (f n)) atTop (𝓝 (L g)) := by
  intro h
  obtain ⟨g,hg⟩ := h quotientPrefix quotient_cauchy
  have he : g = quotientTotal := by
    ext x
    exact tendsto_nhds_unique (hg (Free.evalAt x)) (quotient_pointwise x)
  exact quotient_not_weak (he ▸ hg quotientDetector)

end Grid
end Diestel
