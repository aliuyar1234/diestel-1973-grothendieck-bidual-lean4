module

public import Bidual.Positive
public import Bidual.QuotientExtract
public import Bidual.QuotientCauchy

@[expose] public section

/-!
The two universal quotient assertions in the published reduction of the
MathOverflow question both fail for this same space.
-/
open Filter Topology NormedSpace

theorem diestel_no_quotient_extraction :
    let G (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
      ∀ (f : ℕ → (E →L[ℝ] ℝ)) (g : E →L[ℝ] ℝ),
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
          ∀ z : (E →L[ℝ] ℝ) →L[ℝ] ℝ, Tendsto (fun n => z (f n)) atTop (𝓝 (z g))
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      G X →
      let Q := StrongDual ℝ (StrongDual ℝ X) ⧸ (inclusionInDoubleDual ℝ X).range
      ∀ (f : ℕ → StrongDual ℝ Q) (g : StrongDual ℝ Q),
        (∀ z : Q, Tendsto (fun n => f n z) atTop (𝓝 (g z))) →
        ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ L : StrongDual ℝ (StrongDual ℝ Q),
          CauchySeq (fun n => L (f (s n))) := by
  intro G h
  exact Diestel.Grid.quotient_no_extraction (h Diestel.Grid Diestel.Grid.groth)

theorem diestel_no_quotient_completeness :
    let G (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
      ∀ (f : ℕ → (E →L[ℝ] ℝ)) (g : E →L[ℝ] ℝ),
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
          ∀ z : (E →L[ℝ] ℝ) →L[ℝ] ℝ, Tendsto (fun n => z (f n)) atTop (𝓝 (z g))
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      G X →
      let Q := StrongDual ℝ (StrongDual ℝ X) ⧸ (inclusionInDoubleDual ℝ X).range
      ∀ f : ℕ → StrongDual ℝ Q,
        (∀ L : StrongDual ℝ (StrongDual ℝ Q), CauchySeq (fun n => L (f n))) →
        ∃ g : StrongDual ℝ Q, ∀ L : StrongDual ℝ (StrongDual ℝ Q),
          Tendsto (fun n => L (f n)) atTop (𝓝 (L g)) := by
  intro G h
  exact Diestel.Grid.quotient_incomplete (h Diestel.Grid Diestel.Grid.groth)
