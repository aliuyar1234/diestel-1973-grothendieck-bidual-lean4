module

public import Interface
public import Bidual
public import Bidual.Consequences
public import Bidual.ComplexSpace

public section

/-!
Lean requires the main result to match the left side of the standalone
interface, and the witness formulation below to match its right side.
-/
open Filter Topology

theorem diestel_statement_checked :
    let G (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
      ∀ (f : ℕ → (E →L[ℝ] ℝ)) (g : E →L[ℝ] ℝ),
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
          ∀ z : (E →L[ℝ] ℝ) →L[ℝ] ℝ, Tendsto (fun n => z (f n)) atTop (𝓝 (z g))
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ G X ∧ ¬ G ((X →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  diestel_interface.mp diestel_problem_four
