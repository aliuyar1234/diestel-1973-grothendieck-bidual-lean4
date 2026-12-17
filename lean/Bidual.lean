module

public import Bidual.Positive
public import Bidual.Retract

@[expose] public section

/-! A negative answer to Diestel's fourth problem (1973). -/
open Filter Topology

theorem diestel_problem_four :
    let G (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
      ∀ (f : ℕ → (E →L[ℝ] ℝ)) (g : E →L[ℝ] ℝ),
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
          ∀ z : (E →L[ℝ] ℝ) →L[ℝ] ℝ, Tendsto (fun n => z (f n)) atTop (𝓝 (z g))
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      G X → G ((X →L[ℝ] ℝ) →L[ℝ] ℝ) := by
  intro G h
  exact Diestel.Grid.not_groth_bidual (h Diestel.Grid Diestel.Grid.groth)

/-- A witness with a norm-one retraction onto an isometric copy of real ℓ¹. -/
theorem diestel_counterexample :
    let G (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
      ∀ (f : ℕ → (E →L[ℝ] ℝ)) (g : E →L[ℝ] ℝ),
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
          ∀ z : (E →L[ℝ] ℝ) →L[ℝ] ℝ, Tendsto (fun n => z (f n)) atTop (𝓝 (z g))
    let S := lp (fun _ : ℕ => ℝ) 1
    let Retracts (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
      ∃ (I : S →ₗᵢ[ℝ] E) (R : E →L[ℝ] S), ‖R‖ = 1 ∧ ∀ x, R (I x) = x
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ G X ∧ ¬ G ((X →L[ℝ] ℝ) →L[ℝ] ℝ) ∧
        Retracts ((X →L[ℝ] ℝ) →L[ℝ] ℝ) := by
  intro G S Retracts
  exact ⟨Diestel.Grid, inferInstance, inferInstance, inferInstance, Diestel.Grid.groth,
    Diestel.Grid.not_groth_bidual, Diestel.Grid.l1_retract⟩
