module

public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

public section

/-!
Independent formulation of the problem with no import from the construction.
The left side spells out the negated universal claim. The right side
expresses the existence of a counterexample. Both sides use ordinary
continuous linear duals over the reals.
-/
open Filter Topology

theorem diestel_interface :
  (¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    (∀ (φ : ℕ → (X →L[ℝ] ℝ)) (φ₀ : X →L[ℝ] ℝ),
      (∀ x : X, Tendsto (fun n => φ n x) atTop (𝓝 (φ₀ x))) →
      ∀ ψ : (X →L[ℝ] ℝ) →L[ℝ] ℝ, Tendsto (fun n => ψ (φ n)) atTop (𝓝 (ψ φ₀))) →
    (fun (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] =>
      ∀ (φ : ℕ → (Y →L[ℝ] ℝ)) (φ₀ : Y →L[ℝ] ℝ),
        (∀ y : Y, Tendsto (fun n => φ n y) atTop (𝓝 (φ₀ y))) →
        ∀ ψ : (Y →L[ℝ] ℝ) →L[ℝ] ℝ, Tendsto (fun n => ψ (φ n)) atTop (𝓝 (ψ φ₀)))
      ((X →L[ℝ] ℝ) →L[ℝ] ℝ)) ↔
    let G (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
      ∀ (f : ℕ → (E →L[ℝ] ℝ)) (g : E →L[ℝ] ℝ),
        (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
          ∀ z : (E →L[ℝ] ℝ) →L[ℝ] ℝ, Tendsto (fun n => z (f n)) atTop (𝓝 (z g))
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧ G X ∧ ¬ G ((X →L[ℝ] ℝ) →L[ℝ] ℝ) := by
  constructor
  · intro hn G
    by_contra h
    apply hn
    intro X group space complete hx
    by_contra hbad
    exact h ⟨X, group, space, complete, hx, hbad⟩
  · rintro ⟨X, group, space, complete, hx, hbad⟩ h
    exact hbad (h X hx)
