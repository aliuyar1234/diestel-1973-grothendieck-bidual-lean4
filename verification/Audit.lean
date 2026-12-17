import Lean
import StatementMatch

open Lean Filter Topology

-- An independently typed version of the public problem, including the scalar field.
private def auditGroth (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ (φ : ℕ → (E →L[ℝ] ℝ)) (φ₀ : E →L[ℝ] ℝ),
    (∀ x : E, Tendsto (fun n => φ n x) atTop (𝓝 (φ₀ x))) →
    ∀ ψ : (E →L[ℝ] ℝ) →L[ℝ] ℝ, Tendsto (fun n => ψ (φ n)) atTop (𝓝 (ψ φ₀))

example : ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    auditGroth X → auditGroth ((X →L[ℝ] ℝ) →L[ℝ] ℝ) := diestel_problem_four

example : ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    auditGroth X → auditGroth ((X →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  diestel_interface.mpr diestel_statement_checked

-- The two deliberately altered claims must fail to match.
example : True := by
  fail_if_success
    have _ : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      auditGroth X → auditGroth ((X →L[ℝ] ℝ) →L[ℝ] ℝ) := diestel_problem_four
  fail_if_success
    have _ : ¬ ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
      auditGroth X → auditGroth (X →L[ℝ] ℝ) := diestel_problem_four
  trivial

run_cmd do
  let env ← getEnv
  let checkPublic (name : Name) (e : Expr) := do
    for c in e.getUsedConstants do
      let some i := env.getModuleIdxFor? c | throwError "unknown source of {c}"
      let m := env.header.moduleNames[i.toNat]!
      if (`Bidual).isPrefixOf m || m == `StatementMatch || m == `Interface then
        throwError "project constant {c} in {name}, from {m}"
    logInfo m!"{name} contains zero project constants in its public statement"
  for c in [``diestel_interface, ``diestel_statement_checked, ``diestel_problem_four,
            ``diestel_problem_four_complex, ``diestel_counterexample,
            ``diestel_no_quotient_extraction, ``diestel_no_quotient_completeness] do
    checkPublic c (← getConstInfo c).type
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for c in [``diestel_interface, ``diestel_statement_checked, ``diestel_problem_four,
            ``diestel_problem_four_complex, ``diestel_counterexample,
            ``diestel_no_quotient_extraction, ``diestel_no_quotient_completeness,
            ``Diestel.Row.groth, ``Diestel.Grid.instComplete, ``Diestel.Grid.groth,
            ``Diestel.Grid.not_groth_bidual, ``Diestel.Grid.l1_retract,
            ``Diestel.Grid.projOne_idem, ``Diestel.Grid.projOne_norm,
            ``Diestel.Grid.quotient_l1, ``Diestel.Grid.not_groth_quotient] do
    let used ← Lean.collectAxioms c
    unless used.all (allowed.contains ·) do
      throwError "unexpected proof dependency for {c} in {used}"
    logInfo m!"{c} uses {used}"

