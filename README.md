# A Grothendieck space with a non-Grothendieck bidual

[Ali Uyar](https://orcid.org/0009-0005-7490-8446) · 17 December 2026 · Lean 4.35.0 · [Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [doi:10.5281/zenodo.25322788](https://doi.org/10.5281/zenodo.25322788)

Unconditional ZFC negative answer to **Joe Diestel’s Problem 4 (1973)** (*Grothendieck spaces and vector measures*, p. 105; **Problem 7** in M. González and T. Kania, *Grothendieck spaces: the landscape and perspectives*, *Japan. J. Math.* 16, 2021; [MathOverflow 149326](https://mathoverflow.net/questions/149326/second-duals-of-grothendieck-spaces)), over both real and complex scalars.

## Main result

- **`diestel_problem_four` ([lean/Bidual.lean](lean/Bidual.lean#L11-L21)):** There exists a real Grothendieck Banach space $X$ whose continuous bidual $X^{**}$ is not a Grothendieck space.
- **`diestel_counterexample` ([lean/Bidual.lean](lean/Bidual.lean#L24-L35)):** Stronger witness — $X^{**}$ (and the quotient $X^{**}/J_X(X)$) contains an isometric copy of $\ell_1$ complemented by a norm-one projection.
- **`diestel_problem_four_complex` ([lean/Bidual/ComplexSpace.lean](lean/Bidual/ComplexSpace.lean)):** Complexification yields a complex Grothendieck Banach space whose complex bidual fails the Grothendieck property.
- **Refutation of Left to Solve reduction hypotheses (`mo-149326.R1.H1`, `mo-149326.R1.H2`):** Verified in [lean/Bidual/Consequences.lean](lean/Bidual/Consequences.lean).

## Verification

All theorems are verified end to end in **Lean 4.35.0** across **29 Lean files (2,884 lines)** with `warningAsError = true`, `autoImplicit = false`, **0 forbidden tokens**, and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Seven public theorem types use **0 project constants** ([lean/Interface.lean](lean/Interface.lean), [lean/StatementMatch.lean](lean/StatementMatch.lean)). Three byte-identical clean builds (including an empty dependency-cache install) and six replay checkers (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`) plus fresh import replay all passed.

See [VERIFICATION.md](VERIFICATION.md), [SOURCES.md](SOURCES.md), and [REPORT.md](REPORT.md) for full details and reproduction commands (`python3 verify.py --fetch --clean --external --fresh`).

## Disclosure

AI coding agents operated by Ali Uyar assisted with mathematical development, Lean formalization, computation, testing, and exposition. Independent human peer review is pending.
