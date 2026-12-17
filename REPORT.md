# Lane 291 research report

**Outcome A. The answer to Diestel’s bidual question is no.** I constructed a real Banach space X with the Grothendieck property whose continuous bidual lacks that property. I also proved the negative answer over the complex numbers. Both answers were formalized locally in Lean. No additional set-theoretic hypothesis enters the proofs.

## Which problem was solved?

J. Diestel asked the question in 1973 as [Problem 4, p. 105](https://doi.org/10.1016/B978-0-12-702450-9.50015-4). The [González–Kania survey, p. 16](https://arxiv.org/pdf/2102.03838v3#page=16) labels it **Problem 7**. The [MathOverflow formulation](https://mathoverflow.net/questions/149326/second-duals-of-grothendieck-spaces) and [Left to Solve record](https://lefttosolve.com/p/mo-149326) ask the same question. The Lean proof checks against the negation of the public real-scalar statement.

The property compares two ways of testing a sequence of functionals. In a Grothendieck space, passing every test given by a vector in the space already guarantees passing every test given by a vector in its bidual. Diestel asked whether the bidual always has that same guarantee.

## How the example works

1. **Control what can happen far down the array.** Each row is a bounded sequence. A finite test assigns each chosen row to a single column. Add the absolute readings within each column and take the Euclidean norm across columns. A separate reading in row i multiplies the row’s limit along any free ultrafilter by 2ⁱ. Take the supremum over all tests.
2. **Prove the original space is Grothendieck.** Combining tests on opposite sides of a row cut gives a lower bound for the squared norm. The weighted readings control the interaction of a fixed finite block with sufficiently late ones. Together they imply that cutting down to finitely many rows approximates every functional and every bidual vector in norm. The required convergence then follows from the case of one bounded-sequence row. The Lean proof includes that classical case.
3. **Change the order of two limits in the bidual.** Place a finite string of ones in one row. Its weighted reading is zero. At a fixed ordinary column, making the string longer eventually gives one. At fixed length, moving the column to infinity gives zero. Taking the length limit first gives a bidual vector for each row whose column limits are exactly a unit vector of ℓ₁.
4. **Detect failure directly.** Those column limits give a contractive map R from X∗∗ to ℓ₁ and a linear isometry I with RI equal to the identity. The partial sums of the coordinate functionals of R converge pointwise. One continuous functional on the third dual takes value zero on every sum and value one on their pointwise limit. This proves failure of weak convergence.

The bidual thus contains an isometric copy of real ℓ₁ with a norm-one projection. Subtracting the canonical extensions of the coordinate functionals restricted to X preserves the lifted unit vectors and kills the original space. This gives a complemented copy of ℓ₁ in the quotient Q of X∗∗ by the canonical image of X.

The same Q refutes both proposed universal hypotheses of [reduction R1](https://github.com/lefttosolve2/open-math-agents/blob/ef053c4f0a8614bc471c3d8267e6d159131ddd4d/reductions/mo-149326.R1.lean#L17-L35). Its dual has a weak-star null sequence with no weakly Cauchy subsequence. It also has a weakly Cauchy sequence with no weak limit. The conditional implication in the reduction is unaffected.

## Evidence and scope

- The [paper](PAPER.pdf) and [source](PAPER.tex) give the proof, the quotient witnesses, the complexification and a self-contained treatment of the bounded-sequence input.
- The [independent interface](lean/Interface.lean) and [actual proof](lean/Bidual.lean) are connected by [direct application](lean/StatementMatch.lean). The [complex statement](lean/Bidual/ComplexSpace.lean) and [quotient refutations](lean/Bidual/Consequences.lean) are included.
- The [verification record](VERIFICATION.md) covers three clean builds with byte-identical proof exports, the exact upstream comparison, full import replay and six portable proof checkers. One run began with an empty dependency cache. All seven public theorem types use zero project constants. The checked proofs use only `propext`, `Classical.choice` and `Quot.sound`.
- The [source review](SOURCES.md) and [dated search evidence](verification/search-evidence.json) document a live search before formalization and subsequent checks. I found no earlier solution or short implication from a published theorem. Johnson’s bounded product supplies a related bidual with complemented ℓ₁, but its standard prebidual already fails the hypothesis. A December 2026 preprint by [Hamad](https://hexagonmath.org/2612.01453v1) concerns Diestel’s separate Problem 6.

Priority remains unconfirmed. Direct Zenodo search was blocked by HTTP 403. The search used DataCite’s Zenodo DOI prefix and OpenAlex’s Zenodo repository index. Both supplementary OpenAlex queries succeeded on retry. Historical attribution relies on the survey and Kania’s MathOverflow edit for the page and problem number. The publisher’s page 105 was unavailable. The manuscript has had no independent human peer review. No external submission or publication was made.

## Other two targets

I also attacked the two-factor zero-product questions for arbitrary bounded Toeplitz symbols on two different Hilbert spaces. Neither unrestricted problem was resolved. The following notes describe attempted proof and counterexample routes. They are outside the certified result.

| Question | What the calculation rules out | Remaining gap |
| --- | --- | --- |
| [One-variable Fock space](notes/fock.md) | Weighted composition ranges containing all polynomial multiples of one nonzero entire function. A two-by-two matrix trace obstruction also excludes the specific four-by-four cancellation pattern of a higher-dimensional example for centered Gaussian factors. | General bounded symbols need not use that pattern or have a finite Gaussian expansion. |
| [Bergman space of the disk](notes/bergman.md) | In a periodic strip model, residues force a separation of vertical frequencies. A Volterra argument eliminates the proposed cancellation under exponential horizontal summability and finite-order behavior at a support edge. | Flat, irregular or nonperiodic symbols escape these arguments. |

I screened out other candidates as soon as a priority obstacle emerged. Examples include [a public solution claim for the Godefroy predual problem](https://github.com/sparklesviii23/solved-conjectures/tree/bcb4337823678a4732c45ec15dbe5747d69432c1/results/functional-analysis/godefroy-1989-problem-2-unique-isometric-predual), the operator-space question affected by [arXiv 2612.25963](https://arxiv.org/abs/2612.25963), and the property (K) question affected by [arXiv 2612.19979](https://arxiv.org/abs/2612.19979) together with [Casazza and Jarchow, Proposition 3](https://arxiv.org/abs/math/9403210). I claim no result on those questions.

I checked the 323-entry tracker read-only and found no duplicate of the three targets. All work products stayed in this lane. No tracker, site or remote repository was changed.
