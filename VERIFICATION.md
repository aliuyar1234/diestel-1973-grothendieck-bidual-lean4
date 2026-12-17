# Verification record

## Claim and exact logical direction

The source [problem](https://mathoverflow.net/questions/149326/second-duals-of-grothendieck-spaces) asks a universal yes/no question. The formalized public target uses real scalars. The principal theorem `diestel_problem_four` proves the **negation** of that universal statement.

For each real Banach space E, the predicate in the theorem takes an arbitrary sequence of continuous linear functionals on E and an arbitrary proposed limit. Pointwise convergence on every x in E must imply convergence after evaluating at every continuous linear functional on E*. In the conclusion being refuted, E is replaced by the full continuous bidual. Every occurrence of convergence uses the usual neighbourhood filter and the natural numbers directed to infinity.

- [Interface.lean](lean/Interface.lean) imports just a standard Mathlib module. It expresses the expanded negated question and proves its equivalence to the existence of a counterexample. There is no import from the construction.
- [Bidual.lean](lean/Bidual.lean) proves the negation and gives the stronger existential result with a linear isometry from real ℓ₁ and a norm-one left inverse. It does not import the interface.
- [StatementMatch.lean](lean/StatementMatch.lean) applies the independently formulated equivalence to the main theorem. This tests that the supplied theorem matches the intended left-hand side and produces the intended witness statement.
- [Audit.lean](verification/Audit.lean) checks a third transcription. Its two negative controls require failure of direct type assignment when the sign is reversed or when the bidual is changed to the first dual. It inspects the actual declaring module of every constant in each of seven public theorem types. Every type passed with **zero project constants**, including compiler-generated constants.
- [The optional readback](verification/upstream_check.py) checks the source blobs in [two pinned revisions](verification/upstream.json). It extracts the definition of the Grothendieck property, the original type, and the two reduction predicates. Three Lean assignments check their negations against the supplied proofs. No proof from the external files is imported. [All three passed](logs/upstream-check.log).

## Reproduce from the source directory

Use Python 3.11 or newer, Git, and elan with the toolchain named in [lean-toolchain](lean/lean-toolchain). Run from the directory containing this file.

```sh
export PATH="$HOME/.elan/bin:$PATH"
python3 verify.py --fetch --clean --external --fresh
```

The first run may need the network for dependencies. The release manifest pins Mathlib and all eight transitive packages. Omit `--fetch` when their compiled modules are cached. On its first run the optional readback uses GitHub’s public Git blobs API or a pinned raw URL. It checks both the Git object ID and a separate SHA-256 digest before extracting statements. The downloaded text is cached outside the Lean project.

```sh
python3 verification/upstream_check.py
```

A plain Lean build and the independent audit can also be run directly.

```sh
cd lean
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true ../verification/Audit.lean
lake env leanchecker --fresh -v StatementMatch
```

The verification script archives an existing local project build under `.cache/` for a clean run. It preserves the pinned dependency builds. It clears inherited Lean search paths, checks the build options saved in every module's setup file, checks every dependency revision, and compares all proof source hashes before and after the run. The portable export and scratch inputs go into `.cache/`. Logs are under `logs/verification/`.

## Results recorded on 17 December 2026

The [complete run](logs/full-verification.log) began at 08:47:39 UTC and finished at 08:53:06 UTC. The [build log](logs/verification/build.log), [source digests](logs/verification/inputs.sha256), [toolchain](logs/verification/toolchain.log), and [dependency revisions](logs/verification/revisions.json) describe the checked input.

| Check | Observed result |
| --- | --- |
| Source scan | 29 project Lean files, 2,884 lines. All 10 prohibited strings absent from the source, including comments. Dependency trees are excluded. |
| Build | Clean `lake build` succeeded, 2,526 jobs including dependencies, zero warnings. Every project module used `warningAsError = true` and `autoImplicit = false`. |
| Compiler | Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 macOS. |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` at v4.35.0. All nine dependency revisions matched the manifest. |
| Public types | [Seven statements](logs/verification/audit.log) with no project constant in the elaborated type. The independent targets and two negative controls all passed. |
| Foundations | The [dependency reports](logs/verification/printed-axioms.log) and the [proof export](logs/verification/export.json) use exactly `propext`, `Classical.choice`, and `Quot.sound`. |
| Export | Twelve named theorem bodies, 173,155,349 bytes before compression, format 3.1.0. |
| Full import replay | [Lean's fresh kernel replay](logs/verification/kernel-fresh.log) completed with status zero on `StatementMatch`, including its import closure. |

The export SHA-256 is `88c29ef0a15ad382c10b940779722d0d7c1634db4fe19c8cca0a339f6664d991`. The source run and export run serve different purposes. The former establishes the connection to the text of the project. The latter lets separate kernels inspect the proof terms.

| Portable replay | Result |
| --- | --- |
| [Lean kernel](logs/verification/kernel-export.log) | Accepted |
| [Hardened Lean kernel](logs/verification/kernel-hardened.log) | Accepted |
| [Lean4Lean](logs/verification/lean4lean.log) | 30,702 declarations checked |
| [Nanoda](logs/verification/nanoda.log) | 32,336 declarations, zero errors, hard rejection of unlisted axioms enabled |
| [Con-Leche](logs/verification/con-leche.log) | 30,705 declarations accepted in verified mode |
| [Con-Ron](logs/verification/con-ron.log) | 30,705 declarations accepted in verified mode |

The [binary digests](logs/checkers-macos-arm64.sha256) identify the exact executables used on arm64 macOS. Binaries built for another platform will differ. The tools count declarations differently. They read the same export. These are six replay programs, including two Lean builds, and should not be counted as six independent mathematical reviews. On this Mac the standalone Lean4Lean executable could not read native Lean object headers directly. Its supported portable `--import` mode succeeded. The scripts call the bundled binaries directly, as the [Lean release documentation](https://lean-lang.org/doc/reference/latest/releases/v4.35.0/) describes the sandboxed Lake checker as Linux-only. No sandbox or independent human review is claimed.

## Rebuild and portable replay

A [second clean build](logs/replication.log) ran in a separate directory from 09:05:46 to 09:12:16 UTC. It started with copies of the source inputs and the same pinned dependency packages, including the dependency object cache. It did not reuse the project's compiled objects. The source digests matched, all six portable checks and the fresh import replay passed, and the two uncompressed exports compared equal byte for byte.

A [third run](logs/clean-install.log) started with empty project and dependency caches at 09:19:24 UTC. It used the documented `--fetch --clean --external --fresh` command, downloaded all [2,479 dependency cache files](logs/clean-fetch.log), and finished the full proof checks at 09:27:56 UTC. The verified source digests and the entire export matched the first run byte for byte. The fetch log has terminal progress controls stripped. In the subsequent optional readback the raw download of one public source returned HTTP 429. I added support for the Git blobs API and checked both source hashes. A retry with an empty readback cache retrieved the two exact objects and passed all three Lean assignments. The rate limit did not affect the mathematical build or the kernel checks.

For a faster check, place the separately supplied `proof.ndjson.zst` beside `verify.py`. With Python 3.11 or newer, zstd, and the exact Lean toolchain installed, run the [portable replay script](verification/replay_export.py). This uses no compiled Mathlib installation. It verifies both SHA-256 digests, decompresses to a temporary file, and runs all six bundled checkers including Nanoda with its strict list of allowed axioms. The [recorded portable replay](logs/portable-replay.log) ran in a separate directory containing only the script, the toolchain selector and the compressed proof.

```sh
python3 verification/replay_export.py
```

The compressed file has 22,750,082 bytes and SHA-256 `d06500d6fa5e3dd9141768d01fd72ec966c5fb9c5e8a553766cdcfd0a9c914ed`. In a negative test, a truncated copy was rejected by the digest check before any kernel was invoked. The uncompressed file from the full source check also works as an argument. Standalone replay checks the given proof terms. To establish the link from the editable sources to the terms, use the full source check and compare the resulting export hash.

## Proof map and checks on the construction

| Step | File or declaration |
| --- | --- |
| Real continuous dual and the sequential property | [Base](lean/Bidual/Base.lean), `Diestel.D` and `Diestel.Groth` |
| Bounded sequences are Grothendieck | [RowsGroth](lean/Bidual/RowsGroth.lean), `Diestel.Row.groth`, with [FiniteTests](lean/Bidual/FiniteTests.lean), [Variation](lean/Bidual/Variation.lean), [SmallDifference](lean/Bidual/SmallDifference.lean), [Masks](lean/Bidual/Masks.lean), [Fusion](lean/Bidual/Fusion.lean) and [Disjoint](lean/Bidual/Disjoint.lean) |
| The row test and array norm | [Tests](lean/Bidual/Tests.lean) and [Space](lean/Bidual/Space.lean) |
| Completeness, row insertion, projections | [Complete](lean/Bidual/Complete.lean) and [Projection](lean/Bidual/Projection.lean) |
| Lower square estimate and convergence of row truncations | [Lower](lean/Bidual/Lower.lean) |
| Uniform estimate on the interaction with a sufficiently late block | [Upper](lean/Bidual/Upper.lean) |
| Approximation of dual forms and bidual tests | [Shrinking](lean/Bidual/Shrinking.lean) and [DualBlocks](lean/Bidual/DualBlocks.lean) |
| Positive half for the constructed X | [Positive](lean/Bidual/Positive.lean), `Diestel.Grid.groth` |
| Limit of columns, finite-segment lifts and the explicit fourth-dual witness | [Columns](lean/Bidual/Columns.lean) and [Negative](lean/Bidual/Negative.lean), `Diestel.Grid.not_groth_bidual` |
| Linear isometry and norm-one projection | [Retract](lean/Bidual/Retract.lean), `l1_retract`, `projOne_fix`, `projOne_idem`, `projOne_norm` |
| Complemented ℓ₁ in the actual quotient | [Quotient](lean/Bidual/Quotient.lean), `quotient_l1` |
| Separate counterexamples to H1 and H2 | [QuotientExtract](lean/Bidual/QuotientExtract.lean), [QuotientCauchy](lean/Bidual/QuotientCauchy.lean), [Consequences](lean/Bidual/Consequences.lean) |
| Complex case | [ComplexDual](lean/Bidual/ComplexDual.lean) and [ComplexSpace](lean/Bidual/ComplexSpace.lean), `diestel_problem_four_complex` |

Three points matter for interpreting the certificate.

1. The constructed array type has its own norm and completeness proof. Neither completeness nor the Grothendieck property of the rows is an external hypothesis.
2. The two limits on row segments are taken in a fixed order. The proof first fixes a column and takes the segment-length limit. It then takes the column limit. Interchanging them would give zero.
3. The negative half uses direct failure of weak convergence, independently of any characterization of Grothendieck spaces via complemented subspaces. The norm-one projection and the quotient statements are stronger consequences.

## Paper checks

The [TeX source](PAPER.tex) has no external figure, bibliography tool or data dependency. [The paper](PAPER.pdf) was compiled with Tectonic to a nine-page US Letter PDF carrying DOI `10.5281/zenodo.25322788`. The final TeX pass reported zero warnings, missing characters, underfull boxes, or overfull boxes.

```sh
tectonic -X compile PAPER.tex
```

The formal checks establish proof correctness relative to the stated foundations. They do not determine the history of the question or whether another counterexample exists in unindexed work.

