# Actual collared area and original graph degree

The original action `cylindrical-continuation-energy--equal-end-area-degree` is **accepted as Conditional** at proof source `546cf75ca927b0c27d60fe3c242868a3a239ae81`. [PR 125](https://github.com/gexahedron/unit-vector-flows-lean/pull/125) merged that exact source in commit `8464bfeef0d08c7354544ea2dd320af1cbb64624`, with preflighted main parent `afc5284228b0c3911280656a87c79dc78b24cc40`.

The original statement is preserved verbatim in [original-action.json](original-action.json):

> Equal-end differences of those actual collared relative classes have area 2π times their degree difference.

[Final independent review](final-review.md) accepts this exact action after mathematical source inspection, complete elaborated-type review, successful fresh native compiler checks, and independent inspection of the untouched original evidence. No mismatch with the manuscript's area-degree step in §3.1 was found. No manuscript modification is required for this action.

## Mathematical result

For the same full-product labelled classes `A` and `B` with identical labelled boundary, the implementation proves

\[
\operatorname{Area}(A)-\operatorname{Area}(B)
=2\pi\sum_{e\in E}\bigl(\operatorname{movingEvaluation}(A)(e)-\operatorname{movingEvaluation}(B)(e)\bigr).
\]

The degree is the existing original graph character; it is not defined from area. The repository's `movingExponent` is its negative, so the corresponding closed-class exponent formula has coefficient `-2π`.

| Implementation | Mathematical contribution |
| --- | --- |
| `LowerDegree.lean` | Integrates on the genuine planar graph over the original Hamiltonian time-one moved vertex constraint, contracts the planar graph, and applies the original vertex area/degree calibration. |
| `UpperArea.lean` | Splits the physical product form into the complete trace contribution and the original full-stage contribution under the actual remaining-coordinate reader. |
| `UpperFrozenDegree.lean` | Proves that the original reader's frozen selected pair has zero original stage degree on every relative class. |
| `UpperDegree.lean` | Combines the existing trace and stage calibrations with that vanishing result, keeping all remaining sphere factors. |
| `Core.lean` | Uses the actual simply connected full-ambient disc decomposition to prove the closed-class and equal-boundary difference identities. |
| `ActualClasses.lean` | Proves cancellation of complete original end paths and evaluates literal original collars and the exact retained cap records at independent late cuts. |
| `SelectedApplication.lean` | Instantiates the original selected one-way families, datum, packet weight, full chords, and cap constructors. |
| `SelectedRelativeApplication.lean` | Instantiates literal `translatedData Kfirst.family Ksecond.family bfirst bsecond T c`, retaining both base parameters and independent nonnegative necks, parameter pairs, strips, and late cuts. |

The implementation is in [ContinuationCollaredAreaDegree](../../../JainFirst/Unconditional/ContinuationCollaredAreaDegree). One common chart pair and its centered geometry are chosen before the auxiliary parameters. The caps are the original producer's witnesses. Their only support conversion is equality transport along the already proved upper-support identity; no cap map, chord, clock, chart, or physical cut is replaced. The relative result includes zero neck length and does not claim a uniform late-cut threshold over all solutions.

## Inherited condition

The generic area identity introduces no area-degree premise. The selected application retains the existing original-family representation condition, carried immediately by `cylindrical-continuation-energy--class-identification`:

> The original selected-data application of the fixed-boundary-collar action: the required retained continuation members and relative homotopy tracks are represented by the same one-way family and the literal translatedData Kfirst.family Ksecond.family bfirst bsecond T c family for every nonnegative T, retaining the original datum, packet weight, full chord paths, boundary labels and both selected base parameters.

The original packet and coherent retained families already have constructors. This action introduces no additional packet-construction gap. It establishes no new analytic Fredholm-index attachment or continuation-energy estimate and does not claim the whole Jain conjecture formalization is unconditional.

## Exact-source compiler and audit evidence

The original proof producer is [run 48212025725](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48212025725), attempt 1, job `147990389258`. It checked proof source `546cf75ca927b0c27d60fe3c242868a3a239ae81` in integration `17059c6107815b94f07f2fe416981621a06916f1`. The integration's ordered parents are actual checked base `f71ffc507c0ea3bfc7737bfcc50b89d139cc7938` and that exact proof source. The original event base `dc38bfdef91e8a5a41a30604e3a1b3a36cb613de` is retained separately.

- All eight implementation roots and `Audit.lean` passed the unchanged common fresh checker with warnings as errors and stable source/import snapshots.
- All six companion outputs per root were preserved and checked: 54 owned output files.
- The executed audit checks 28 required public heads: 25 theorems and three definitions. Their complete types contain no omission marker.
- Actual module-origin enumeration covers 345 declarations across eight implementation origins, including 68 exported and 277 private declarations.
- Recursive axioms are confined to `propext`, `Classical.choice`, and `Quot.sound`.
- Compatible dependency caches were restored and qualified before use. Cached progress did not replace the fresh owned-root checks or mathematical acceptance.

The original artifact is `16242706389`, named `collared-area-degree-check-63e3-48212025725-1`:

| Original evidence | SHA-256 |
| --- | --- |
| Untouched ZIP, 7,274,191 bytes | `c3abeaf2ff162d2be6c80936305f0da4a98ba962f15fef3813c2b928da4a14ed` |
| Inner `evidence.tar.gz` | `80d09b0ad93018f768124e088890be158aa6aaded773e0e9b7f9d4e5b6dea2b7` |

## Independent original-evidence review

The separately authored [independent reader](independent-reader.py), SHA-256 `f327cee249e1891f8effddb64b6d9ed9f667fd0076e4ae63c3ff866aaffda849`, ran unchanged in [review run 48217551343](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48217551343), attempt 1, job `148009166137`, at separate review source `ee7b176080c58531bc78fc4e56d36728f4161eb5`.

It authenticated the untouched original ZIP and all 87 inventoried members plus the embedded manifest; checked all 18 source/configuration/gate files against the pinned Git objects; checked the original producer, runtime and ordered integration parents; and rechecked nine fresh strict receipts, 54 owned outputs, input stability, owned-import crosslinks, borrowed inventories/receipts, and the complete audit. It independently recomputed the original hosted verification receipt. The official Lean release and its compiler binary were independently downloaded and hashed without executing them.

The review artifact is `16243269693`, 8,610,269 bytes, SHA-256 `dac34ac95eefad99844fb854961a5d74dac9cd5995810894e2ed9e8d659a6493`. All six JSON outputs were also independently reconstructed from complete numbered job-log frames and verified by UTF-8 length and SHA-256, then compared byte for byte with the downloaded artifact. The independent mathematical reviewer compared all 28 public rows, all 345 actual-origin declaration rows, and all eight origin summaries against the original fresh producer transcript. Every field matched.

| Review record | Purpose |
| --- | --- |
| [final-review.md](final-review.md) | Independent action-level mathematical verdict, original-contract coverage, exact type fingerprints, conditions, and limits. |
| [independent-review.json](independent-review.json) | Original reader's successful byte/receipt/transcript result; its `acceptance: none` intentionally leaves mathematical acceptance to the separate review. |
| [public-types.md](public-types.md) and [public-types.json](public-types.json) | Complete elaborated types and their owners, kinds, universe parameters and fingerprints. |
| [actual-origin-declarations.json](actual-origin-declarations.json) and [origin-summaries.json](origin-summaries.json) | Exhaustive executed origin/export/private/axiom inventories. |
| [preparation.json](preparation.json), [review-programs.json](review-programs.json), and [native-review-run.json](native-review-run.json) | Original input authentication, exact executed program/workflow pins, and successful review-run identity. |
| [retrieval-review.json](retrieval-review.json) and [log-file-bindings.json](log-file-bindings.json) | Independent artifact retrieval and complete framed-output bindings. |
| [independent-expectations.json](independent-expectations.json), [reviewed-source-pins.json](reviewed-source-pins.json), and [external-profile.json](external-profile.json) | Independently fixed original-source, archive, producer and runtime expectations. |

The reader performed no Lean replay and executed no archived program. Omitted borrowed/external dependency binaries were not independently rehashed. The original gate path and unchanged copying recipe are bound; the executed gate-overlay bytes were not separately archived. These limits are explicit in the final review; no stronger acceptance is inferred from a cache hit or machine receipt.

## Blueprint integration and preserved history

The accepted metadata retains the original area action's title, statement, assumptions, selected witnesses and inherited condition. Its five genuine prerequisites are class-identification, trace-maslov, compact-stage-class-area, vertex-maslov-degree and stage-maslov-degree. The unused collared-Maslov-to-area edge is redirected to the existing actual-index action that consumes the native full-product sections and tangent readbacks. That index action retains its Open status and every field except this prerequisite addition.

The integration starts from fresh merged main, preserves every unrelated node and active contract, and preserves all frozen node positions and every surviving edge geometry. It runs the ordinary `blueprint/build.py` to regenerate the actual `blueprint/index.html`, including the full source, citation, reachability, DAG, history and frozen-layout checks. The [integration records](integration) preserve the exact candidate, application helpers and fresh-main compatibility checks. The candidate's historical pending evidence is not a final acceptance receipt; the live node digest is recomputed from the accepted evidence.

[checkpoint-history.md](checkpoint-history.md) preserves the previous README verbatim, including early failures and partial compiler progress. [source-review.md](source-review.md) preserves the original source review and its proof-repair addenda unchanged; its earlier pending gates are closed by the separate final review above. The first native review-workflow validation failure, run `48216843789`, executed no job; the corrected workflow changed only temporary-path initialization and preserved the original reader, proof sources, expectations and checks.

The final metadata integration was refreshed on `3dac6f5d1376b76c1bbabd500161e84c55743a29` to retain the newly accepted disc-equation-continuity action and its full evidence. The earlier reviewed application on `8464bfee` is preserved in [integration/attempt-8464](integration/attempt-8464) and immutable checkpoint `598a7740999d22bd83633ca814d7fd07e6260269`. The current integration records describe the refreshed result. The later `5f0fe04` source addition has identical metadata base blobs and lies outside the proof import closure, as recorded in [metadata-base-equivalence.json](integration/metadata-base-equivalence.json). The mathematical proof, original compiler evidence, inherited condition and final mathematical review are unchanged.
