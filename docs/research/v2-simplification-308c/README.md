# V2 simplification: current round 2 result

**Read [round2-report.md](round2-report.md) first.** It supersedes the first-pass coefficient recommendation and corrects the earlier workload claim. The original generic coefficient field and incident involutions remain on the selected route.

The active graph at audited main `14389c1bebb71335e2ad8bbecb51409c475c9fc8` has 791 nodes: 608 Proved, 172 Open and 11 Conditional. The corrected dependency proposal is **not applied**. Its 11 replacements remain conservatively Open; eight have implementations under validation and three still require geometric construction. Even after separate acceptance of all eight, the proposed Open count is 172, equal to the current count. The intermediate 171 estimate omitted the outgoing-family attachment and is superseded.

## Main deliverables

- [Complete round 2 report](round2-report.md): mathematical reduction, exact costs, external reuse, manuscript conventions and verification limits.
- [Corrected workload ledger](corrected-work-ledger-round2.md) and its [machine-readable data](corrected-work-ledger-round2.json).
- [Corrected dependency closure](corrected-closure-round2.json) and [reproduction script](compute_corrected_ledger_round2.py). These are review artifacts, not active tracker updates.
- [Comparison analysis](comparison-reduction-round2.md) and [local geometry / upstream reuse analysis](local-geometry-reuse-round2.md).
- [Initial second-pass workload audit](open-work-audit-round2.md), preserved with its intermediate findings.
- The proposed [revised manuscript source](manuscript/s2_flows_bridgeless_graphs.tex) and [PDF](manuscript/s2_flows_bridgeless_graphs.pdf); the build record is in [evidence/paper-round2/build-status.json](evidence/paper-round2/build-status.json).

## Independent native contributions

| Contribution | Initial durable source | Acceptance scope |
| --- | --- | --- |
| [PR 175](https://github.com/gexahedron/unit-vector-flows-lean/pull/175): native one-diagonal adapter | `ae6f8e832e3da98ed303e1b5f614bc92126a03e5` | One actual diagonal implies zero native count; geometric diagonal remains an input. |
| [PR 176](https://github.com/gexahedron/unit-vector-flows-lean/pull/176): original autonomous weights | `c99fab0c7ac2a21653b6554b9134e0090fd8e96f` | Exact signed native class and weight under the autonomous continuation embedding. |
| [PR 177](https://github.com/gexahedron/unit-vector-flows-lean/pull/177): stationary node normalization | `5615d6149bb1f6f5fc926b5993195b289508a226` | Original preglue, strip quotient, class, weight and rooted two-component Face carrier. |

Source review does not replace fresh compilation and exhaustive recursive axiom audits. The PRs remain draft until their full acceptance evidence is available. The first local native check failed without a Lean diagnostic; the compact attempt was interrupted in an existing dependency before either owned root. [Normalized public evidence](evidence/public/README.md) records these outcomes and the successful eight-root hosted check. Complete raw logs remain local and at the original CI runs after automatic publication review rejected their operational metadata. No new geometric action is advertised as closed.

## Historical and optional material

The complete **UNAPPLIED FIRST PROPOSAL** is [preserved at checkpoint 3028b542](https://github.com/gexahedron/unit-vector-flows-lean/blob/3028b54266ca95cc3b4d7a08a6e5acc3b6dddb7e/docs/research/v2-simplification-308c/blueprint-migration.json). Its original 174-to-192 Open calculation is retained for audit. It must not be used to overwrite current peer work. `round2-checkpoint.md` records its durable recovery and the earlier compiler evidence.

The original `simplification-report.md`, `formal-reuse-review.md`, `math-simplification-review.md` and `paper-conventions-review.md` are stamped as historical reviews. Their proposed universal-coefficient and fixed-F2(t) route is not adopted. Optional rational Lean modules and compiler diagnostics remain preserved. The complete eight-module hosted check has now passed, including those optional roots; they are still unnecessary to the selected route. Expanded node and block-gauge wrappers are retained under `source-proposals/` and `optional-block-gauge-attachment.lean.txt` as explicitly unchecked research.

The reduction keeps the weaker kernel–image condition and one-sided counted operator homotopies. It does not assert existence of all remaining count witnesses or a completed formal proof of Jain’s conjecture.
