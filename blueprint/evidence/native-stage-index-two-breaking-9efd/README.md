# Proper-stage concentration-free index-two breaking

This contribution addresses exactly
`ordinary-low-dimensional-compactification--stage-index-two-breaking`:
**Break concentration-free proper-stage index-two sequences**.
Its implementation is in
`JainFirst/Unconditional/NativeStageIndexTwoBreaking/`, with the independent
consumer in `Consumer.lean` and exhaustive axiom audit in `Audit.lean`.

## Mathematical contract

Keep the original ordinary family `P`, retained `StageWeight`, regularity
of its retained sections, and a proper stage `s ≠ ∅`. Let `u` be a sequence
of nonstationary strips with fixed full exterior chords whose actual
retained selected-section derivatives all have index two. Supply any
already selected ordered profiles `p`, their number `N`, original
subsequence `σ`, and centres `c`. Assume their concentration sets are empty.
The supplied data satisfy the full `OrderedLevelsAlong` condition,
including the strictly increasing subsequence, principal-level convergence,
ordered centres, and exhaustion of the original sequence.

The theorem constructs a `BrokenStrip` with the original exterior chords
and exactly `N` levels. Every level has the full input and output chord of
its original selected profile and is heterogeneously equal to that
profile's actual strip. The original sequence along `σ` converges without
bubbles using literally the original centres `c`. This includes local
value convergence, every real chart derivative on closed-strip compact
windows, total original energy, and eventual integral relative class.

There is exactly one level of retained index two, or exactly two levels
of retained index one. In the two-level case, each resulting point is
isolated in the original native translation quotient of its own chords.
The source energy bound, nonempty profile family, profile nonstationarity,
index sum, level count, resulting broken-strip convergence, and isolation
are conclusions of the construction, rather than extra inputs to its consumer.

## Proof and reduction to existing results

`fixedIndex_source_energy_eq` in `Index.lean` (in the shared namespace
`JainFirst.Unconditional.NativeStageIndexTwoBreaking`) uses the published
fixed-index energy identity for the same retained sections and full ends.
It supplies a uniform bound without an additional energy hypothesis.

`profile_index_two_data` combines the existing endpoint-matching theorem,
the no-bubble energy conservation theorem, and the proper-stage relative
energy/index defect identity. Their combination proves

\[
\sum_{i=1}^{N}\operatorname{ind}(D_{p_i})=2.
\]

Empty concentrations imply each selected profile is nonstationary.
Retained regularity and the nonzero translation vector give
`1 ≤ ind(D_{p_i})`. Positive integral summands with total two give precisely
the one-level and two-level alternatives, with the stated individual
indices.

`exists_retainedProfileBreaking` constructs the chain from the original
matched full chords. It retargets each actual strip only along those chord
equalities and retains an explicit heterogeneous equality to the original
strip. The existing smooth-profile convergence and no-bubble conservation
results provide the convergence, energy, and class clauses. This geometric
constructor applies to every ordinary stage, including the empty stage;
its index classification remains the separate proper-stage theorem.

`RetainedProfileBreaking.level_index_eq` transports the actual derivative
index using full chord equalities and actual-strip equality. Equality of
physical maps alone would not justify equality of selected analytic
sections, so the stronger identity is retained throughout. Finally,
`exists_indexTwo_retained_breaking` applies the published index-one
isolation theorem to the actual chain levels in their original quotients.

The independent theorem
`Consumer.original_action_on_arbitrary_retained_profiles` states the
complete original action explicitly, including the same subsequence and
centres. It requires no constructed breaking, assumed index-additivity,
convergence conclusion, or isolation premise.

## Relation to the manuscript

The reviewed text is §3 of
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA256
`f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.
The independent original-contract review found this concentration-free
proper-stage branch consistent with the manuscript. No manuscript edit is
required for this action.

This theorem supplies the strip-level breaking classification. The native
building readback, bubble/disc branches, base-stage and trine index
classifications, topology of the full compactification, and boundary
collars have separate blueprint actions. This contribution does not close
those actions or establish the final unconditional Jain theorem.

## Validation record

Immutable current mathematical source:
`c01b7b6b7ed6022a1bd48ae4390e7e15d7624952`.
Pull request: <https://github.com/gexahedron/unit-vector-flows-lean/pull/98>.

The complete original action is accepted after strict compilation,
exhaustive axiom auditing, independent authentication of the downloaded
artifacts, and independent original-contract review. The separate
[final acceptance record](final-acceptance.json) binds those reviews.

The successful execution is [run 47916819084, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47916819084),
job `146968862689`, with helper `c2ad687068aa2b8ced1dea1a15a63220c2e84424`
and actual executed workflow commit
`2c9807137ef86955d8344353cf66a336d29735d3`. The helper checks out and
validates the separate mathematical source commit above.

All five owned modules and three prerequisites passed freshly with
`-j1 -M8192 -DwarningAsError=true`. The complete actual project closure has
2,091 modules; 2,083 inherited modules were authenticated against original
checkpoint receipts, source/configuration/import identities, logs and all
required output bytes. No owned result was inherited from a failed attempt.
The independent receiver checked all eight fresh raw receipts and logs,
all 48 fresh output parts, and the 80 required original exported members.
A separate reviewer authenticated the provider/run/workflow identities and
all 1,810 members of the selected original shards.

The exhaustive audit covers 40 declarations across four actual origins:

| Origin | Declarations | Private | Required exported heads |
| --- | ---: | ---: | ---: |
| Index | 8 | 6 | 2 |
| Profiles | 28 | 2 | 3 |
| Main | 3 | 1 | 2 |
| Consumer | 1 | 0 | 1 |
| Total | 40 | 9 | 8 |

This includes the seven public theorems, the retained-profile structure,
both explicitly named private lemmas, and all 30 generated declarations,
projections and auxiliaries. The actual recursive axiom union is exactly
`propext`, `Classical.choice`, and `Quot.sound`.

The original hosted report retains its historical external-review-pending
status verbatim. Later external acceptance is recorded separately, so none
of the producer's original evidence has been relabelled.

| Evidence | Contents |
| --- | --- |
| [Original-contract and raw acceptance](original-contract-and-raw-acceptance.json) | Mathematical scope, original witnesses, manuscript review and final independent verdict |
| [External provider/artifact review](external-provider-artifact-review.json) | Exact run, workflow, archive and member authentication |
| [Independent receiver](receiver-verification.json) | Original receipts, complete logs, all 48 outputs and exhaustive audit |
| [Original hosted verification](independent-verification.json) | Unmodified source/configuration/input/output checks |
| [Complete declaration inventory](independent-declaration-inventory.json) | Every actual originating declaration, including private and generated declarations |
| [Persisted raw compiler records](raw-fresh-records.json) | Byte-for-byte receipts and all eight compiler logs stored in this directory |
| [Complete input compatibility](complete-input-compatibility.json) | All 2,091 project-source hashes/imports and the three configuration pins compared with concurrent main changes |

The integration retains the newer ordinary-slice, native-convergence and
breaking-face work. Their added or modified Lean files are outside this
proof's actual accepted import closure; the complete input comparison and
subsequent compatibility supplements record that fact. The five owned
sources and manifest remain exactly the accepted Git blobs.

The validation manifest is
`ci/lean/contributions/stage-index-two-breaking-20261207-9efd.json`.
It lists the four implementation/consumer roots and the separate audit
root. The audit enumerates all declarations by their four actual module
origins, including private and generated declarations, and checks eight
required exported heads with their exact declaration kinds and owners.
Only `propext`, `Classical.choice`, and `Quot.sound` are allowed recursively.

Four earlier focused runs remain accurately recorded as failed attempts:

- Run `47907841112`, source `9698aa63db03bef4b286a1239426c44e4dc1582a`:
  three prerequisites passed; finite-index normalization and namespace
  qualifications in the owned sources needed correction.
- Run `47910461319`, source `1b96350b3bc6423142b3aafe9adf8621c9976cec`:
  the three prerequisites and `Index` passed; `Profiles` needed explicit
  coordinate-function equality and complete jet-goal conversion.

- Run `47912148602`, source `45624d2f427af6338677828c61915f1032aa610b`:
  the three prerequisites, `Index`, and `Profiles` passed; `Main` needed
  explicit singleton-notation disambiguation, also applied to `Consumer`.

- Run `47914249660`, source `9c706ccee7badf75ff0686f3cfc9839e5ee3d97b`:
  the three prerequisites, `Index`, and `Profiles` passed; the last isolation
  step in `Main` needed an explicitly typed derivative/linearization equality.

All repair sets passed independent source review. All public theorem
statements, hypotheses, selected witnesses, and conclusions were preserved.
None of the failed runs grants mathematical acceptance.
