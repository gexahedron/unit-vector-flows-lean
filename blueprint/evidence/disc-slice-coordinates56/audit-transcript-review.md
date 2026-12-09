# Independent audit transcript and packaged-contract review

**Decision: PASS for the audit-source/transcript and packaged Consumer
original-contract review described here.** This is separate from GitHub
API/artifact authentication, complete cache/dependency/output qualification,
and final publication compatibility.

Reviewer: `/root/decay_completion`. Date: 2026-12-08.
The reviewer did not author `Audit.lean` or `Consumer.lean`. The reviewer did
author `Decay.lean` and `Completion.lean`; this review checks the independent
audit's treatment of every origin, and does not claim independent mathematical
review of those two authored proofs.

The supplied evidence records run **48162644482**, attempt **1**, with PR head
`cc8ec0f35701915c9795da2633935cfa0233fdfa` and tested integration commit
`a4c2a140b8aa08f1e39e5627c024edc0bf956570`. These are distinct identities;
the bundle's `source_commit` field names the tested integration, while
`producer.PR_HEAD_SHA` identifies the reviewed proof head. Authentication of
these producer records remains the separate artifact/API review's scope.

## Exact bindings

| Reviewed input | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/DiscSliceCoordinates/Audit.lean` | `509b44b76b9bbf11e108d50286ba46de28e1002c64ee2b49a131fe2e820b6247` |
| Actual `run/logs/JainFirst.Unconditional.DiscSliceCoordinates.Audit.log` | `ea229a8f276ada4d8e0762b26fa41b6a4bac8e23c26b8957018b0edb1eba4b0b` |
| Packaged `JainFirst/Unconditional/DiscSliceCoordinates/Consumer.lean` | `f012c386e90bb039975179a9570fd7c2b49395952fca8e6e2ea3c16ffe5d187b` |
| Preserved `original-action.json` | `7f01229df9accff23737af7144a1aa78353fbfea9dc2420b7b17b319b82d3ea5` |

The original action's canonical digest is
`5eb306c3918ca6c7a4c1712c61b046f843023d4114fab3cabd3577e25394a62a`.
All eight packaged Lean sources equal the corresponding current-checkout
bytes and the blobs in the reviewed PR head. Their hashes, all 67 parsed
declaration rows, all 15 required-head records, receipt cross-checks, and
the bundle/strict-receipt hashes are preserved in
`audit-transcript-review.json`.

## Exhaustive audit result

| Actual implementation origin | Declarations | Private | Required public heads |
| --- | ---: | ---: | ---: |
| `InverseGeometry` | 10 | 4 | 4 |
| `Inverse` | 27 | 22 | 2 |
| `Decay` | 6 | 3 | 3 |
| `Completion` | 6 | 4 | 2 |
| `EndCoordinates` | 8 | 6 | 2 |
| `Main` | 8 | 4 | 1 |
| `Consumer` | 2 | 0 | 1 |
| **Total** | **67** | **43** | **15** |

Every nonempty line of the actual audit log was parsed: 67 declaration rows,
seven origin summaries and one final summary. Declaration names, origin
summaries and required public heads have no duplicates or omissions. Every
origin count and every final total agrees with the independently recomputed
rows.

There are **40 definitions and 27 theorems**. All 40 definitions are private
and have empty recursive-axiom sets. The three remaining private declarations
are theorems. All 27 theorems have exactly `propext`, `Classical.choice` and
`Quot.sound` as their recursive axioms. No other axiom occurs.

The 15 required heads are all exported, nonprivate **theorems** in their
specified actual origins. They exactly match the source-declared public
theorems in the seven implementation files. The audit checks their actual
`ConstantInfo` kinds and module ownership; it does not merely check that a
same-named declaration is visible.

## Why private and generated declarations are covered

`Audit.lean` imports every implementation origin both publicly and with
`import all`, checks that both import forms exist, and rejects duplicate or
missing origins. It scans the nonexporting environment's complete constants
table and selects declarations by their actual module index. The selection
does not filter by visibility, namespace prefix, declaration kind, or a
handwritten theorem list. Every selected declaration is passed to the
recursive axiom collector, with an error on any unapproved axiom.

The transcript visibly includes private notation/macro helpers, private
simplification theorems and `far_from_node`, as well as generated declarations
whose names lie outside the implementation namespace. Examples include
`JainFirst.NativeInterface.V2.BraneData.support.eq_1` in `InverseGeometry`
and `JainFirst.Pairwise.MixedStageCompatibleCoreMap.ofStrip.eq_1` in `Main`.
Those rows demonstrate the relevance of actual-origin enumeration.

The pinned Lean collector implementation was also inspected: `collectAxioms`
switches to the nonexporting environment and uses transitive type/value
dependencies in the checked kernel environment, with precomputed imported
axiom entries where available. Imported private declarations are available
through the audit's `import all`. The transcript's private theorem rows have
their nonempty standard-three-axiom results.

The supplied fresh receipts for both Audit and Consumer record exit code
zero, stable inputs and `-DwarningAsError=true`. Their recorded source and
log hashes match the actual packaged bytes checked here. This receipt
cross-check is narrower than independently authenticating the remote run or
qualifying every compiled dependency/output; those tasks belong to the cache
agent's separate artifact review.

## Packaged Consumer versus the original action

The fresh packaged Consumer was reread, not inferred from a prior working
copy. It chooses one positive `eta` and one positive `C` before the complete
ordinary carrier, all stages including the empty stage, every original
local-S face, all nodes, and all scales `0 < epsilon <= 1`.

It retains the original `W`, its uniform-frame packet, original weight,
ordinary stage/end data and same local packet. The distance premise uses the
literal original compactified preglue. The returned state has the original
row's `FaceConformalW1p` type, lies in `Q.region`, satisfies the full
compactified-map equality `Q.map b = w.map`, and has its original coordinate
value norm bounded by `C` times that physical distance. Small completed-source
norm is neither a premise nor a conclusion. No replacement weight, tube,
packet or supplied geometric conclusion has been added.

**The packaged Consumer matches the full preserved coordinate action.**
No manuscript edit is required by this lane. This review does not promote a
collar, corrected solution, uniform PDE inverse, compactification or the
complete Jain conjecture.

No Lean process was run and no proof source, action status or Git history was
changed during this review.
