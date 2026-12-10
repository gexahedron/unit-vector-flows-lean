# Independent receiver-source review: homotopy end-breaking preglue

Date: 2026-12-10  
Reviewer: paper_gap_audit subagent, independent of the receiver author.

## Decision and scope

**PASS for receiver source design after the Raw-substring correction below.**
The receiver has not yet been executed against a successful producer artifact.
This is not proof acceptance or an executed evidence-verification result.

Reviewed receiver: `tools/lean/homotopy_end_preglue_receive_158e49.py`  
Git blob: `ffd009922522dd686fbc5935fed354b19d3144db`  
SHA256: `87d83bb7b2078d2084fdd5b1892cd8709dc4a984131b4bcd8dd33c40556b4c6b`

The associated read-only workflow and literal request template were also read:
workflow blob `5b0095c41c6b0f531fd41a04f36006c8e9d128cf`,
request-template blob `2587c38f0479532c473582a8a45af22f622590dd`.
The unpinned request intentionally fails the required positive-ID, source-hash and artifact-hash checks.

## Audit-schema correspondence

The receiver matches the revised Audit.lean output, including:

- Exactly two owned implementation origins and 21 mandatory exported heads with original declaration kinds.
- Exhaustive reconciliation of every actual-origin declaration against origin totals, exported-type rows, definition-body rows, and recursive axiom unions.
- Nine inherited original-contract heads: eight from ContinuationBreakingPreglue.Main and BreakingPreglues from ClassesMoving. Exactly five of the nine have definition bodies.
- A raw-expression root for every exported type, every owned definition body, every inherited type, and all five inherited definition bodies.
- Equality between the audit completion counts and observed complete rows, with every emitted DAG node reachable from a recorded root.
- A single final completion marker; missing, repeated, unknown, hidden, or post-completion audit records fail.
- Complete public-type and definition-body strings without pretty-printer ellipses, retained alongside lossless raw expressions.

The expression-DAG checker follows the serializer's actual JSON fields.
It checks contiguous postorder IDs, backward child references, all serialized constructor shapes,
closed roots under de Bruijn binders, permitted metadata forms, and absence of unresolved expression
or universe metavariables. It computes structural expression hashes without expanding shared trees.

The terminal-type and definition-body checks fit the reviewed Lean source:
the terminal theorem ends in PaperHomotopyEndBreakingPreglues and does not take that target
or either complete preglue certificate as a premise; the paper definition's body is the original
BreakingPreglues; that original body contains both existential full-certificate branches.
Both generic tail theorems retain their existential original certificates.
These structural checks support, and do not replace, independent reading of the complete actual types.

## Primary Lean API checks

The reviewer checked the pinned Lean v4.36.0 primary sources:

- [Init/Prelude.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Prelude.lean):
  Syntax.Preresolved.decl carries a Name and List String, matching the receiver's syntax decoder.
  SourceInfo and Substring.Raw field shapes also match the audit serializer.
- [Lean/Meta/Structure.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Meta/Structure.lean):
  safe Prop-valued structure projections are theorem declarations. The six required tail projections
  therefore have the correct expected kind.
- [Lean/Util/CollectAxioms.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Util/CollectAxioms.lean):
  collectAxioms switches to the private environment internally. The original audit's calls include
  private/generated owned declarations and their recursive dependencies.

## Required correction and exact verification

The first receiver imposed ordered, in-bounds UTF-8 positions on Substring.Raw.
That is an additional invariant which Lean's Raw representation does not have; its primary
documentation explicitly permits invalid positions. Such metadata does not affect a mathematical
proof's validity and must remain losslessly representable.

The accepted receiver validates the raw string and two natural-number strings without imposing
that absent order/bound invariant. It preserves the original raw coordinates. No path,
archive, source-hash, compiler-receipt or axiom check depends on those syntax-metadata bounds.

The revised blob was fetched independently, its SHA256 recomputed, and its exact delta compared
with the first blob. The only change is the removal of that extra bound/order check, replacement
with the two independent natural-number validations, and the explanatory comment.

## Evidence binding and acceptance limits

The source reviewed includes fixed provider/run/attempt/source/workflow and artifact-digest checks;
exact source/configuration/control pins; complete project-source inventory comparison;
three fresh owned-root receipts and all 18 output facets; preceding fresh owned-import reuse;
stable inherited import-byte records; and the original source-qualified donor receipt.
The artifact's source is treated as bytes. The one reused bootstrap reader is loaded only from
the hash-checked trusted checkout.

The receiver preserves original provider metadata, the original ZIP and complete audit/readable
views. Its report explicitly stops at evidence integrity plus complete contract readback.
It does not replay omitted dependency binaries, change a blueprint status, or claim mathematical
interpretation has been accepted.

Fresh producer success, literal independently observed provider pins, receiver syntax/execution,
and independent interpretation of the resulting complete actual contract views remain pending.
