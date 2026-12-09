# Disc-slice coordinate cross-review

## Review status and provenance

**Source-only original-contract review: PASS. Compilation, exhaustive
recursive-axiom audit, and executed artifact verification remain pending.**

Reviewer: the separate `paper_gap_audit` subagent, reviewing the source in
`/tmp/jain-gap56` on 8 December 2026. The checkout HEAD was
`5991d8ae03c60440e4ed0150a28ec1eaec3ef392`. `Main.lean` and `Consumer.lean`
included their subsequent namespace fixes, so the exact file hashes below,
rather than that commit alone, identify this review snapshot.

This is a cross-review of `Decay.lean`, `Completion.lean`,
`EndCoordinates.lean`, and `Main.lean`, which were implemented by other
agents. The reviewer implemented `InverseGeometry.lean` and `Inverse.lean`;
this record does not claim independent review of those two implementations.
The reviewer also wrote the expanded `Consumer.lean` and the audit harness.
The consumer was checked against the preserved action as an explicit
statement-fit check; its authorship is disclosed and is not represented as
independent implementation review. The separate decay/completion agent
reviewed the inverse implementation and consumer namespace use.

## Exact source snapshot

All Lean paths below are relative to
`JainFirst/Unconditional/DiscSliceCoordinates/`.

| Source | SHA256 |
| --- | --- |
| `Decay.lean` | `2619139e1145f28c5389d5c556b11cac9b22f3b66a781492c1a88400cc372538` |
| `Completion.lean` | `d82ee217ed9e01b64fd0d9b33368841b6fd33e55df0af591d7721e6cd951988a` |
| `EndCoordinates.lean` | `0359b578892c6ccfa513ad2880a52b5552d8198ac3ed543ececbeaea011d44c6` |
| `Main.lean` | `c61070d97f9abb6fa3dcf9dc5cbd50a4bb3fb1f9340314a97211e24f70d5b5be` |
| `Consumer.lean` | `f012c386e90bb039975179a9570fd7c2b49395952fca8e6e2ea3c16ffe5d187b` |

Preserved contract material, relative to this evidence directory:

| Contract record | SHA256 |
| --- | --- |
| `original-action.json` | `7f01229df9accff23737af7144a1aa78353fbfea9dc2420b7b17b319b82d3ea5` |
| `contract.md` | `d855725ccfadbb172fc2f44588ffa19814e92fa8f6bb143e5622615f2fb017d0` |

## Original-contract findings

The public conclusion in `exists_joint_original_coordinates` has one
positive physical tolerance before both full carrier clauses. The ordinary
clause quantifies every `Finset E`, including the empty stage, every
`RetainedOrdinaryDiscCarrier P` member, every node, and every positive scale
at most one. The local-S clause quantifies every original retained trine
face with the same node and scale scope. Thus the fixed upper scale bound
is uniform and the physical tolerance is not selected anew for each row.

Both clauses retain the complete original chord objects as the two ends of
the native strip. The distance premise and final bound use the actual
`ordinaryPreglue` and `TrineFace.preglue`, respectively. The returned state
has exactly the type `FaceConformalW1p` at that same side, node, scale,
original weight, and original trace planes. Its region and map belong to
that same `W.ordinaryMeasured` or `W.trineMeasured` section. The statement
asserts equality of the literal compactified maps, rather than only local
agreement or equality of representatives in a quotient.

The bound is the supremum of the original physical coordinate values,
expressed using `Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)`.
The consumer places the positive constant before both carrier clauses and
chooses the existing `U.bound`. There is no small completed-source-norm
premise or conclusion. The state, tube, selected transport, weight, branes,
marked face, and measured section are not reselected by the assembly.

## Mathematical argument reviewed

1. `Decay.lean` uses literal equality of each preglue to its original full
   Hamiltonian chord on both complete tails. Eventual equality within the
   closed strip transfers the actual iterated derivatives, and the
   existing first-jet decay theorem then bounds the ambient difference.
   This argument does not assume that the preglue solves the equation.
   Ordinary rates come from `exists_same_packet_ordinary_three_end_rates`,
   which includes the empty-stage case through the retained original
   local packet. The local-S rate lies strictly between the original
   weight and the original packet's end gap. No replacement weight is
   introduced.

2. `coordinate_firstJet_decay_of_compact_readback` requires the existing
   finite-feature inverse only on sufficiently late tails. Its recovered
   values and the previously constructed field both lie in the unchanged
   tube's original ball and recover the same point. Original fibre
   injectivity therefore identifies them. Equality on an open tail
   neighbourhood identifies the actual closed-strip derivatives as well.
   The compact readback chain estimate then transfers ambient first-jet
   decay. The tail cutoff and derivative constant may depend on the fixed
   row and strip, which is sufficient for weighted membership and does not
   weaken the uniform physical-value conclusion.

3. `EndCoordinates.lean` instantiates that transfer with the literal
   ordinary and trine feature maps, their existing compact-feature
   inverses, and their original compact tubes. The backgrounds only give
   fixed-row derivative bounds. There is no global, scale-dependent
   inverse-tolerance premise added to the main statement.

4. `Main.lean` chooses
   `min etaO (min etaT (rB / (U.bound + 1)))` before all faces and scales.
   If the physical distance is `d`, then `r = U.bound * d` is nonnegative
   and satisfies `r < rB < W.radius`. The accepted exact boundary-trace
   iff theorem therefore applies directly to the same recovered
   coordinate field. The actual native strip's lower and upper boundary
   conditions supply the required original brane membership.

5. `exists_conformal_state_of_exp_decay` applies the existing
   `SpatialStripDecayingState.exists_regional_state_of_exp_decay` to that
   smooth field, its exact trace planes, its value bound, and a first-jet
   decay rate strictly greater than the unchanged weight. It transports
   the resulting state using the original `Q.sourceEquiv`, proves
   membership in the original `Q.region`, and uses the existing
   smooth-representative theorem to recover the whole compactified map.
   The final supremum bound is proved from the original reader's values
   on the closed strip.

## Corrections and remaining verification

Source review found two namespace omissions: `Main.lean` needed
`DiscNonlinear.TrineFace` for `FaceConformalW1p`, and `Consumer.lean`
needed `NativeBaseStage` for `OriginalLocalPacket`. Both are included in
the hashed snapshot above. No change to a mathematical statement was
needed.

No mismatch with the preserved original action was found. This is the
coordinate and completed-source ingredient for the manuscript's geometric
gluing argument around `eq:pair-square`; this record does not assert that
the corrected solution, a uniform PDE right inverse, collar coverage, or
the complete Jain conjecture formalization has been proved. The separately
recorded norm obstruction and rooted-building encoding repair are not
premises of this coordinate construction. No manuscript edit is required
for this lane on the reviewed source argument.

The reviewer did not start a Lean process. The sole compiler owner must
still establish fresh warning-as-error compilation of the exact source
snapshot, execution of the seven-origin exhaustive standard-three-axiom
audit, and verification of the resulting build artifacts. This source-only
PASS is not a build receipt or final acceptance record.
