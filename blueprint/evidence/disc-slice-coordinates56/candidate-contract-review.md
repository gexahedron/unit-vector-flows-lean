# Candidate source and original-contract review

## Decision, identity, and independence

**SOURCE-ONLY PASS for candidate
`cc8ec0f35701915c9795da2633935cfa0233fdfa`. The current scoped CI, fresh
eight-root checks, exhaustive axiom audit, and executed-artifact acceptance
remain pending.**

Reviewer: the separate `paper_gap_audit` subagent, 8 December 2026.
This review covers the peer-authored implementations in `Decay.lean`,
`Completion.lean`, `EndCoordinates.lean`, and `Main.lean`, and compares the
full public result with the preserved original action. All eight current
Lean files were verified against the candidate's actual Git tree object
IDs before hashing. No proof file was edited, no Lean process was started,
and no commit or promotion was performed by this review.

The reviewer authored `InverseGeometry.lean`, `Inverse.lean`,
`Consumer.lean`, and `Audit.lean`. Their hashes below bind the complete
candidate, but this record does not claim independent implementation review
of those four files. The consumer is used as the expanded statement-fit
check. Independent review of the inverse and consumer implementation is
recorded separately by the decay/completion agent.

## Exact source hashes

Paths in this table are relative to
`JainFirst/Unconditional/DiscSliceCoordinates/`.

| File | Review provenance | SHA256 |
| --- | --- | --- |
| `InverseGeometry.lean` | Reviewer-authored; snapshot binding only | `a538655228bdc2a906bc7fe877511cbd1c976277b3081ee51dc3c20f7b198530` |
| `Inverse.lean` | Reviewer-authored; snapshot binding only | `796d1988af5a4d327a644d83d93ceabf60d8b1fde0fdd269def002bcda06e721` |
| `Decay.lean` | Independent source review | `3a40ab2da1612739a2da22d338cec6cf783bfb83de76bf3f1ccd35456cd07ab6` |
| `Completion.lean` | Independent source review | `1688879679ea0f4feceb403f47f8774599866f31c3a4a205953c605755c8b6af` |
| `EndCoordinates.lean` | Independent source review | `3fd4d26cc44a600fb4cb062cd0e323d252e8df698039421347379df42e90228c` |
| `Main.lean` | Independent source and original-contract review | `fa46557f8bd7564beff46dd69aac33ff0750bc70948d8c515da6eae492d279db` |
| `Consumer.lean` | Reviewer-authored expanded statement-fit check | `f012c386e90bb039975179a9570fd7c2b49395952fca8e6e2ea3c16ffe5d187b` |
| `Audit.lean` | Reviewer-authored; snapshot binding only | `509b44b76b9bbf11e108d50286ba46de28e1002c64ee2b49a131fe2e820b6247` |

The preserved `original-action.json` has file SHA256
`7f01229df9accff23737af7144a1aa78353fbfea9dc2420b7b17b319b82d3ea5`.
Its canonical original-node digest, using the blueprint's sorted-key JSON
convention, is
`5eb306c3918ca6c7a4c1712c61b046f843023d4114fab3cabd3577e25394a62a`.
The initial `contract.md` has file SHA256
`d855725ccfadbb172fc2f44588ffa19814e92fa8f6bb143e5622615f2fb017d0`.

## Original mathematical obligation and public result

The reviewed action is exactly
`collar-coverage--disc-slice-coordinates`: recover coordinates in the actual
completed source and original coordinate region of the retained disc-face
preglue for every sufficiently close same-ended native strip, with a
uniform physical tolerance and a uniform bound on the supremum of
coordinate values. The recorded assumptions retain the same W, original
full ends and positive weight, exact boundary traces, and the original
ordinary/local-S end estimates. Small source norm is neither a premise nor
a conclusion.

The public result `exists_joint_original_coordinates` and its expanded
consumer meet that obligation as follows.

| Original requirement | Candidate statement or construction |
| --- | --- |
| One positive physical tolerance and one value bound | `eta` precedes both universal carrier clauses; the consumer also places positive `C = U.bound` before them. |
| Complete ordinary face carrier | Quantification over every `Finset E` and every `RetainedOrdinaryDiscCarrier P stage`, with no nonempty-stage restriction. |
| Complete original local-S carrier | Quantification over every `RetainedOriginalTrineDiscCarrier F aL`, with its original chord, side and marked face. |
| Uniform sufficiently small scale range | Every node and every scale satisfying `0 < epsilon` and `epsilon <= 1`; the upper bound and tolerance do not depend on the face or node. |
| Original full ends | The strip type is `Strip (P.data stage) c.1 c.1` or `Strip (F.data aL) j.1 j.1`, preserving complete chord objects. |
| Actual physical distance from the preglue | Both the premise and final bound use `ordinaryPreglue` or `TrineFace.preglue` directly as continuous maps on the compactified square. |
| Actual original completed source | The returned type is the literal `FaceConformalW1p` at the same side, node, scale, weight and `Q.native.chart.planes`. |
| Original region and literal map | The conclusion is `b in Q.region` and `Q.map b = w.map` for that same `W.ordinaryMeasured` or `W.trineMeasured` section. |
| Supremum value bound | The bound is on `Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b)`, the original physical value reader, by `U.bound * dist w.map originalPreglue`. |
| No completed-source-norm smallness | No hypothesis or conclusion bounds the completed conformal source norm by a small number. |

The hypotheses `W`, `U`, `StageWeight`, and `OriginalLocalPacket` are the
retained selected data and established uniform-frame/end-estimate inputs
named in the action. No hypothesis supplies the requested source state,
assumes a global inverse coordinate field, or assumes the completed-source
membership being constructed.

## Independent source review

### Actual ambient decay

`Decay.lean` obtains the same packet's end-decay rate above the unchanged
weight, including the empty ordinary stage. Each original preglue equals
its original full chord outside a compact longitudinal window. Equality
holds on a neighbourhood within the closed strip, so the proof correctly
transfers iterated derivatives, not merely point values. The resulting
ambient displacement has value and first-derivative decay.

For local-S the rate is chosen strictly between the retained weight and
the retained packet's gap. The constant-chord simplification is derived
from the original local-S Hamiltonian datum; it does not replace the full
chord appearing in the theorem statement. The preglue is never assumed to
be a Floer solution. The explicit function-subtraction rewrites added
during elaboration preserve the same displacement and derivatives.

### Late inverse identification and first jets

`Completion.lean`'s compact-readback transfer uses the existing finite
inverse only on sufficiently late tails. Both the reader and the already
recovered field lie in the same original tube ball and map to the same
native point. Original fibre injectivity therefore identifies their
values. Equality on an open tail neighbourhood identifies their
closed-strip first derivatives. Applying the existing compact first-jet
chain estimate transfers the ambient exponential decay to the actual
coordinate field.

`EndCoordinates.lean` instantiates this argument with the actual ordinary
and trine finite-feature maps, original transports, and literal compact
tubes. The finite-feature inverse radius, background derivative bound and
tail cutoff may depend on the fixed row and strip. They are used only for
integrability at the original weight; no such dependence enters the
uniform physical tolerance or final value constant. The operator-norm
scope resolves the same matrix norm used by the existing feature-map
estimates and introduces no alternate tube or weight.

### Exact traces and completion

`Main.lean` chooses

```text
eta = min etaO (min etaT (rB / (U.bound + 1))).
```

For physical distance `d < eta`, the radius `r = U.bound * d` is
nonnegative and satisfies `r < rB < W.radius`. The established exact
boundary-trace iff theorem consequently applies to this same coordinate
field. The native strip's original boundary conditions give membership in
the original brane supports, and hence the field lies in the original
trace planes.

The generic completion theorem applies
`SpatialStripDecayingState.exists_regional_state_of_exp_decay` at the
original positive weight with a strictly larger decay rate. It transports
the resulting state through the existing `Q.sourceEquiv`, proves
membership in the original region, and recovers the whole compactified
map through the original smooth-representative theorem. Its value norm
estimate uses the original reader on the closed strip.

The two final `Main.lean` repairs in this candidate explicitly calculate
the equality between the zero tube map and the original preglue in the
value bound, and qualify the existing
`StageRegularity.mixedStageCompatibleCoreMap_map_mem_boundaryBrane`
theorem. These repairs preserve the exact centre, selected row, and
boundary supports. They introduce no additional mathematical hypothesis.

## Paper correspondence and remaining acceptance

No mismatch with the preserved original action or its recorded assumptions
was found. This is the coordinate-construction ingredient for the geometric
gluing and boundary description used around `eq:pair-square` in the current
manuscript. The proof reduces weighted-source membership to the existing
decaying-state theorem and retains the actual paper-side face data. No
manuscript amendment is required for this ingredient.

This review does not assert construction of a corrected solution, a uniform
PDE right inverse, a collar, an arbitrary-building compactification, or a
complete unconditional proof of Jain's conjecture. The separately recorded
disc-norm obstruction and rooted-building repair are not premises of this
coordinate construction.

Final acceptance still requires the current candidate's actual hosted
result: all eight owned roots freshly elaborated with warnings as errors,
the executed exhaustive audit of all seven implementation origins and
fifteen required public heads (including private/generated declarations in
the actual-origin inventory), only the standard three recursive axioms,
and independent verification of the full executed artifact and publication
compatibility. A successful incremental prerequisite build or this
source-only PASS does not replace those checks. Any subsequent source
diagnostic or edit requires rechecking the affected candidate hashes before
this record can support final acceptance.
