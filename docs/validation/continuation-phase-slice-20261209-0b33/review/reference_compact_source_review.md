# Static review: original reference and compact phase consumers

Review date: 2026-12-09.
Reviewer: claims_review, at the parent agent's request.
Verdict: no mathematical contract drift or definite API error found in the two reviewed consumer modules. This is a source review, not compiler acceptance or acceptance of the complete phase-slice action.

## Exact source binding

Both local files were read in full. Their Git blob identities were independently calculated with `git hash-object` and matched files fetched from parent commit `8e4387faff138bb0e49f86b512a3f37aca1b938e`.

| Module | Git blob | SHA-256 |
| --- | --- | --- |
| [ReferencePhase.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/8e4387faff138bb0e49f86b512a3f37aca1b938e/JainFirst/Unconditional/ContinuationPhysicalPhase/ReferencePhase.lean) | `18b4ad6d9090ff615c3f3377696cfaf7c6f26e9f` | `4c9c63ce781fe00576655bc9d887515328119a9b55a041cdf7458feb99783f8c` |
| [CompactPhase.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/8e4387faff138bb0e49f86b512a3f37aca1b938e/JainFirst/Unconditional/ContinuationPhysicalPhase/CompactPhase.lean) | `d5b5801b6d6e1ae289e3eeba1bdce60fe8a90953` | `3861e29b2a34c6332faf8b74e37cff16a315e7f983a89a75f702beb367ce4d50` |

The review compared these consumers with the original `continuation-maps--breaking-phase-slice` catalogue action. The extracted action object, including its Open status, original statement, assumptions and prerequisite, has sorted compact JSON SHA-256 `a907a1ff0683e74b082be337ddba7db2815eeaac760d11f3cdfecb4ec66d930f`. It was read from the surviving original catalogue in the upstream continuity checkout.

The reviewer authored disjoint support and moving modules during this session. Those authored modules are outside this independent consumer review. This document does not replace independent acceptance of the complete proof packet.

## Contract assessment

### One fixed physical reference

`OriginalReferencePhase` is indexed by the original autonomous strip `u`, the supplied spatial tube `S`, its original weight and trace planes, and one fixed signed reference shift. Its chart source is exactly `openStrip × ball 0 S.radius`; its chart map is exactly `augmentedTube S`. The construction does not introduce another tube, a smaller radius, a changed endpoint, or a new weighted source.

The actual compact constructors obtain this data from a neck of their supplied `NegativeCompactFrames` or `PositiveCompactFrames` value. The reference neck and component window are chosen once. The later-neck comparison uses the same fixed anchor and reference phase.

### Intrinsic physical covector and its normalization

The smoothness field concerns a section of the actual cotangent bundle along `stripMap u.map`. It is not merely smoothness of its scalar contraction with the translation derivative. The covector is the test cutoff times the fixed model covector composed with the prescribed reference tube frame.

`covector_compact_interior` derives compact support and containment in the open strip from that same test. `covector_normalized` reads the stored normalization as the exact integral of the physical covector against the native longitudinal derivative. The cutoff is included once. The constructions supply these properties from the reference-tube results rather than adding them as hypotheses about the end component.

### Continuous phase near the original map

The phase uses the same augmented inverse chart on the fixed support. The domain is open in the compact-open map topology, contains the original component, and the phase is continuous there and zero at that component. It is appropriate that the theorem is continuity on this open domain rather than global continuity of a partial inverse.

The inspected definitions of `physicalPhaseDomain`, `physicalPhase` and `shiftedPhysicalMap` agree with this interpretation. The passage from compactified maps to physical maps is the existing continuous shift operation. Compact support in the open strip explains the compatibility of the unrestricted normalization integral with the restricted-strip integral used in the phase.

### Correct signs and entire coordinate region

The negative consumer uses shift parameter `R`, so evaluation is at `z - (R,0)`. The positive consumer uses `-R`, so evaluation is at `z + (R,0)`. These match the original negative and positive preglue formulas. The reference shifts have the same respective signs.

The pullback theorem quantifies over every completed state in the original current tube region. Its premise is the exact whole-ball tube comparison; it does not replace nonlinear equality by agreement of the centre or first derivative. Equality of current and reference radii follows from their unchanged shared coefficient radius. The explicit isometry preserves that full ball.

### Original source and gauges

The scalar functional acts on the exact `StripW1p δ planes 4` source of the current original frame. The same value of `δ` is used throughout. Nonzeroness and codimension one do not assert that the global translation vector belongs to the weighted source; the underlying support argument constructs an honest compact interior state.

The closed kernel and one-dimensional quotient are the kernel and quotient of this actual functional. No operator inverse for the Floer equation, uniform right-inverse bound, or later gluing conclusion is asserted.

Dual-norm continuity is stated through any supplied continuous weighted source gauge on the late ray. This permits the equation's own original gauge to be restricted literally by the existing `pullbackParameters` construction; its `pullbackParameters_gauge` identity is reflexive and preserves the six original coefficient fields.

## API inspection

No definite API mismatch was found by static inspection. In particular, `SpatialStripTube.map_zero` followed by the unconditional `compactTube_pullback` has the type used by `centre_tube`. The signed point identities convert the reference normalizations and cotangent sections in the stated direction. The compact consumers explicitly unfold their comparison in the whole-ball pullback conversion. These observations are not a substitute for elaborating the exact files.

## Remaining acceptance obligations

The compact pullback method has an explicit law of the actual retained readout. Its continuity method additionally has an explicit continuity certificate for the actual retained feature family. These are honest lower-level support inputs. The final action must discharge them for the same selected retained family.

At the reviewed upstream checkpoint, the selected predicate retains full nonlinear readout naturality and local native/C1 continuity, but not the intermediate physical-background or feature-continuity certificate. The phase action must retain that already constructed certificate jointly before selection, or prove an alternative recovery theorem for the exact selected value. A certificate about a newly selected or older family cannot silently replace it.

Fresh compiler checks, exhaustive actual-origin axiom/type review, final same-family attachment for all nine original paper cases, and independent acceptance of the final unchanged artifact remain separate requirements. No manuscript modification is justified by this review. The phase-slice action should remain Open until those requirements are satisfied.
