# Compact autonomous weights: original-contract review

## Exact claim

The proposed additional action `transverse-test-image--compact-autonomous-weights` asks for equality between an original native strip weight and its autonomous continuation weight under `Strip.toContinuation`, using the actual fixed-boundary labelled inclusion. The additive module `CompactAutonomousWeightIdentity.lean` implements exactly this coefficient identification.

It does not select a continuation, prove regularity, identify a Fredholm operator, compactify a moduli space, or derive a counted homotopy. The proposed action is not an existing Open record of unchanged main, so its successful implementation removes a proposed adapter cost; it does not lower the current main Open count by one.

## Original ordinary endpoints

`ordinary_toContinuation` is the existing `stageContinuationWeight_toContinuation` exposed on arbitrary original stage data. It retains `G`, the incident enumeration, stage, both complete Hamiltonian chords, strip and original edge units. The theorem does not require the datum to be a proper generic-height stage, so the protected split base and zero-Hamiltonian final stage fit the same statement.

The more general `evaluated_toContinuation` uses the literal equality `Strip.toContinuation_polygonClass`. Its evaluation and character are given once and used on both sides. No equality between two independently chosen evaluations is a premise.

## Actual native end convention

For `i : Finset E × Bool`, `nativeEndContinuationExponent` applies the original `nativeTraceEndPairClassMap` and the original single global `nativeTraceEndPolygonDegrees` to the actual continuation polygon class, with the original negative sign. `nativeEndContinuationWeight` specializes that exact exponent with the supplied original edge units.

The quotient theorem identifies this coefficient with

```lean
stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hsmall edge P i
  (Quotient.mk _ ⟨u, hu⟩))
```

on the represented original translation orbit. Both values use the same geometric strip. The index `i` is arbitrary, so the outgoing `true` end is included; its Hamiltonian-image brane is not replaced with an ordinary stage brane. Nonstationarity is required only to form that original quotient representative.

This is the literal natural continuation evaluation defined for this contribution. Future compact counts must use it or prove agreement with it. The theorem does not certify an unrelated continuation-weight definition merely because it has the same informal name.

## Stationary strips

`nativeEndContinuationWeight_stationary` uses the existing zero polygon class of an actual stationary strip. It does not assume the Hamiltonian chord is constant in time. Its conclusion is weight one. The index-zero normalization, uniqueness and regularity needed for an identity count are separate analytical statements.

## Existing block comparisons

The current manuscript/block attachment already has the exact identities in `JainFirst/Unconditional/CylindricalEndBlocks/Characters.lean`:

| Actual comparison | Existing theorem |
| --- | --- |
| Outgoing full-moduli transport and original native end weight | `outgoingFullModuli_weight_eq_nativeTraceEnd` |
| Incoming torus transport and original stage exponent | `incomingTorus_weight_eq_stageExponent` |
| Incoming antidiagonal transport and original stage exponent | `incomingAnti_weight_eq_stageExponent` |

Rewriting their original compact coefficient by the new autonomous equality gives the continuation form. Three optional wrapper statements were drafted but are unnecessary for this action. Their earlier full source is preserved as the explicitly unchecked `docs/research/v2-simplification-308c/optional-block-gauge-attachment.lean.txt`. They are outside the Lean source tree and excluded from the checked root and audit inventory.

## Public declaration inventory

There are eight required public heads:

| Head in `JainFirst.Pairwise.CompactAutonomousWeights` | Kind |
| --- | --- |
| `evaluated_toContinuation` | theorem |
| `ordinary_toContinuation` | theorem |
| `nativeEndContinuationExponent` | definition |
| `nativeEndContinuationWeight` | definition |
| `nativeEndContinuationExponent_toContinuation` | theorem |
| `nativeEndContinuationWeight_toContinuation` | theorem |
| `nativeEndContinuationWeight_quotient` | theorem |
| `nativeEndContinuationWeight_stationary` | theorem |

The audit imports the owner directly with both `public import` and `import all`, checks public visibility, actual origin and declaration kind for all eight heads, and recursively checks axioms of every declaration originating in the implementation module, including generated/private declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. A required-name list does not restrict the exhaustive origin scan.

## Verification state

The isolated branch is based on main `14389c1bebb71335e2ad8bbecb51409c475c9fc8`. The unique manifest is `ci/lean/contributions/compact-autonomous-weight-identity-308c.json`, with the implementation and exhaustive audit as the two owned roots. Preparation of inherited dependencies is distinct from fresh compilation and mathematical acceptance. No successful compiler run is asserted by this document.
