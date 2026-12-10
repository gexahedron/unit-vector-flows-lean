# Original physical column: equation defect

This is an uncompiled research checkpoint for action `continuation-maps--breaking-sliced-inverse` (#213), which remains Open.

The theorem bounds the equation defect of the literal physical column map built from an original weighted component kernel vector, the exact directional multiplier, a true weight-zero translation and fibre patch, and the original smooth weight gauge. The completed forward commutator supplies the small parameter. The bound is `exp |δ| * η * (1 + |α|) * ‖v‖` with the displayed parenthesization in the Lean source.

The component kernel hypothesis concerns the original ordinary operator, not the glued operator. The forward commutator is an explicit algebraic input here; it must be supplied by the native ordinary cutoff theorem before an original-family conclusion can be claimed. No inverse, weighted-translation isometry, new original weight, replacement phase, or zero preglue residual is assumed.

This source adapts the existing exact gauge calculation in `NativeTrinePhysicalPhaseSliceInversePhysicalColumnResidual` and the production `PhaseColumnOperator` norm identity. It is saved beside the compact original-phase response checkpoint, but has not yet passed fresh Lean compilation or independent acceptance review. The complete sliced-inverse action and the blueprint status are unchanged.
