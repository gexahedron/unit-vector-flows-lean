# Padded moving native mass: exact graph-refinement compiler correction

## Compiler evidence and scope

The parent read hosted run 48548085484, job 149157530811, at checkpoint c476fde6f145a6391cf7a0c48a2c9ebbf11cb671. It reported the substantive padded-mass theorem and its private analytic proof compiled, with one remaining wrapper error at source line 542: field `hData.refineOriginalForPackedPlane` was not available from the wrapper's imports.

This receipt records that narrow reported error and the corresponding source correction. It is not a successful full-module or full-scope build certificate. The corrected source still requires the standard compiler run and axiom guards.

## Exact correction

Path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMovingVacantPaddedMass.lean`

Previous blob: `96b4e3c080d5a7a9f2cc5d476cc3699a3be67f49`

Corrected blob: `91c385842282fb903efc26289dbf36acb0a53e87`

The ordered consumer now constructs its refined `SelectedBubbleGraphInput` explicitly using the six fields of the supplied original hData:

1. The identical compact graph carrier.
2. The same smooth original graphs evaluated at tau n.
3. The same confinement at tau n.
4. The original native equation/density event transported by tau.tendsto_atTop.
5. The original graph equation event transported by the same tau.
6. The identical tame neighborhood.

The resulting type is exactly

    SelectedBubbleGraphInput hω D' g u (σ ∘ τ) (shift ∘ τ)
      (closedBall q 1) K.

The final call uses this local witness. No import was added and no dependency closure was enlarged.

The construction uses the six-field proof of the existing public `SelectedBubbleGraphInput.refineOriginalForPackedPlane`, inspected in `PhysicalForestCylindricalPackedPlaneOrdered.lean`, blob `f7e52edca689288a8bedbdf25651cc40148a615b`. The structure declaration was also located in `CylindricalBubbleExtractionCore.lean`, blob `bbd0787d96bc2b76c54f74d91fb0fb31d9fcfd1e`. The source helper is public; the issue was absence from this import closure, rather than a mathematical or quantifier problem.

## Contract preservation

Every public theorem header is unchanged. The same selected sequence, original density, signed boundary source chart, ordered readout R, tau, widths, outer anchor, and universally strict-intermediate zero-ring premise are retained. The final fixed-cut quantifier remains: for every fixed pair of admissible cuts, eventually the whole padded mass is small. No threshold uniform over all cuts is asserted.

`OriginalMovingOccupiedUniform.lean` was checked for the reported field call and contains none; its current blob `f132d5af5612d8e518a57d90461beb37c4cd7dc7` therefore remains unchanged.

No local active source, branch reference, audit inventory, linter setting or axiom guard was modified by this child. The corrected Git blob is ready for the parent to combine with the other compiler fixes.
