# Boundary attachment fill: explicit footprint and integral representations

## Bindings and exact delta

- Source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalBoundaryAttachmentFill.lean`.
- Old isolated source: `bd8077a2a0d476bad3ed0ba5d9f3aac4648a484f`.
- Proposed source: `60645c1128615594cd63050fea932ce551ab081d`.

Only four proof-local regions change:

1. Both relative half-ball comparison simplifications explicitly unfold `boundaryHalfPlane`.
2. The volume comparison explicitly unfolds `Tn`, `planeRescale`, and `StripCompactness.affineFootprint`, removing the redundant `one_mul` simplifier.
3. The composition-sensitive integral rewrite becomes a typed `hIntegral`, obtained by symmetry of `integral_congr_ae hEqAE` and simplification of `Function.comp_def`.
4. The following affine integral comparison is composed with `hIntegral` and explicitly unfolds the same footprint and affine-map definitions.

Here the two half-ball changes comprise two source regions; the integral equality and subsequent footprint comparison comprise one region. Together with the volume region, this is exactly four source regions.

All three public theorem propositions are byte-identical, as mechanically compared. All four private theorem types, imports, graph-leaf argument, selected original maps and clocks, signs, densities, and axiom guards are unchanged. No new analytic input or selector is introduced.

## Reason and status

These exact representation patterns failed in the independently reviewed occupied-uniformity source, at lines 148, 158, 193, and 248 of the old source, as shown in full hosted log `582d5b586a274e869b84249c8bcbb66147e1b3c1`. The boundary candidate copied those patterns. This preventive repair makes the mathematically identical representations explicit before integrating the larger inventory.

No boundary-source compiler failure is asserted: this isolated file has not yet been accepted by compilation. The corrected source remains subject to independent delta review, strict compilation, and the exhaustive actual-origin audit. This is an owner receipt, not independent mathematical approval or executable evidence. No branch or local source mutation was performed.
