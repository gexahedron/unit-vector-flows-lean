# Independent source review: all marks of the same original packed-disc readout

Reviewed candidate: `JainFirst/Unconditional/ContinuationLevelClass/OriginalMovingDiscReadoutMarks.lean`, blob `6de96117ca4a073e26f05c7c2954c990c4087c74` (241 lines).

This is read-only independent mathematical/source review. The candidate is isolated from the current 28-origin/55-head acceptance scope. No compiler or exhaustive-audit acceptance is claimed here.

## Sources inspected

- Existing generic chain proof, `PhysicalForestCylindricalPackedDiscChain.lean`, `d382335b6f90efce6502acf1b155b2e9cd589b22`.
- Existing actual same-edge construction, `PhysicalForestCylindricalPackedDiscChainActual.lean`, `6d285059ce8a29e894ce705c6e104aba1f2dfdf5`.
- Existing actual maximal-packing consumer, `PhysicalForestCylindricalPackedDiscChainPaper.lean`, `90421d57acb1982527552bf8251ad2b20e28fbcd`.
- Existing fence packet and constructor, `PhysicalForestCylindricalPackedDiscData.lean`, `f2369a18aad038be37904268ae7ea99d282ce6d0`.
- Existing exact fixed-test and gap-ring transport, `PhysicalForestCylindricalPackedDiscChainMassInput.lean`, `cff0051ea563656333fc672aee816bda30227bee`.

## Generic retained-readout theorem

`cylindrical_selected_boundary_readout_all_marks_of_zero_clean_rings` accepts a specified `Rmark`. Its adjacent-mark proof is the existing chain proof applied directly to that readout: the outer ray at the successor and inner ray at the predecessor supply the anchors for `cylindrical_mixed_outer_mark_of_original_clean_ring`. The two widths, original density, signed boundary source, gauge, labels, and original sequence are those appearing in the supplied readout.

The orientation is correct. The mixed-ring theorem identifies successor and predecessor values; the explicit symmetry produces `Rmark.mark k.castSucc = Rmark.mark k.succ`. Finite induction then identifies every mark with mark zero. The final transitivity uses `Rmark.last` to identify that common value with the readout's outer endpoint `x`. No new mark or readout is selected. The zero-length chain case also follows directly from the endpoint field; no unjustified positive-length premise is needed in this consumer.

The universally refinable clean-ring premise is explicit in the generic statement. This theorem does not claim that premise follows from generic finite mark data.

## Actual maximal-packing consumer

`cylindrical_actual_packed_disc_readout_all_marks` keeps the supplied original packing `P`, frozen data `Q`, retention witness `R`, actual-map witness, and maximality premise. It keeps the specified fence packet `C`, specified strict refinement `τ`, and specified readout `Rmark`.

The complete analytic binder block from `hK` through `hFinish` was mechanically compared with the existing actual paper consumer and is byte-identical. Inputs used only to construct a fence packet or a readout—nearest-parent proof, outer root/shape relations, outer ray coordinate and frozen-label adapter—are no longer required once those objects are supplied. This is a legitimate consumer weakening, not an inference that arbitrary forest data produces the specified readout.

The proof derives `NativePackedDiscFixedCleanMass` from the exact existing maximal-packing theorem, then obtains `hGap` from `C.clean_tests_and_rings`. Thus the actual consumer does not add a new vanishing-mass assumption. Its selected graph input is built by reindexing all original fields on `sel = C.select ∘ τ`; no modified map or new PDE claim occurs.

The final clean-gap application has the correct clock:
`hGap k (τ ∘ ψ) d (hτ.comp hψ) ...`.
At the output subsequence `κ`, both sides read the original map at
`P.subsequence (C.select (τ (ψ (κ n))))`, the same shift there, the same signed center, and the same probe width `d (κ n)`. The comparisons against both consecutive widths are likewise `C.width ... (τ (ψ n))`. The proof therefore retains the readout's exact chosen clock rather than constructing a new selection.

## Result and limitations

Both public contracts pass independent static review. This is a useful exact same-readout mark-retention improvement and is faithful to the paper's matching of adjacent neck endpoints. It does not assert uniform image control on a whole parent junction, does not remove all lens exceptions, and does not complete finite recursive class conservation.

There are exactly two new public theorem heads and no public definitions. Source compilation, exact-origin/type/body/Std3 auditing, and any inventory expansion remain separate acceptance steps.
