# Relative continuation sections: accepted conditional implementation

This contribution proves paper-facing reductions for the original compact and moving relative continuation families. The accepted Lean source is [2ad2a777af0aaeeb1fd7e1e43c51de2a3f9faa6a](https://github.com/gexahedron/unit-vector-flows-lean/commit/2ad2a777af0aaeeb1fd7e1e43c51de2a3f9faa6a), published in [PR #77](https://github.com/gexahedron/unit-vector-flows-lean/pull/77). The twelve implementation modules and their aggregate audit passed fresh strict compilation in [run 47873926158](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47873926158), attempt 1.

**Acceptance concerns the exact conditional interfaces.** The original `continuation-analysis--parameter-sections` and `continuation-analysis--parameter-fredholm` actions remain Open. The geometric parameter-index attachment remains Open as well. This package does not assert an unconditional proof of the paper or a complete native relative continuation construction.

## Mathematical progress

| Reduction now proved | Remaining input or application |
| --- | --- |
| The actual round-trip neck clock, its parameter derivative, and the parameter-relative physical shear on the full product target. The resulting moving tube preserves the original state reader, radius, weight, and complete endpoint chords. | Supply the appropriate original reference chart and its boundary properties; a generic tube centered at the solution is insufficient for all native brane conditions. |
| Exact compact and moving tails on a neighborhood of each finite neck. Source-neighborhood identity also identifies the inverse frame and both horizontal tube derivatives, yielding the complete zeroth-coefficient freezing. | These are local support statements, not one support radius or analytic bound for every unbounded neck. |
| The completed native residual, its state derivative, and its full joint derivative for the literal selected compact and translated moving data. The moving parameter column differentiates the varying map and frame together. | The section bridges retain explicit finite-coefficient and native chart/readback inputs. |
| Actual compact principal and zeroth coefficients, jointly smooth and equal to the original native coefficients, constructed from retained finite physical readout and domain witnesses. | Expose and attach those witnesses for the same supplied chart and original radius. The moving coefficient construction remains to be assembled. |
| The real-neck restriction of that same section has the literal derivative consisting of its state block and geometric column. Conditional on Fredholmness of the identical state block, it is Fredholm with index increased by one. | Attach the existing Floer/Fredholm theory to that state block with the original weight, ends and planes, then identify its geometric index and each relative face. |

The original Hilbert perturbation, or pair of perturbations, is held fixed only for the finite-neck Fredholm statement. The joint derivative itself includes those original parameter directions. No nonvanishing or independence of the geometric column is required for the index shift.

The [mathematical review](mathematical-review.md) gives the exact contracts, source hashes and manuscript readback. The [remaining-attachments report](remaining-attachments.md) identifies reusable declarations and a concrete route through the retained finite readouts, smooth left inverses, bounded superposition calculus, native end theory and finite-dimensional Fredholm stabilization. Its proposed moving-domain argument is explicitly distinguished from implemented Lean results.

## Executable verification

| Check | Result |
| --- | ---: |
| Fresh strict roots | 13: twelve implementations and the audit |
| Implementation origins | 12 |
| Originating declarations audited | 287 |
| Private originating declarations | 158 |
| Required public heads | 111: 99 theorems and 12 definitions |
| Additional originating declarations audited | 176 |
| Affected recursive source-replay certificates | 33 |
| Complete artifact-manifest members authenticated | 7,376 |

The recursive axiom inventory contains only `Classical.choice`, `Quot.sound` and `propext`; no `sorryAx` or additional project axiom occurs in the audited closures. All originating declarations are included, including private and generated declarations. The 176 additional declarations are not classified as all generated.

The [compiler packet](compiler-47873926158/README.md) contains exact source/configuration bindings, the public-head inventory, every origin/axiom record, all thirteen strict receipts and logs, recursive source-replay evidence, provider/workflow provenance, and the unchanged independent verifier with its minimized inputs and successful result. Six-part output hashes are retained in the receipts, with their corresponding output bytes in the authenticated original provider artifact. The imported foundation retains its checked cache/checkpoint provenance; fresh compilation is asserted for the thirteen owned roots.

The runtime reviewer and root independently ran the verifier against artifact `16085747221`, SHA256 `e8a4a7f7cb8ac0063b1e3b29dfdc3fe8a58b0ac8ccde5569711cda640d72dd6e`. The root also checked the official successful run, artifact metadata, workflow merge parents and exact equality of the executed and helper workflow blobs. Its [independent verification result](root-independent-verification.json) has SHA256 `1b147ac4adf44379e077e9e680edef30aef5c731ebde3ffb5ae1b6e712c7bcb0`. Repeating that verification with the published minimized provider metadata produced the identical result; all retained provider values were checked against the originals.

The machine-readable [acceptance record](acceptance.json) binds these checks to the independent mathematical review and the handoff. Compiler/provenance verification and mathematical acceptance are separate. The dedicated validation recipe is covered by the repository's preserved branch-specific workflow policy. This evidence does not assert that the separate standard Lean CI or a whole-repository build has passed.

## Reusable build checkpoint

The successful run exported a separate [checkpoint](successful-checkpoint.json), artifact `16085657920`, with provider ZIP SHA256 `319a4851e984a3795410b8b7d4391a6246981cd44c8ab7486b3b190842a2b4c0`. Its producer metadata records 3,104 modules and 25,759 files. This is a build-progress handoff using the existing branch-specific checkpoint schema; it is not additional mathematical acceptance or an automatic translation into the common CI receipt schema.

The provider/run identity and completed export metadata were authenticated. The roughly 993 MB checkpoint payload was not downloaded again for this publication. A receiving session must check its ZIP, inner archive and inventory digests, compiler/configuration compatibility, exact source/import/output/recipe receipts and source replay before reuse. The metadata includes the provider retention date; use the complete accepted compiler evidence above independently of this optional cache payload.

## Manuscript and parallel work

The reviewed continuation and moving-boundary passages use the same geometric clock, physical shear and one-parameter index shift. Their regular moduli-space and counting conclusions still require the remaining hypotheses listed above. The earlier unperturbed-equation wording was already corrected by the parallel relative-data/curvature contribution; this contribution neither duplicates that edit nor independently claims its curvature estimates. No further manuscript edit is justified by this review.

All Lean changes in this contribution are additive `NativeRelativeContinuationSection*` and `NativeRelativeContinuationParameterFredholm` modules. Existing peer sources, manuscript files and blueprint node/layout records are preserved. The live ownership record is [coordination.md](../../coordination.md); historical ownership snapshots in the handoff are not new claims. The final integration record checks the actual merged source/configuration bytes and dependency compatibility separately from the immutable compiler run.
