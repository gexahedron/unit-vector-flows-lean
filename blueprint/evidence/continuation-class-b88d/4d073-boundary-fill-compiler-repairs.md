# Owner repair receipt: boundary attachment filling at 4d07381f

Repository path: `JainFirst/Unconditional/ContinuationLevelClass/OriginalBoundaryAttachmentFill.lean`.

Old blob: `5a5abe2d4811f5bf77276ef5dd9517569fa74fa8`.
Replacement blob: `d013f28e451ec0ac63e9460bdbb5d91bfe55969e` (675 lines).

Observed checkpoint: `4d07381fcdd4596701b2a7b9efa01474d2f38240`.
Hosted run 48563012550 / job 149210138725.
Complete raw job log: `f18f790a18d89f1d0cfb0896a2bcee38eecfaa5d`.
The earlier live DOM capture `51f8b79de910a126126d96cfc74d13107412fe7e` was partial; it is superseded as diagnostic evidence by the complete raw log.

## Exact proof repairs

The full raw log identifies eleven primary proof errors, followed by three cascading axiom-guard failures. This replacement addresses those eleven locations:

1. Old line 155: explicitly simplify membership in the graph-label level set before applying the existing first-coordinate identity.
2. Old line 187: reverse the eventual volume equality using `Filter.Eventually.mono`; the previous untyped `.symm` field notation was not applicable to its elaborated eventual predicate.
3. Old line 229: introduce the definitional pointwise equality between `Complex.measurableEquivRealProd.symm` and `Complex.equivRealProdCLM.symm`, and simplify it beneath the exact affine integral transport.
4. Old line 388: explicitly open function composition and use the inverse-equivalence imaginary-coordinate projection.
5. Old line 390: reverse the eventual literal edge equation using `Filter.Eventually.mono`.
6. Old line 394: explicitly open function composition and use the inverse-equivalence real-coordinate projection.
7. Old line 401: annotate the constant limit as the literal real constant `q.1`, removing its unresolved metavariable.
8. Old line 436: expose the local alias `B = boundarySourceAffine top q` before rewriting the already proved signed affine composition identity.
9. Old line 445: expose the local alias `w = selectedBubbleWindowMap ...` before its original-map equation.
10. Old line 487: explicitly unfold `complexStrip` and the inverse imaginary-coordinate projection when transferring physical strip membership.
11. Old line 492: explicitly simplify the same inverse-coordinate projection when transferring the original boundary trace.

All seven theorem statements were mechanically extracted and compared with the old source, including all three public statements and all four private helper statements. They are byte-identical. Imports, options, theorem inventory, original maps, original clock, signed coordinates and boundary labels, no-descendant premise, original-mass hypothesis, and target conclusions are unchanged. No mathematical assumption or final convergence conclusion is added. No axiom guard or linter is disabled.

## Acceptance status

This is an owner-authored source repair with independent review requested. It has not yet been accepted by a compiler run. The complete raw log demonstrates the old proof errors; it does not certify the replacement. Fresh owned-root compilation and the unchanged exhaustive origin/type/body/Std3 audit remain required.
