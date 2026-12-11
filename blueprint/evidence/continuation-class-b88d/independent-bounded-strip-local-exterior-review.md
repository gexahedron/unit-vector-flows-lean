# Independent review: bounded native strip fence and local frontier exterior

## Source bindings

- OriginalBoundedNativeStripGeometry.lean: reviewed d58bcf3e3bebcc6ba8edbf2e9cc98e22769c931a; whitespace-corrected candidate c77ac897652c1d225969c84951e4475036891263.
- OriginalFrontierLocalExterior.lean: b2a392b2ed37cdffabcee10914e14acaaffc763d.
- Referenced actual frontier readback:8c06930c7008c54765d0441697584b3f7529b93a, independently reviewed d00abd5faf1219a51b890e47596afbd20a0b78b3.
- Referenced original frontier classification:97edf15444029f5fcfbb996dd58054d8ba176df2, independently reviewed aa5e798f3fa5e83652999394a8fd60149195c92a.

Both complete mathematical contracts and proof bodies were read. This is a source-only review; these drafts are outside the accepted fifteen-origin compilation scope.

## Exact bounded strip fence

The first result applies to every bounded subset A of the actual stored native domain, including attachment points. It does not use convergence on the punctured domain to infer source containment.

For a plane chart, the two stored native clearance ratios tend to infinity. A uniform imaginary-coordinate bound on A and the original eventual nonzero signed scale turn those ratios into both physical strip inequalities. The argument uses abs(r), so either original sign is retained.

For a boundary chart, the stored native domain is the full closed half-plane. The literal lower edge with positive signed scale, or literal upper edge with negative signed scale, gives the inward inequality. The original scale tending to zero gives the other strip inequality uniformly on A. In the upper case the same negative scale is retained; no reflected replacement chart is introduced.

The conclusion uses the public physical expression L(planeRescale(c_n,r_n,z))∈Floer.closedStrip, avoiding reliance on an opaque complexStrip abbreviation. The stored shape.refine preserves this exact geometry under a supplied strict clock.

Two proof-body occurrences of the previously demonstrated problematic adjacent token |* were present at lines38 and61. Candidate c77ac897652c1d225969c84951e4475036891263 inserts exactly one separating space at each occurrence. A mechanical full-file comparison confirms those are the only two bytes added; the public declaration and guard are byte-identical. This is a parser-readiness correction, not a mathematical or type change. No production source was edited.

## All-frontier local exterior comparison

The second theorem starts with the actual original forest, nearest rows, actual parent shape and scale limit, a supplied strict clock, and the exact frontier alternatives produced by the finite postorder classification. The global error is assumed only OUTSIDE ALL actual frontier cut sets.

For a bounded native parent test, the new shape theorem supplies eventual physical strip containment at all its points. Every incomparable frontier support misses the test by the already reviewed reciprocal distant-chart estimate and the all-chart weighted cut width. The supplied support inclusion then excludes membership in each such cut. Every remaining frontier node is an actual direct child, whose cut is excluded by the pointwise antecedent. Thus the original global exterior estimate applies to precisely the local point in question.

The proof reuses the existing private distant-test lemma through a narrow import-all; it does not duplicate the geometry or assume local image control. The radius R is an enclosing physical support radius, so the finite surgery implementation must include its actual rectangle enclosing factor in that R. No disjointness assumption, child-width limit, vanishing-error premise, convergence premise, PDE, or modified-map maximality is needed for this pointwise local comparison.

This is the missing actual geometric producer for the local hOutside premise of PatchedParentJunctionRestoration3b380ed1803f3da97553bd1f0fb1e998f02ff539: take a fixed bounded neighborhood in the original parent domain. Together with the separate cap shrinking and away-readback inputs, unrelated frontier changes no longer force an invalid global child-only comparison.

## Verdict

Both mathematical/source contracts pass. Adopt the two-space bounded-strip correction before compilation; no other source correction is requested. Compilation, finite-surgery construction, and the full continuation class-conservation action remain separate work.
