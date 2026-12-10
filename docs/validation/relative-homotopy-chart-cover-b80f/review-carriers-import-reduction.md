# Independent review: Carriers dependency reduction

Review date: 2026-12-10. Reviewer: independent_review_resume.
Repository: gexahedron/unit-vector-flows-lean. PR: 208.
This is a source-level review, not fresh compiler or whole-action acceptance.

## Exact reviewed revision

Base proof commit: cb1c390e1e017fec1fc7e5d0495134f2497fa029.
Changed file: JainFirst/Unconditional/RelativeHomotopyChartCover/Carriers.lean.
Old Git blob: cebb3ff5 (full immutable bytes obtained from the base commit).
New Git blob: 525d7ed8c296812f838e32bad6d2e8ae5f6b2dfe.
New file SHA256: b9315b4cae58cbcf0f118b5b9ea2248061197b2f924b09a182d0229daa3a1ae0.
The file was authored by native_compiler_resume. This reviewer made no proof edits.

## Review performed

I independently read the complete base-to-working-file diff, the entire current Carriers source, the original selectedMoving_output_chords_finite proof in JainFirst/Pairwise/NativeSelectedContinuationRegularityMovingSelected.lean, and both finite-chord suppliers in JainFirst/Unconditional/CylindricalAlignedMembers/Chords.lean. I recomputed the new SHA256 and Git blob and compared the moving theorem statement byte for byte against the base. git diff --check passed.

The only changes are:

- Replace the heavy NativeSelectedContinuationRegularityMovingSelected import by the direct CylindricalAlignedMembers.Chords and NativeCylindricalSelectedComparisonGeometry imports.
- Remove namespace opens made unnecessary by that import reduction.
- Inline the existing output-carrier proof at the existing finite-instance application, using the same retainedData_incoming_chords_finite and retainedData_outgoing_chords_finite suppliers.

All public binders and theorem statements are unchanged. The moving theorem statement was independently checked byte-identical. No ordinary or isolated-end proof changes occur.

## Mathematical comparison

The new proof reproduces the original chordStart boundary-clock and moving-profile rewrite, followed by upperBrane_support. At false direction the profile is the incoming profile, and the same proper-stage evidence s.property discharges the existing incoming finiteness theorem. At true direction the profile is the outgoing profile and the existing outgoing theorem applies. The retainedData arguments remain the same hQ, W, p, stage s.val and b s.val.

Both endpoints of the resulting ordered pair still use the same starting-graph carrier at chordStart. The sigma carrier still contains every proper stage, including the empty stage, and both directions. No strip finiteness, regularity, weight, analytic, compactness or new chart premise was introduced. The original three action prerequisites are unaffected.

## Decision and outstanding gate

Source review passes for exactly the new file identities above. This review is separate from the earlier complete cb1 source reviews (Git blobs 8fa87a0ffe0abcae537d5f90448eebdd0bbea9f0 and ed98588e1334f1b6e40111438e254f969b22453e).

The changed proof must still compile against qualified dependencies. All eleven fresh roots, full types and bodies, recursive originating-declaration axiom audit, and immutable source/compiler/import/output/log bindings must be accepted for the new proof head before whole-action acceptance. The old cb1 hosted run cannot certify these changed bytes. No metadata status change is granted by this review.
