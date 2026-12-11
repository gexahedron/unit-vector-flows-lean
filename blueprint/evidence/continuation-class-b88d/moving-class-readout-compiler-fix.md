# Moving class-readout compiler correction

Source: `ContinuationLevelClass/MovingBubbleFreeClassReadout.lean`.
Original blob: `742473dd22e91edf8874ad0d7efe04cc161b9b4d`.
Replacement blob: `88c90085f78a86285f74f96e85fc0894983ec5f3`.
Diagnostic: run48548085484/job149157530811, sourcec476fde6f145a6391cf7a0c48a2c9ebbf11cb671, build failures at12:56:49UTC.

Exactly three source changes:
1. Open `JainFirst.Unconditional.CylindricalEndData.Boundary`, where the existing `manuscriptUpper` and `manuscriptUpper_compatible` are declared. The existing actual matching producer `ContinuationChordMatching/Paper.lean` opens that same namespace. The named manuscript structures and their parameters are unchanged.
2. Write `(Low).Nonempty` instead of `Low.Nonempty`.
3. Write `(Uret).Nonempty` instead of `Uret.Nonempty`.

The latter two qualify the existing term notations before field projection instead of asking Lean to resolve nonexistent hierarchical identifiers. The same complete output chord supplies both witnesses. No mathematical binder, statement, density, class, map, selected family or subsequent proof call changes.

The visible hosted failure reports unknown manuscript identifiers, failed dependent notation elaborators, and unknown Low.Nonempty/Uret.Nonempty identifiers. Those are the only primary failures seen for this module; the final guard failure is a consequence of declaration failure. No guard or linter is disabled, and quotation prechecking remains unchanged.

The exact corrected source still requires the standard compile, warnings gate, actual-origin type and axiom audit, and independent executable-evidence review.
