# Independent source review: retained original collared class

Reviewer: ownership_and_target, independent of the mathematical implementation by root.

## Verdict and evidence boundary

PASS at the source-contract level for the three displayed claims. Compiler and axiom acceptance are pending the single qualified build worker; this report is not build evidence and does not promote the blueprint action.

Reviewed source: `JainFirst/Unconditional/ContinuationActualIndexAttachment/RetainedCollaredClass.lean`.

SHA-256: `f872f70065e97745971147d514a95e89ca2c01238294ec3bd294c870933c243b`.

## Mathematical contract

`retainedNativeChart_fullSides` extends this same chart’s finite-source side certificate to the entire compactified longitudinal interval. Its two endpoint cases use the full ordered endpoint maps, then the actual centre strip’s boundary conditions. Its interior case uses the inverse of the same strip compactification. It neither drops compact coordinates nor replaces full chords by endpoint values.

`actualCollaredClass_eq_of_fixed_clock_homotopy` adjoins the actual literal collar to every member of an actual physical homotopy. The formula is the original folded transverse coordinate and the original shear multiplied by the unchanged clock. At the lower side, the only supplied geometric hypothesis is membership equivalence under the physical gauge. At the upper side the shear is zero. At both exterior faces the entire folded, gauged chord path is independent of the homotopy parameter. The fixed-end signed-square homotopy theorem therefore proves the stated original collared-class equality. No derivative or index assertion is assumed or inferred here.

`actualCollaredClass_eq_of_retained_region` uses the radial path in this exact `C.tube.region`, where scalar multiplication stays in the same weighted source region. The same tube maps, actual centre, physical strip, original clock, boundary labels, family, weight, and complete input/output are retained. The output follows from the preceding actual physical homotopy result; it does not identify two different charts and does not use a zero-set homeomorphism as an analytic conjugacy.

## Lean source inspection

The `actualCollaredSquare` namespace is already opened by `Pairwise.NativeCylindricalSelectedComparison`. The homotopy side and full-end targets agree with the signed-square theorem’s argument order. The radial homotopy casts use the chart’s exact `centre_map` and the supplied literal map equality.

One concrete visibility issue was repaired during review with author authorization: `literalPrismFoldChord_start` and `_finish` are private declarations in the imported predecessor. The reviewed source now proves both elementary endpoint identities locally from `projIcc_val`, and calls those local proofs. This changes neither statement nor mathematics and adds no private import.

Remaining elaboration uncertainty is ordinary compiler checking of definitional reductions, homotopy casts, and rewriting through the local lets. No source-level mathematical mismatch with the stated same-chart collared transport was found.
