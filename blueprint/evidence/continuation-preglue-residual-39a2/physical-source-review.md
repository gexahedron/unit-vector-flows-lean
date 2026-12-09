# Physical residual source review

Status: independent source review only; kernel elaboration, recursive axiom audit, exact-source build evidence and final acceptance remain pending.

The reviewer authored `CoordinateJets.lean` and `Consumer.lean`, but did not author the three physical residual modules reviewed here. A second source review of `Core.lean` and `Compact.lean` by the frame/norm author reached the same conclusion. This is not a substitute for review of compiled elaborated statements and proof evidence.

## Findings against the original contract

- `Core.lean` differentiates the literal original Hamiltonian flow and original chart. Its time derivative is exactly the original Hamiltonian vector field, with the convention in the paper. That term cancels inside the actual physical residual before taking any norm. The remaining two terms are bounded by the first derivative of the same coordinate field.
- The auxiliary ambient extension is only used to bound the actual embedded tangent residual. Compactness is of the original full time interval times one fixed coordinate ball. Compactness of the target manifold is not assumed, so the argument also applies to the moving continuation target.
- `Compact.lean` uses the stored preglue formula and the stored buffered neck-chart property. The width-two buffer supplies a genuine open-neighborhood germ at both endpoints of the width-one defect window. The physical map is smooth there, so differentiability of the literal cutoff coordinate follows from the actual physical germ and inverse chart.
- For negative breaking, the coordinate is evaluated at `z + (R/2,0)` and the autonomous piece at `z + (R,0)`. For positive breaking, the corresponding signs are negative. The continuation component stays at its original source point. The derivative of each translation is the identity.
- The reusable cutoff first-jet estimate keeps the actual matched end rate. At the retained splice locations it gives `exp(-rate*R/2)`. The coordinate radius and coefficient bounds are fixed before the neck length; only thresholds are raised.
- `Moving.lean` uses the supplied `T` and its actual `T.preglue_at` fields. The residual vanishes outside the exact stored splice window, by the original preglue theorem. The norm-transfer theorem then estimates precisely `(T.frames R hR).sectionMap 0` at the original weight, yielding the positive exponent `(rate-δ)/2`.
- The final all-family theorem still needs to discharge the tail inputs to these analytic lemmas. That discharge is implemented in `Main.lean`; its separate source review is recorded in `source-review.md`.

No mathematical mismatch with the original residual action or with the paper's continuation setup was found in these three modules. Compilation status must be read from the build receipts, not from this review.

## Reviewed source digests

- `JainFirst/Unconditional/ContinuationPreglueResidual/Core.lean`: `69814ba3a3545fb9457c60dfbeec5e9cd7fcc1ee23f5907b0b615bf0c5d4d3b3`
- `JainFirst/Unconditional/ContinuationPreglueResidual/Compact.lean`: `58754b1521fc16d536854b55b7f3210b0ed37ce461b1a955989efaf2b6173ba4`
- `JainFirst/Unconditional/ContinuationPreglueResidual/Moving.lean`: `61d497f1898207e2846a21840d8edc3620403aaf01b21da547ec884706e5ee92`
