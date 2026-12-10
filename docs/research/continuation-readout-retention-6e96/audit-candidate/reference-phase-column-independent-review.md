# Independent review of the original-reference phase column

**Result: PASS for the complete source mathematics and inspected API applications. UNCOMPILED: no fresh kernel acceptance or completed gluing inverse is claimed.**

## Immutable scope

Reviewed research commit `f618accb95a2909baa0b17c419577a08befce4af`, tree `796361c5d3cd46a12b9cbd872ff437c3399c2eed`, directly parented by `0653c3a6077f301fe9d97edeb645b8387c59fad3`. Its only three additions are the source, README and provenance beneath `docs/research/continuation-readout-retention-6e96/reference-phase-column-candidate/`.

Logical owner: `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ReferencePhaseColumn`. Source SHA256: `d765928d6ef83f986da80867905bfbed1318cfa41596e8d9efeafc8d5e2f37ae`; Git blob: `42ee3dc62b100965de135c00dbf2af14fc900547`; 20,765 UTF-8 bytes and 409 LF-terminated physical lines. I read the complete source, author README and provenance. The explicit declaration inventory is seven public theorems, one private integral helper and the local Fact instance. Generated or elaborated declaration totals remain unobserved.

## Exact completed observation

The first theorem generalizes the existing production column calculation only at the frame-reading step. It assumes the genuine weighted value identity of the supplied state and requires
`e(b(z)(ξ(z+a))) = ζ(z+a)` on the original test support. This is an equality on the particular vector being observed. It does not impose equality of the patch matrix with a constant inverse alignment on every vector.

The proof uses the actual `physicalPatchedColumn_value_ae`: directional source conversion to weight zero, unweighted longitudinal translation, the real fibre patch, and the smooth return gauge to the original weight. Linearity moves the two scalar exponentials through the actual patch and comparison. The original measure-preserving shift then yields the exact moment with exponent
`δ|a| - δ sqrt((w.1-a)^2+1) + α w.1`.
All three terms are retained. The proof agrees with the production change-of-variables orientation and does not assert a weighted-translation isometry.

The private integral estimate replaces global continuity of the reference field by continuity of the actual compactly supported density. Compact support supplies all required integrability. Production `integral_phaseColumnDensity` transfers the original full-volume normalization to the restricted open-strip measure because the same cutoff is supported in the interior. The integral triangle inequality and the pointwise scalar discrepancy give the stated absolute-density-mass bound.

## Actual frame comparison

The supplied reference and current tubes are `S` and `W`. The comparison is literal physical equality
`S.tube(q₀,e v) = W.tube(q,v)` throughout the original `W.radius` ball. Both source points are in the original open strip.

The proof derives differentiability of the embedded reference fibre map at zero from `S.tube_smooth`. The original positive fibre radius supplies a neighbourhood of zero on which the comparison holds. Differentiating gives
`V_S ∘ e = V_W`,
where both vertical derivatives are the exact production `referenceTubeAmbientVertical` definitions. The centre equality is obtained from the same comparison at zero.

Applying that derivative equality to `W.frame 0 q v`, the production vertical/frame formula gives equality after the derivative of the actual ambient embedding. Its immersion injectivity then yields
`e(W.frame 0 q v) = S.frame 0 q₀ v`.
The inverse-frame orientation and the final use of `S.frame.symm.injective` are correct. No equality of arbitrarily extended Gram readers, whole-map equality beyond the original fibre ball, or constant ordinary-to-reference transition is used.

## The retained reference and variable ordinary patch

The production `OriginalReferencePhase u S a₀` retains its original inverse chart, full source ball, graph, centre equality on its reference window, and normalization on the physical longitudinal derivative of the original end strip. In the actual compact phase records, `S` is the earlier-neck tube `(T.frames neck start_le).tube`; it is not an arbitrary ordinary completed section.

The density continuity theorem uses exactly the retained centre equality on `componentPhaseWindow D.width`. The longitudinal shift preserves the transverse open-strip coordinate. The production `contDiffOn_reference_longitudinal` supplies smoothness on that window, and the original smooth compact cutoff extends the scalar density continuously to the whole source plane. No global agreement of the reference tube with the ordinary component is assumed.

The actual-patch theorem takes the literal variable field
`b(w-a) = W.frame(0,w-a) ∘ C.frame(0,w)⁻¹`
on the fixed support. Acting on the component-represented physical longitudinal vector cancels the same `C.frame` with its inverse. The preceding W-to-S identity then reads that vector in the actual retained reference frame. The arbitrary ordinary tube `C` is never identified with `S`.

## Original physical functional and quantitative signs

The scalar functional `L` is supplied with its existing whole-region physical pullback. The production `physicalFunctional_eq_sourceFunctional_of_reference_tube` is applied with the same retained chart, chart source and graph, original offset, same-radius equality, isometric comparison and full-ball tube comparison. Its argument order and scope match the source. This identifies the supplied functional; it selects no new physical phase.

The two final estimates then use the retained normalization. For negative breaking the pair is `(a,α)=(ℓ,-δ)`; for positive breaking it is `(-ℓ,δ)`. The positive proof explicitly normalizes the resulting subtraction of a negative shift. For positive ℓ, support bound `|w.1|≤B`, `2B≤ℓ` and original `δ≥0`, the literal exponents agree with production `left_diagonal_phase_factor_bound` and `right_diagonal_phase_factor_bound`. The result is
`|exp(δℓ) L(column) - 1| ≤ (δ/ℓ) ∫ |density|`.
The absolute density mass is fixed by the original reference independently of ℓ. There is no finite-neck assertion that the response is exactly one.

## Inspected production bindings

All following inputs were fetched at `ddf9be6c554ab60181fd0a97709930fd7aa34159` and their complete bytes hashed:

| Input | Git blob |
| --- | --- |
| ContinuationBreakingSlicedInverse.PhaseColumn | `1ae7de7e15ffd51e5b5194a2e1c5db1888ffb725` |
| ContinuationBreakingSlicedInverse.PhaseColumnResponse | `60ea370cb65e0aa244b6137e1cb566e56d8806d5` |
| ContinuationBreakingSlicedInverse.PhaseAttachment | `d03f34616a9c2f29cf0a29d4c8b794f3a8b66336` |
| ContinuationPhysicalPhase.ReferenceFrame | `c8dc166e50edf9500ffe66cd766ac954a88dfde0` |
| ContinuationPhysicalPhase.ReferencePhase | `ff6991a991a512a87ba6aa12d525920748017118` |
| ContinuationPhysicalPhase.ReferenceComponentTest | `d169343c960604bb210a44c99ad09bcb90b1a8a6` |
| ContinuationPhysicalPhase.CompactPhase | `4bc6dcc539e97b1ab5f389447cbb0adc3856c061` |
| NativeTrinePhysicalPhaseSliceInverseQuantitativeWindow | `e5b6a54615cd0005bf2524240d3ba111e12c9bb6` |

ReferencePhase publicly imports ReferenceComponentTest, which publicly imports ReferenceFrame. The inspected vertical, longitudinal and window APIs are therefore available through the candidate's direct production imports. The outer frame-derivative and functional definitions have exposed production bodies where the proof performs its stated reductions.

## Explicit remaining attachment and acceptance boundary

The final statements still require the real patch formula on the compact phase support and the original weighted translation-state value identity. The source does not prove that a proposed same-Q completed cutoff map satisfies that formula, or that an arbitrary state is the original translation/kernel representative. Its whole-region pullback and same-family W-to-S comparison must be the supplied retained certificates; they cannot be inferred from a weaker chart choice or normalization alone.

This file proves no kernel statement, index bound, right inverse, full splice commutator estimate, or completion of the continuation action. Its production-only import scope is useful, but successful elaboration and exhaustive actual-origin auditing remain future gates. No concrete mathematical or inspected API mismatch was found. No source, controller, workflow, phase choice, weight, radius or compiled artifact was changed or executed in this review.
