# Actual coefficient inclusion and retained collar transport

## Scope and source binding

This is a source-contract review, not a compiler acceptance claim or completion of `continuation-maps--level-class-conservation`.

The actual label-space construction is `MovingCoefficientLabelHomotopy.lean`, original blob `6cf01f09c470f4ce99c4ef047cbd50f6634bea18`, with the sole explicit-reflexivity proof closure in `245aa5d2d34c6711de068039b0fe368bf897a3b7`. The actual class-inclusion composition is `MovingCoefficientClassInclusion.lean`, blob `b6b0344cefb875843724487d19e015d966cdff1f`. It consumes `PolygonClassLabelRetraction` `7b42d0f640ff414fbb253d516f22006735608c2f` and `PolygonClassInclusionCriterion` `82840572b20b4e3fc6427e309dbbb3447e089a43`.

I additionally read the current manuscript at main `5907574e157efc2929daefc55752d7161cc79677`, TeX blob `a1936325196566131a72024533b118612d4e0167`, and the complete current action record in catalogue `8a6390a2edcec39d522fa5d2aba01badee60cc13`. The action remains Open and still explicitly requires transport through the retained fixed-boundary collars and endpoint caps before Maslov or area evaluation. Its actual selected levels, full intermediate chord paths, frozen boundary structures and bubble witnesses remain required. The recent paper reduction has not replaced this obligation by a scalar or coefficient-character statement.

## What the new inclusion result actually proves

For any continuous original planar graph profile, its literal inclusion into the full planar coefficient support, paired with the unchanged upper support, induces an injective map on the exact `PolygonClass` opcycle module. The selected and relative-track profiles supply their continuity from existing smoothness. The lower inverse is vertical projection fixing the real coordinate and every compact coordinate. Its composite with the literal inclusion is exactly the identity. The other composite is homotopic to the identity by vertical interpolation.

The algebraic criterion handles all degree-two opcycles, including nonzero full-end boundary data: quasi-isomorphism alone was supplemented by degree-one cone injectivity, derived from the exact degree-zero labelled-chain retraction. Thus no closed-end premise is needed. This is stronger than injectivity merely on ordinary relative homology cycles.

However, the theorem compares two elements in the same original graph-labelled module after their images under one specified inclusion. It does not identify classes in two differently labelled source modules, and it does not identify the original solution square with the square formed by adjoining its collar.

## Exact existing collar and cap contracts

The sources read at production `f4519e1c1770ac917fb9a1fc95e304888a32ec63` include:

- `NativeContinuationBoundaryCollar.lean`, `14cd28964e4d099d2111693575b0164e24023ee1`.
- `NativeContinuationBoundaryCollarSewing.lean`, `e53e1a55b84a7e2fa69c1011e50cda9fe0d7d64d`.
- `NativeContinuationEndpointActualSewing.lean`, `3ed016404a009205b6d248d89b438ae6eec991ce`.
- `ContinuationCollaredClass/ActualTransverseCorrection.lean`, `72a6fef47467186f674404b72e0d88c0a4f46ac7`.
- `ContinuationCollaredClass/TransverseCorrection.lean`, `cdf6977c25f6171acba149e463aca959890413b0`.
- `ContinuationCollaredClass/ClassIdentification.lean`, `d3e8839c872c5a74a8dfe66032d83b39924c3e6f`.
- `ContinuationCollaredClass/RelativeClassDifference.lean`, `8fc02d7896b50596e6af172dec25ba2f9594c6a6`.
- `ContinuationCollaredClass/WholeStripComparison.lean`, `8049e1321563579c6f12fc34a7659da1be60cfdc`.
- `ContinuationCollaredClass/SewnCompactTail.lean`, `19294cd7445423d1f11dc0480ef57055044711d4`.

The original collar is literally the planar band
`(s,t) ↦ ((graphParam(height outgoing incoming (t * clock s)) (u(s,0)).re, compact₁), compact₂)`.
Its compact factors are those of the original lower trace at the same s. `nativeCollar_one` identifies its attaching side with that exact lower trace; `nativeCollar_zero_mem` puts its lower side on the outgoing graph.

`actualCollaredSquare` places that band on the lower half and the full original square on the upper half. The output and input theorems explicitly return the original endpoint chord with its planar band, controlled by the corresponding original endpoint clock. They do not say the full collared endpoint equals the raw chord. Even if a raw zero-Hamiltonian endpoint chord is constant, its added planar band need not be constant.

Every late retained capped window is identified with `actualSewnWholeClass` in
`stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U`.
The exact existing identity is
$$
 [\mathrm{sewn}(u)] = [\mathrm{collar}(u)] + Q_1(u) - Q_0(u).
$$
Here `Q_s` is the explicit full-end square `actualCollarEndCorrection ... s` for the original transverse smoothing. No Q_s is individually set to zero. `actualSewnWholeClass_sub_eq_original_of_endClocks` cancels these corrections only after proving equality of the complete original ordered chord paths and equality of the original endpoint clock values. The selected/relative cap applications retain their original cap records and allow independent sufficiently late cuts.

These are the correct contracts for the paper's fixed-outgoing-graph class. They are not yet an equality with `coefficientView.polygonClass`, whose square is exactly `u.map`.

## Precise remaining raw-to-collar transport

A useful next adapter can be stated without any new PDE, energy, image-smallness or homological injectivity premise. Let C be the literal `actualCollaredSquare`, let U be `u.map`, and let i be the actual outgoing-graph inclusion into the common coefficient pair. Define the explicit continuous homotopy
$$
 H(\tau,s,t)=C\bigl(s,(1-\tau)t+\tau(t+1)/2\bigr).
$$
Then H(0)=C and H(1)=U by `collaredSquare_original`. Its upper side remains the original upper trace. Its lower side is precisely `nativeCollar(s,\tau)`, so its compact factors prove membership in the actual common lower support for every tau. This uses the literal product-support definition already proved in Geometry; it does not require the ambient homotopy to preserve a single graph at intermediate tau.

For each exterior end e=0,1, let E_e(tau,t)=H(tau,e,t). The sufficient signed integral identity is
$$
 [U]_{\mathrm{coefficient}}
   = i_*[C]_{\mathrm{outgoing\ graph}}+[E_1]-[E_0].
$$
The sign is the same right-minus-left convention as `signedSquareClass_boundary` and the existing transverse-reparametrization correction. This displayed formula is the precise next theorem to prove, not a claim that it already exists in the inspected sources. The existing fixed-end homotopy theorem cannot be applied directly: the full exterior paths of H generally move. A general labelled-square homotopy correction, or an equivalent explicit collar-sewing calculation, is needed.

For two supplied strips with the same full ordered chords and equal endpoint clocks, their E_e maps are literally equal by the existing endpoint readbacks. Thus their differences satisfy
$$
 [U]-[V]=i_*([C_U]-[C_V]).
$$
This is sufficient to pull a difference equality back through the newly proved injective i_*. For a matched finite chain, one instead proves equality of the two E maps at every matching intermediate full chord and clock, then telescopes them, leaving only the prescribed exterior corrections. The existing cap correction Q_1-Q_0 is a separate, already formalized step and must still be transported or canceled with its actual signs.

For frozen boundary bubbles, the common-label node class is the inclusion image of the actual frozen-pair class. An outgoing-graph representative must be explicitly defined and identified before placing all node terms into the outgoing module. Vertical ambient graph transport provides a concrete route for a lower-boundary disc, with the original frozen profile and compact factors retained. Its full endpoint corrections cancel when its two complete collapsed ends agree; this cancellation should be proved rather than inferred from zero area. Spheres use their actual absolute class. The supplied frozen brane or complex structure need not be replaced, and no PDE is asserted for a transported continuous representative.

## Paper fidelity and practical burden

The new manuscript says at lines 1731–1745 that the collar fixes the lower graph and that limiting parametrized endpoint paths and boundary-plane identifications depend on the fixed endpoint data; it then uses cancellation in a relative difference. Lines 1923–1931 require the geometric capped, labelled class equality before the coefficient character, retaining the original endpoints, caps and weight. The action record makes the same demand for extracted limits.

Those statements agree with the existing exact correction-chain contracts and with the adapter above. I found no paper change required by this review. The remaining task is a bounded continuous labelled-square transport and finite telescoping proof, followed by its actual moving-node attachment. Neither common-coefficient class conservation by itself nor equality after area/Maslov/weight evaluation discharges this step.
