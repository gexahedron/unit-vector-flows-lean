# Independent source review: actual ordinary splice recovery

**PASS for the mathematical and API source review of the four frozen modules. All four remain UNCOMPILED; this report gives no kernel, audit, or action acceptance.**

Reviewed public checkpoint: [d19f9d00f978e7f74ca47143b1fd4436cc43c908](https://github.com/gexahedron/unit-vector-flows-lean/commit/d19f9d00f978e7f74ca47143b1fd4436cc43c908), tree `37c69d38ede3f51d9d765be9ec8f8dc4f3569713`. The four files are under `docs/research/continuation-readout-retention-6e96/splice-recovery-candidate/`. Each complete public file was read back and independently hashed; every local file matches that public source and the author provenance. No source was edited.

## Exact source binding

| Logical module suffix | Lines | SHA256 |
| --- | ---: | --- |
| `Analysis.RegionalFiberDifferenceFirstJet` | 89 | `83c17191c83c122bf580e91b3134fa3438f8e374a3072560dadffa101de899e8` |
| `Unconditional.ContinuationPreglueResidual.AmbientFirstJet` | 246 | `db88272ed411038b0704c032de5cf6d57509db15b651cfb508886b887f9e536c` |
| `Unconditional.ContinuationPreglueResidual.AmbientOrdinaryDifference` | 296 | `e90f2505ec3295c1a55277b0c2ce8909daba8970bdb235c63f4dc8e33041efa4` |
| `Pairwise.NativeContinuationPreglueOrdinarySpliceRecovery` | 343 | `233a761a353377ab711e88e16339cf1a770fe1ef7fcaeff1779926426c7954c0` |

All module names have prefix `JainFirst`. The author review is SHA256 `5be9c9f506480e3a6ab40c6638bd695f11f0ce8e8ccd286dcbe57912d894192a`; the provenance is SHA256 `af500f975bca4c4c7b3a062029b69cf430b6cc742e84f100b0ab4f0275996a1e`. The inventory is eleven explicit public theorems, four public definitions, and two private supporting theorems. No actual generated-declaration count has been measured.

All twelve listed production inputs were read from immutable baseline `feb57f942cde3a9e2825a4074706e3d4eaa96a40`. Their Git blobs and SHA256 hashes agree with PROVENANCE.json. The review checked their actual hypotheses and conclusion shapes, rather than accepting matching theorem names as evidence.

## 1. Regional finite calculus

The first module correctly strengthens the application format of production `exists_fiberDifference_firstJet_bound`. The production constant is fixed from the smooth finite formula, compact parameter carrier, allowed fibre radius, and parameter-derivative bound. It precedes the actual parameter field, displacement field, and evaluation point.

At the point under consideration, the proof differentiates the genuine difference `Q(a(z),e(z)) - Q(a(z),0)` by the ordinary chain rule. The original strict gap r < rho puts the point in the open smoothness domain. Differentiability is required only at that point; there is no false whole-strip smallness premise.

The directional estimate is applied to the two source basis vectors using their actual product norms. Production `norm_plane_linearMap_le_directions` bounds the full source operator norm by the sum of those two values. The factor 3 is a valid conservative constant: one copy bounds the value and two copies bound the derivative directions. The resulting bound concerns the full Frechet derivative, not just a longitudinal derivative or a raw coordinate tuple.

## 2. Actual physical first-jet decay toward the full chord

The ambient error is literally `i(stripMap m z) - i(gamma(chordParameter z.2))`. The source proves that the original ambient chord tube at fibre zero equals this complete time-dependent chord, using the retained chart centre and actual chord-flow identity. Consequently its finite difference differentiates the full chord profile as well as the physical map. No vanishing transverse chord derivative is assumed.

The physical readback is established as an eventual equality on a neighbourhood of the actual source point. The value and full derivative are then transferred by that equality. The open-strip restriction justifies replacing within-derivatives by ordinary derivatives. The two physical-splice estimates use the production buffered coordinate germs and `eventually_cutoffCoordinate_C1`, which already includes both horizontal endpoints of the width-two window.

The negative coordinate is evaluated at z + (R/2,0), with the cutoff neck parameter R/2; the positive coordinate is evaluated at z - (R/2,0). The corresponding derivative identities are exactly the pinned Mathlib `fderiv_comp_add_right` and `fderiv_comp_sub` signatures. The resulting rate is exp(-rate * R/2), with the same input rate. The finite compact-ball radius used in this auxiliary estimate belongs to the original chord-coordinate neighbourhood; it is not a replacement for the retained ordinary tube radius.

## 3. Difference from the original translated ordinary component

The third module derives the matched end jets from production `negative_matchedEndJets` or `positive_matchedEndJets`, using the original `EndpointRateSupplier` at delta and the original exact collar. The common positive rate remains strictly greater than that same delta. Both the coordinate decay and the ambient ordinary-tail decay come from those matched certificates; neither is added as a new conclusion-shaped hypothesis.

On the negative window |z.1 + R/2| <= 1, the original ordinary component is evaluated at z + (R,0). On the positive window |z.1 - R/2| <= 1, it is evaluated at z - (R,0). The threshold inequalities put these points on the correct ordinary tails. In both cases the tail exponential is bounded by exp(rate) * exp(-rate * R/2). Absorbing exp(rate) into the constant preserves the common rate rather than weakening it.

The identity between the actual ambient difference and the difference of the two chord-relative errors is a global equality of functions: both longitudinal translations preserve the transverse coordinate, so their full chord profiles are exactly the same. The derivative subtraction therefore follows from actual differentiability of the two physical errors. The proof does not assume that the preglue solves the ordinary or continuation equation on the splice region.

## 4. One original-radius recovery and the literal frame centre

The final module instantiates production `exists_mixedStageCompatibleCoreSpatialRecovery` with the positive prescribed radius **exactly `C.tube.radius`**. Its core map and transport are the original strip and `C.frame`. The same `C.compactTube_eq` identifies the production canonical compact tube with the retained tube. No replacement completed section, chart, parameter, frame, or selected state is chosen.

The original `C.background_eq` gives the feature-derivative bound `2 * norm(C.background)`, also after the displayed source translation. The recovered field is the one concrete finite function Q evaluated on those original translated features and the actual ambient difference. Its fibre-zero value vanishes on the original compact feature range, so the regional finite-difference estimate yields the asserted value-plus-full-derivative estimate.

The existential order is faithful: Q, a positive rate greater than delta, and a positive bound precede every sufficiently large R and every original admissibility proof hR. Enlarging an eventual neck threshold to obtain ambient smallness does not shrink the retained fibre radius or change T.start or any retained data.

The pointwise physical identity is obtained by rewriting the actual `(T.frames R hR).centre_map`. Thus recovery returns the literal centre of that same frame at the same R and hR. The coefficient-domain certificate is derived by production `mem_coefficientDomain_of_tube` from the recovered point's membership in the original radius ball and `C.compactTube_eq`; it is not a new hypothesis.

The source-germ argument is also valid at the closed horizontal window endpoints. At the evaluated point the derived ambient norm is strictly below rho/2. Continuity keeps that strict bound on a neighbourhood, and openness keeps neighbouring points inside the transverse open strip. Recovery can then be reapplied there without requiring the neighbouring points to remain in the closed width-two window. This proves the full physical source-germ equality claimed by the theorem.

## Hypotheses and scope

The final adapters retain the literal ordinary `CompletedPhysicalSection C`, original graph/stage/axes/endpoint chords, original delta, actual matched continuation and ordinary strips, original chord-flow coordinates, and the original negative or positive breaking-frame family. They require the production endpoint-rate supplier and corresponding exact collar. No norm estimate, coordinate-comparison conclusion, preglue equation, residual-zero premise, translation isometry, or coefficient-domain membership is smuggled into those inputs.

There is an explicit type-class specialization: the final adapters assume finite-dimensional F to obtain `ProperSpace (F x (Point ->L F))`, whereas the generic breaking-frame interface accepts that ProperSpace instance directly. The chord-coordinate space X is also finite-dimensional, as required by the existing coordinate-end-jet estimate. These are finite-feature settings, not quantitative comparison assumptions. This review does not describe the final theorem as covering arbitrary generic frame feature spaces.

The conclusion is regional and pointwise on the original width-two splice window inside `openStrip`. It does not construct a global completed weighted coordinate state, cover the transverse strip endpoints, identify trace planes, prove full coefficient conjugacy, or construct a cut/patch inverse. No global preglue residual is set to zero. The previously isolated reader-residual correction remains necessary in the subsequent covariance calculation.

Likewise, identifying the retained ordinary finite coefficients with the original ordinary physical pair coefficients requires the production Hamiltonian equality in `completedSection_coefficients_eq_pair`. This package does not infer that equality merely from the existence of C; its author review states this boundary correctly. The original linearization, translation kernel, index and phase data are retained but no new theorem about their transfer is claimed here.

## API and validation conclusion

The review checked the production recovery quantifier order, compact feature map and derivative bound, coefficient-domain theorem, both matched-end-jet suppliers, both buffered physical coordinate germs, the actual frame-centre field, and the original chord-flow identity. The private `stripClosed_mem_nhds` helper is imported directly with `import all` in each using module. The other inspected helper declarations are public through their actual public import chains. The two Mathlib translation-derivative calls match their pinned APIs.

No concrete mathematical, visibility, or API blocker was found in this source review. Local equality, coercion, arithmetic and instance synthesis have not been executed by Lean and remain subject to a future compiler gate. No Lean/Lake/compiler or cache action was run; no frozen source was changed. The action `continuation-maps--breaking-sliced-inverse` remains Open.
