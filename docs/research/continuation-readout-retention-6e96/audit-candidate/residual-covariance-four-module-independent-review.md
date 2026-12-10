# Independent review of the four-module residual covariance core

**Result: PASS for the reviewed source mathematics and inspected APIs. All four implementations remain UNCOMPILED. No kernel acceptance, executed audit, uniform estimate or completed operator theorem is inferred from this review.**

## Frozen scope

I read all 939 physical lines of the four modules at `b9f7bbdd6471de7aa3dad47fe0bbb2fe03cc9771`, under `docs/research/continuation-readout-retention-6e96/residual-covariance-candidate/`. Each exact public readback matches the following SHA256 and Git blob.

| Logical module suffix | Lines | Bytes | SHA256 | Git blob |
| --- | ---: | ---: | --- | --- |
| Analysis/TubeHamiltonianResidualCovariance | 189 | 11014 | `242ad38d8819bd08b29f512d6d323e5a7f30173b1161f6da01d3034f7b63aae1` | `f158ed311ef5b257200509bc60c21a5c650fd1e4` |
| Floer/V4/PairExistence/SpatialTubeAmbientPairJet | 221 | 10652 | `048cabe0bfcdaa94d31df89f1f3c2299cbe9c1422ba98a1ae87227419970c229` | `3f21081b798a5ae7b8b850d6d0c398c8e4d486df` |
| Pairwise/NativeContinuationPreglueOrdinaryAmbientJet | 202 | 10690 | `3aabbf6473b6e73471286f62e50cdcdecc068a0eaa43cbba8ffafd7428f48c2f` | `71d22dfe4ebc8eadd7ab2f346dc08920f146e14b` |
| Pairwise/NativeContinuationPreglueOrdinaryResidualCovariance | 327 | 18729 | `8ff5e22e0d3f8a7f3cf92eeebf5600f7eebd9740e130f87340afbf15f90d00d7` | `d4850700516f3619c35384bb80523977579b3c42` |

Each logical module starts with `JainFirst`; each source path ends in `.lean`. The explicit source inventory is 17 public theorems, five public definitions, one private helper theorem and five local instance commands. Generated declarations and actual axioms have not been enumerated by Lean.

[Reviewed four-module checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/tree/b9f7bbdd6471de7aa3dad47fe0bbb2fe03cc9771/docs/research/continuation-readout-retention-6e96/residual-covariance-candidate).

I also checked the public comparison to `5cbbdccb59a0d003aa8e0c1a0b59acbf56858d95`: that child adds two other implementation files and changes three documentation files. These four sources are unchanged. This report therefore also applies to their exact copies there. It does not review the two added bound/splice-covariance modules or their new conclusions.

## 1. The retained product-rule term

Write A_i for the vertical derivative of the actual physical tube, L_i for its literal common-metric Gram left inverse, R_i for its actual ambient Hamiltonian residual, and η_i for a coordinate variation. The new definition is the continuous linear map

`K_i(η_i) = (D_x L_i[η_i]) R_i`.

The first generic theorem proves the full identity

`D_i(pointJet η_i) = L_i(ambientVariation_i) + K_i(η_i)`.

I checked the affine path of raw jets, the source chain rule along the actual tube family, the neighbourhood equality between the algebraic residual and the slice residual, the reader derivative and the continuous-linear-map product rule. This follows the existing production at-zero proof, but retains the reader derivative applied to the actual residual. No residual-zero premise remains. The `hev.symm` orientation in derivative congruence is the same one used in the production proof.

The second generic theorem compares two local physical source germs and their local ambient variation germs. Those hypotheses identify the ambient variations, including the derivatives of the variation field. The existing `smoothLeftInverse_eq_of_range_eq` theorem gives the equality of the two common-metric readers after change of frame on the entire ambient space. Thus, with T = L_1 A_2, the result is exactly

`D_1(pointJet η_1) = T(D_2(pointJet η_2)) + K_1(η_1) - T(K_2(η_2))`.

Both signs and the direction of T are correct. The proof does not require the ambient residual or ambient variation to lie in the common range. That is precisely where using the same fixed Euclidean identifications for these two Gram readers matters. It does not equate the different ambient extension used by the native ordinary reader with this common-metric reader.

A second bounded review independently checked this generic part, the literal production Hamiltonian convention, germ orientation and same-range identity. Its report SHA256 is `3ad4d30029b5e80a6f251770b0b100bfe4fa5fd200bc43dd088119d6e18f8ec1` (5,575 bytes). It is source/API review, not compiler evidence.

## 2. Literal physical tubes and all four symbol terms

`ambientShift` is the actual embedding of the unchanged tube at the affine source point `z + (shift,0)`. Its value, vertical derivative and horizontal derivative are identified directly with the original tube and its original frame. The source shift preserves the transverse coordinate. The frame-reader identity is proved only on physical embedded tangent vectors, where it follows from vertical injectivity and the original frame inverse; it does not assert an unjustified equality on arbitrary ambient vectors.

`tubeResidualH_ambientShift_eq_pair` uses the explicit ambient compatibility of the original almost-complex structure and Hamiltonian field. On every point of the original fibre ball it identifies the entire nonlinear three-slot residual with

`xs + pairPrincipal(x) xt + pairZerothResidual(x)`.

Both horizontal derivatives and the Hamiltonian subtraction remain present. The zeroth residual may be nonzero. The algebraic rearrangement uses the native frame, its actual inverse and the fact that the horizontal shift preserves time.

The separate derivative theorem for `coefficientJetResidual` retains all four terms: the longitudinal variation slot; the principal operator on the transverse variation slot; the derivative of the principal operator in the value direction, applied to the current transverse state; and the derivative of the zeroth coefficient. It does not specialize the current transverse state to zero.

## 3. Exact original ordinary and preglue coefficients

The sphere-product adapter retains the original hypothesis

`P.hamiltonian = (mixedStageRoundData axes).hamiltonian`.

It derives the ambient Hamiltonian and almost-complex compatibility from the production height and round-structure theorems. Smoothness is used at the actual physical sphere-product point.

For the ordinary section, the germ equality uses the original `CompletedPhysicalSection C`, its literal background and coefficient domain, `C.compactTube_eq`, and the production `completedSection_coefficients_eq_pair`. Only the value slot is restricted to the original open fibre ball; the two derivative slots remain arbitrary. Taking the genuine raw-jet derivative then gives the original retained four-term ordinary coefficient at the translated source point. The tube, frame, background and weight are unchanged.

For the preglue section, `W.principal_native` and `W.zeroth_native` identify the literal fixed coefficients with the same original continuation tube. `continuation_coefficients_eq_pair_of_exact` then uses the explicit original `K.ExactOnStripData P S` at z. The comparison is a fibre/raw-jet derivative at this fixed source point, so no unstated openness of S or derivative of a source-restricted equality is used. The entire original-radius fibre neighbourhood is available, with `W.tube_radius` supplying the exact radius equality. No equation for the preglue is assumed.

## 4. The actual local frame covariance adapter

The final module takes the original C and W, a coordinate field ξ smooth at the displayed interior point, membership of ξ z in the original C.tube radius, and the local physical germ

`C.tube.tube(q + (shift,0), ξ q) = stripMap centre q`.

These are the certificates supplied by original recovery. The theorem does not select a new Q, C, state or radius. Its arbitrary ξ parameter allows the unchanged original recovered field to be substituted. It is not itself a new existence theorem for Q or a neck-uniform family.

The source derives, rather than assumes, local smoothness of the two actual finite frame fields M and N. Smoothness uses the literal bounded feature maps, actual finite derivative, injectivity of the original preglue frame, and membership of the original ordinary coefficient domain. No norm bound on M, N or their derivatives is a premise of the covariance theorem.

At a physically coincident point, the already reviewed actual-frame identities show that M and N are opposite frame compositions. The adapter uses these to derive both ambient vertical identities, then equal vertical ranges. Nearby physical coincidence follows from the recovery germ, and nearby original-ball membership follows from ξ's continuity. These facts give the local ambient variation germ needed by the generic theorem.

To prove the assertion for every arbitrary raw jet j, the proof constructs a smooth affine variation η with `pointJet η z = j`. The private `pointJet_clm_apply` proves the exact product-rule identity for Nη, including both spatial derivatives of N. Thus the transported ordinary jet is the actual `stripFibreJetField N z j`, not componentwise multiplication by N alone.

The two derivative certificates supplied to the generic theorem are derived from smoothness of the actual tube residuals. The ordinary derivative is evaluated at the complete recovered jet `(ξ z, Dξ(1,0), Dξ(0,1))`; the preglue derivative is at the complete zero displacement jet of its actual centre. The final physical coefficient equality is

`preglue symbol(j) = M(ordinary symbol(stripFibreJetField N j)) + K_pre(j.value) - M(K_ord(N(j.value)))`.

The same original hH and exact continuation plateau remain explicit. The ordinary correction is evaluated at the same recovered state and its full first jet. This establishes a local finite-symbol identity retaining the actual nonzero residual correction; it does not yet establish a norm estimate or a completed weighted intertwiner.

## Inspected API bindings

The generic production source `StageGluing/BaseCorrection/Onto/Residual.lean` at `2a7ff96c61da7a23836c93b6dba507154f5fedbf` is SHA256 `ff3111fac32aac6ac88e0448d1a2613dc851ad816a147f486a65674e59da9b02`, Git blob `6f8b56437ceab99dffd3a8b8af49615d246f1212`. Its product-rule proof, raw residual definitions and ambient-variation congruence were read directly. The common-range reader theorem was checked in `CylindricalRegularity/Conjugacy/TubeResidual.lean`.

I also fetched and compared these seven inspected production parents at both that production baseline and the frozen b9f7 research commit; every blob and complete source byte matched:

| Repository path under JainFirst | Git blob |
| --- | --- |
| Pairwise/MixedStageCompatibleCoreSpatialCoefficientIdentification.lean | `d2f779b0c3a253178660d537db0c322215d76c4a` |
| Unconditional/ContinuationPreglueResidual/Frame.lean | `284cf15ffba6b12cf2420366e536dc81f78fedb4` |
| Unconditional/ContinuationPreglueResidual/Norm.lean | `bafc1b632c7de62f26a31bbc4e31422b508d63e8` |
| Unconditional/StageGluing/RightInverse/Retained/Comparison/Coefficients.lean | `cc0ca1fc6a9025c947097ba2e9a596d37ec9507d` |
| Unconditional/ContinuationBreakingSlicedInverse/PlateauCoefficients.lean | `79919ae0a924ac500c144f0f2fff26b2ff63b0cc` |
| Native/BlockF2FibreFieldTransport.lean | `3916fd09102fa859c96bc5e5f519f082319a9a7f` |
| Floer/V4/PairExistence/SpatialStripTube.lean | `619b8a8ad66453c57fb04cebc3b494ed4be683e9` |

The inspected research dependencies include the frozen ordinary finite-coefficient source SHA256 `2195bca7882684a7b1fcce226c8b5ccf3b1484400085ebc3e4208364020b4952` and typed-domain off-centre readout source SHA256 `fdd9925c59f544d068f67b7d9e4bea23a48fd8a6661b98ede5733f30a6169a45`. Their original witness/radius and actual frame/inverse contracts are used without weakening. Those dependencies are still research sources, so source inspection is not an assertion that a production import closure has compiled.

## Scope of the result

I found no concrete mathematical or inspected API blocker in these four frozen sources. The actual reader-correction norm bound, its uniformity before the neck length, the growing-overlap application, the boundary trace conditions, weighted model compatibility and a completed sliced inverse require their own proofs and reviews. The two modules added in the final six-file package are outside this report's scope. Actual elaboration, exhaustive actual-origin audit, full emitted contracts and independent source-bound compiler evidence remain required before formal acceptance.

No Lean or Lake was run for this review; no proof, controller, cache, shared branch or production manifest was changed. The full continuation breaking sliced-inverse action remains Open.
