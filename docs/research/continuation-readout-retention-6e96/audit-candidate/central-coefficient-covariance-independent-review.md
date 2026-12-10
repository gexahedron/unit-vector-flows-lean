# Independent review of actual central coefficient covariance

**Result: PASS for the mathematical argument and the inspected direct API applications. The source and its research dependencies remain uncompiled; this is not a kernel or fresh-audit acceptance.**

## Exact reviewed source

Reviewed [commit 689a61655c8a5a1f27812484b6795832b0bdb5c1](https://github.com/gexahedron/unit-vector-flows-lean/commit/689a61655c8a5a1f27812484b6795832b0bdb5c1), logical module `JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance`, stored under `docs/research/continuation-readout-retention-6e96/central-coefficient-covariance-candidate/`.

The full 297-line source has 16,604 UTF-8 bytes, SHA256 `fdcbfdbe4f07b4da2e49ba8a8114976ded4e771182fdb9547521dc6fc79c08af`, Git blob `14c7a6488ca2b098a95b04085898e49122ba8730`. I read both private helpers and both public signed theorems. The review binds the immutable commit, without claiming that an existing branch ref advanced.

The localized intertwining dependency is the separately reviewed source at [48bbd002c8f9523388abb60e2183f42d83d2a363](https://github.com/gexahedron/unit-vector-flows-lean/commit/48bbd002c8f9523388abb60e2183f42d83d2a363), SHA256 `dd413ec834eeb4046ad4dc22693d793a58538b16e158136ccadbf538c589aaf9`. The point-frozen continuation helpers are the original `NativeSelectedContinuationReadoutGeometricJet` source, SHA256 `2e9dc74db2595da2526075b1a1a668ffca832d64eb6f97b7a6b841c6bb4ac9bf`, blob `e8626b87b9a01643feb98be684d3551b3ee15ae6`. ActualCollars, UniformJets and RegionalFrame are the frozen blobs `46a9b53efe8a40021e0b68fc6620d8cd53f530d1`, `b9621445873293cc150a35b5b0eb5bc76ec2cb82` and `38b7e7ee7233848629204771fecf5f89a7f9c713`.

## Same original data and actual finite symbols

The conclusions keep the original retained continuation chart C, its actual core state x, the same Hilbert parameter a, original weight delta and original continuation solution w. They use the literal framed preglue member `T.frames R hR`. The continuation component is evaluated at the original source point with shift zero.

The component symbol is evaluated at its actual bounded coordinate `C.tube.fullBoundedValue x`, the actual background, and its actual transverse derivative. The preglue symbol is evaluated at the literal framed center, hence at coordinate zero and transverse derivative zero. There is no substitution of the component chart center for x.

The two fields are exactly `componentToPreglueReadout` and `preglueToComponentReadout` for those data. Their complete `stripFibreJetField` actions remain in the statements. Consequently the two identities include both source derivatives of the moving frame and all four terms of the finite coefficient linearization. No constant-frame or principal-symbol approximation is used.

## Finite coefficient bridge without a zero assumption

The first private helper constructs a neighborhood of fibre zero inside the original fixed coefficient domain. Smoothness of the principal and zeroth coefficients supplies the derivative inputs. The literal `principal_native` and `zeroth_native` fields provide equalities on the original whole fibre ball, hence the required fibre germs.

The point-frozen helper applications retain the original tube, continuation datum and evaluated source point. The call to the production `spatialCoefficientFirstJet_eq_shiftedPairFirstJet` has the original argument order and uses the constant zero coordinate. Simplification removes only that constant coordinate's transverse derivative. It does not discard a derivative of the zeroth coefficient or assume that the residual vanishes.

I checked the production bridge at blob `38143da754567182e6e3b9a3dfb3f5a5aeeea4df`. The direct `import all` of the exact GeometricJet owner makes its private pointFrozen datum, principal/zeroth/residual identities and continuation coefficient bridge available. A separate bounded review by the geometry author independently checked these same private-helper argument orders.

## Local physical and frame identities

The second private helper receives the actual physical source germ and a pointwise preglue residual zero. It obtains closed-strip smoothness of the component coordinate from the same native-solution certificate, and uses the constant zero coordinate for the preglue. Original tube-ball containment follows from the regional value theorem and the original positive tube radius.

The zero-coordinate readback follows from the continuous linear bounded-value map at zero. Combining it with the represented-map readback converts the physical source germ into the equality of the two actual tube-coordinate maps near the evaluated point.

The already derived uniform readout result supplies smoothness of both actual frame fields. At nearby points, the physical germ gives the point equality required by the two readout-to-frame theorems. The existing full-bounded-value frame identities then identify both finite fields with the exact original tube-frame compositions. These identities hold as neighborhood germs, which is the scope needed by the localized first-jet theorem.

No coordinate recovery Q, replacement chart, smaller radius, changed parameter or new physical-map equality is selected.

## The two residual zeros are derived in their proper scopes

For the component, production `shiftedPairResidual_fullBoundedValue_zero` identifies the shifted residual at its actual original coordinate with the actual frame applied to the represented physical residual. Its source is `SpatialTubeCoefficientFirstJet.lean`, blob `38143da754567182e6e3b9a3dfb3f5a5aeeea4df`. Point freezing, the original map equality and the equation of the same continuation solution give zero.

For the preglue, the constant coordinate reduces the shifted residual to its zeroth coefficient at zero. The production `continuationZerothResidualInFrame_eq_framed_origin` theorem in `NativeSelectedContinuationSectionCore.lean`, blob `d737e55aca33052efb120c46c49ab79a0b57235b`, identifies that quantity with the actual frame applied to the physical residual. The supplied local residual zero then gives the required zero. The unfolded `shiftedPairResidual` definition is explicitly exposed in the pinned `SpatialTubeShiftedHamiltonian.lean`, blob `8cb9d2fb27b2238a8dcc8f095e6aa8a362fa2a44`.

The two public theorems supply these private inputs from the actual negative or positive central collar. The strict inequalities are respectively s > -R/2 + 1 and s < R/2 - 1. The existing collar theorem gives the physical source germ, and the original `T.preglue_at.at_length.off_splice` statement gives the preglue residual zero at that point. There is no global preglue equation premise and no claim that the residual vanishes on a transition window.

## Orientation and scope

Applying localized intertwining in the forward direction gives D_preglue(Jet(Fwd) j) = Fwd(D_component j). Swapping the actual tubes, coordinates and frame germ gives D_component(Jet(Rev) j) = Rev(D_preglue j). The final coefficient-bridge equalities are composed in those exact directions.

The stated finite-dimensionality, boundaryless model and nondegenerate form are explicit geometric inputs. No desired coefficient estimate, frame bound, completed inverse, index assertion or covariance conclusion is supplied as a premise.

The new owner spells its strip domains explicitly and binds C and x locally. Some frozen research ancestors still contain the bare strip-domain or section-binder patterns now exposed by compiler diagnostics elsewhere. Their faithful elaboration repairs and an actual complete package check remain necessary. This report does not certify those ancestors as compiled.

This establishes a coherent source argument for the two local finite-symbol identities. Attaching them to actual almost-everywhere representatives, completed source/target maps and the final sliced-inverse construction remains separate work. The full breaking sliced-inverse action remains Open.
