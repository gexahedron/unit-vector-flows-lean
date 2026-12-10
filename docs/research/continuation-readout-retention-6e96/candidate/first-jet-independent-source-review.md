# Independent source review: actual continuation first jets and derivative conjugacy

Reviewer: `evidence_review`.

**Decision: PASS for the stated mathematical implications and source/API comparison. These are UNCOMPILED research candidates. This report is not elaboration, kernel acceptance, exhaustive axiom acceptance, or closure of a blueprint action.**

## Exact reviewed package

The production/API reference is `4152c8c12dfbdfed2709d3403e1e2b4870d8000f`. The reviewed six-file geometry snapshot was published outside production at `81c6c478d26e09ee3f00d11b8fac70289911f59e`. The completed-equivalence dependency is bound by its exact source hash below.

The three-file research checkpoint supplied for this review is `4cdfecc4448a6d5a30b767b5b721bef5b0369f7c`, tree `7ded58ae0444ef401d516a6e3d0ff72ebd26fa8d`. It records an uncompiled research snapshot, not a compiler producer or accepted implementation. This decision binds the exact mathematical source hashes below.

| Candidate under `JainFirst/Pairwise/` | SHA256 |
|---|---|
| `NativeSelectedContinuationReadoutGeometricJet.lean` | `2e9dc74db2595da2526075b1a1a668ffca832d64eb6f97b7a6b841c6bb4ac9bf` |
| `NativeSelectedContinuationRelativeStateDerivative.lean` | `0a29216cc924cde8bd0f56ab9358d54bf5486bf9aba0b8c4d373c5f8785b7a5d` |
| `NativeSelectedContinuationReadoutDerivativeConjugacy.lean` | `4b4cb1cdd2229e6252b72fe69797f5d3544b7aba10604db8faefb6b4eb35457a` |
| Frozen dependency `NativeSelectedContinuationReadoutCompletedEquiv.lean` | `2beee02c51716fee43b3ffc6b979a55e33b81540fdfd8d8d3441184cbe910fac` |

The three new files contain 313, 167, and 154 lines respectively. Their frozen author review has SHA256 `7fde0e2e9ae7aa3cb69df1ead341731ec8c0e2646714c3232e2b1135cc8f0fb3`; the original local provenance record has SHA256 `62fbbed62c53680bee89a9a33ad16692b5af670a1c8b7f416880cf1f091bcc35`. A public rendering may replace internal locators in that record with logical source paths if it is labelled derived; that does not change the mathematical source hashes.

All 21 production API files listed in that provenance record were independently compared with immutable Git objects at `4152`; every recorded hash matches. All prospective imports resolve against that source, the frozen research overlays, and the pinned external package.

## Fixed-source-point Hamiltonian freezing is local and faithful

The private `pointFrozenStripData D z` holds the evaluated source point `z` fixed and packages exactly the target functions `H(z, ·)` and `J(z, ·)` as an ordinary datum with constant auxiliary time. Its smoothness, tameness, and invariance come from the corresponding fields of `D` at that same source point.

The candidate proves equality of the auxiliary residual and the actual continuation residual at `z`. It also proves equality of the principal and zeroth tube coefficients at `z` for every fibre displacement, treating the inside-ball and outside-ball branches of the original definitions. On the original open fibre ball these equalities give the full coefficient germs around the actual displaced coordinate. Consequently their target/fibre derivatives agree; a mere equality of coefficient values at one displacement would not have sufficed.

The production `shiftedPairFirstJet_intertwines` signature requires residual zero only at its single evaluated source point. Its proof differentiates the Hamiltonian vector field and almost-complex structure in the target variable there. The candidate supplies exactly those pointwise zeros from the native equation of the same continuation solution. It never asserts that this solution solves the auxiliary ordinary equation at neighbouring source points.

The source derivatives of the original tube, coordinate fields, and actual frame-change field are unchanged. Freezing the source argument of H and J does not discard a term from this state variation: that variation holds the source point fixed. The reused geometric identity retains the mixed tube derivatives and both ordinary source derivatives of the actual frame field.

I also inspected the pinned external `ContMDiffAlmostComplexStructureFamily.comp`, `ofContMDiff`, and `tangentEndomorphism` definitions. The private packaging uses their actual signatures and the same reduction pattern already used in the production continuation conversion.

## The complete off-centre symbol is retained

For the retained background `b_C`, current parameter `a`, and original coordinate field `ξ`, the symbol is

\[
\mathcal L_C(z;j)
=j_s+G_a(b_C(z),\xi(z))j_t
 +\bigl(D_vG_a(b_C(z),\xi(z))[j_0]\bigr)(\partial_t\xi(z))
 +D_vF_a(b_C(z),\xi(z))[j_0].
\]

The principal-derivative term is present. It is necessary at a displaced state and cannot be replaced by the centre's three-term linearization.

`continuationCoefficientFirstJet_eq_pointFrozen` derives differentiability of the literal coefficients on their original open domain, proves the two fibre-germ equalities there, and applies the production coefficient-to-geometric-first-jet theorem. No symbol equality is assumed as an input.

`continuationReadout_geometricFirstJet` then uses the original full bounded coordinates of `x` and `y`, their original tube balls, and equality of their whole represented physical maps. The previously reviewed frame identity supplies the genuine geometric frame composition throughout the closed strip. Both shifted residuals at the evaluated point vanish by the same native solution's equation, so the production geometric theorem yields

\[
\mathcal L_{C'}(z;\mathcal J_M j)=M(z)\mathcal L_C(z;j),
\qquad
\mathcal J_Mj=
\bigl(Mj_0,\;Mj_s+(\partial_sM)j_0,\;Mj_t+(\partial_tM)j_0\bigr).
\]

The zero-residual condition is derived and essential: it removes the derivative-of-frame term multiplying the residual. This is not an assertion of covariance at arbitrary nonzero residuals.

The almost-everywhere version uses the existing uniqueness of the weak derivative of the same full bounded coordinate. With explicit `0 ≤ δ`, both transverse classical derivatives are identified with the original completed weak readers. The resulting almost-everywhere statement quantifies over every jet at each retained point, so it can later be applied to the actual measurable raw jet of a completed variation.

## The original relative-section normalization is handled exactly

The production coefficient record identifies `C.sectionMap` with `spatialRelativeSection` based at the original `C.centreParameter`, with the original cutoff value 1. It does not identify that section with the normalized spatial section at a different current parameter `a`.

The candidate correctly derives, for every `b` in the whole original region,

\[
C.\mathrm{sectionMap}(b,a)
=C.\mathrm{sectionMap}(0,a)+S_C^a(b),
\]

where `S_C^a` is the existing normalized spatial section formed from the literal retained coefficients at `a`. The target-vector offset is retained and is not assumed to vanish. The current parameter and the original reference parameter remain distinct throughout the argument.

The required reference-centre zero is derived by applying `nativeContinuation_centerCoefficient_zero` to the literal `C.centre`, `C.centre_map`, background, and zeroth-native identity. That production theorem uses the centre's native equation and extends the zero coefficient to the closed strip by continuity.

Tail freezing is also derived. `nativeContinuation_coefficient_freeze` uses the original admissible family's exact negative and positive collars and the literal zeroth-native identity, for every displacement in the original fibre ball. Region membership supplies that ball condition for each completed state. The proof therefore establishes the uncut relative formula for every regional `b`; it is not limited to the centre, the one selected state, or a smooth-core representative.

Applying this uncut formula at state zero identifies the existing target vector `C.sectionMap (0,a)` with its weighted zeroth coefficient almost everywhere. This is the exact premise of `spatialOffsetSection_ae`. It introduces no new integrability assumption. Comparing the two completed formulas with `Lp.ext` gives the region-wide affine identity.

The region is open. Its neighbourhood at the actual state supports eventual equality of the original section and the constant-plus-current-section function. The supplied equality has the correct orientation for `HasFDerivAt.congr_of_eventuallyEq`. Differentiating the constant addition then identifies their actual Fréchet derivatives at that same state. The production `spatialSection_fderiv_ae` supplies all four terms above.

This relative-section derivative module requires no new readout certificate, end-jet estimate, native solution at `b`, or surjectivity hypothesis. Its retained chart centre is used only to derive the reference normalization. The statement is valid at every original regional state and every current family parameter.

`compile_monitor` independently reviewed this normalization module against its frozen production APIs and reached the same source-review PASS. The separate report is `relative-state-derivative-source-review.md`; it checks the original reference/current parameter distinction, derived all-displacement freezing, the completed offset equality, eventual-equality orientation, and all four derivative terms.

## Weighted completion and actual operator conjugacy

The completed conjugacy uses exactly the source and target equivalences from the frozen completed-readout extension. Both are constructed at the original `C,x,C',y`, the same weight `δ`, and the same solution `v` with its original `hEnd`.

The source action is the full product-rule field on the production raw weighted jet, whose convention is

\[
e^{\delta|s|}(\xi,\partial_s\xi,\partial_t\xi).
\]

Both derivative slots and their product-rule terms remain present. The target action is multiplication by the same actual frame field on the original `StripLp (E := E) 4` space. Neither space, weight, plane assignment, or completion is replaced.

For an arbitrary completed variation, the operator proof combines the two actual derivative formulas, the exact source transport formula, the target multiplication formula, and the derived symbol identity. `Lp.ext` yields the equality of continuous linear maps

\[
D_y\bigl(C'.\mathrm{sectionMap}(\cdot,a)\bigr)\circ e
=t\circ D_x\bigl(C.\mathrm{sectionMap}(\cdot,a)\bigr).
\]

The proof does not substitute either chart's central `stateLinearization` for an off-centre derivative. No completed conjugacy or first-jet covariance hypothesis is inserted.

The surjectivity corollary uses the actual source and target equivalences in both directions. It proves an iff between the two displayed derivatives; it does not assert unconditional surjectivity of either operator. The forward direction lifts through the source equivalence and cancels the injective target equivalence. The reverse direction uses target surjectivity and then source regularity. No Fredholm premise or index argument is needed for this iff.

## Explicit assumptions and limits

The geometric and completed conjugacy statements explicitly require `form.IsNondegenerate` and a boundaryless manifold model, as required by the reused geometric theorem. They also retain the finite-dimensional readout setting, one original family and actual parameter, one original nonnegative weight, common target embedding and full boundary-brane data, certificates on the exact two charts, core membership of the exact states, equality of both whole represented maps with the same native solution, and that solution's end jets. These requirements are visible in the statements, not hidden in an adapter. Concrete symplectic, boundaryless instances must supply the first two when this interface is applied.

The result concerns two charts of one whole continuation component. It does not compare a preglue with a component from collar-only equality, supply uniform bounds over neck lengths, prove a decaying defect, construct a global parametrix, or close the one-phase sliced inverse. The stronger geometry certificate still has to be retained through the selection that produced the actual regularity witness; this package does not modify a selector or enrich an already erased witness.

The normalization issue found here is an interface distinction, not a demonstrated contradiction in the paper. Keeping the actual offset and the principal-derivative term is the faithful repair at the formal interface. No paper edit was made or justified by this source review alone.

## API and validation boundary

The pinned external family source is `TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Family.lean` at TauCeti revision `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, SHA256 `704147fe31e770e62df67325cac48afc2793563f770cbaeb2fecf83e40135eb9`. Its read bytes equal its tracked Git object and its revision matches the repository's pinned manifest.

All new imports precede module documentation. Private production helpers are accessed through `import all`. Source inspection found no proof placeholders or new axiom commands and no remaining concrete mathematical or source-level API blocker. These checks do not certify elaboration, implicit binder retention, or emitted axiom sets. The normal fresh owned-root gate and exhaustive contract/axiom review remain mandatory before mathematical acceptance.

No compiler, production edit, change to a frozen previous package, selector edit, or workflow mutation was performed for this review.
