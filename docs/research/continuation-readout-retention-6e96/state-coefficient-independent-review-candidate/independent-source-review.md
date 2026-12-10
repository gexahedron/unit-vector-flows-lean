# Independent review of the full state coefficient construction

Status: **mathematical source review PASS; bounded API review with the explicit elaboration qualifications below. UNCOMPILED.** No Lean or Lake command was run. This report does not assert that a new theorem has elaborated or passed the kernel.

Reviewer: witness_geometry, independently reviewing the three root-written owners at commit `295839632d6f696585f4489feb8bf475454bdaa1`. Review completed on 2026-12-10 at 20:39 UTC. The reviewer authored only the separately disclosed, root-authorized retained-state binder/index amendment. Its independent delta review is a separate obligation.

## Exact source boundary

All three complete immutable source files were read, not only theorem names or selected excerpts. Exact source and dependency identities are in `provenance.json`.

| Owner | Reviewed original SHA256 | Result |
| --- | --- | --- |
| SpatialCoefficientFirstJetLp | `b16668d1f1391df5200addc88bce1865f19ca3bb0c2a0c098c16b4e43277f8df` | Full four-term mathematics passes; two local max-bound annotations are recommended below. |
| NativeFramedSectionCentreCoefficient | `1d016ea0cfa1918ccfc1963231cdc807eaad0ed5fa5936f0c7a7c4bcc3fe4066` | Mathematics and inspected production APIs pass. |
| NativeRetainedContinuationStateCoefficient | `63a50635110f4205435eac7e6ff220dec45a370cb14ec0a14005746aed308b35` | Mathematics passes; authorized binder amendment produces `14f252c5f04bb416c23784ea48166d57eb7f057232a4bca7c23c00378ae84e8e`. |

The amended retained owner is 6,854 bytes, 133 LF lines, Git blob `4ac49186c7e67ccd0b447eab1f2e047e3487d346`. The generic and preglue owners are unchanged in this checkpoint. The parent remains immutable.

## 1. Actual essentially bounded four-term coefficient

`JainFirst.Analysis.exists_spatialCoefficientFirstJet_lp` constructs an actual element of `Lp ((E × E × E) →L[ℝ] E) ∞ ν`. Its a.e. evaluation is the literal four-term spatial first jet. It does not merely assume that the previously defined raw function is a bounded linear map.

For the supplied original background and coordinate state ξ, the compact set is
`closure (range background) × closedBall 0 ‖ξ‖`. Properness and boundedness make this compact, and the original strict margin `‖ξ‖ < radius` places it inside the unchanged coefficient domain. Compactness bounds G, DG and DF there. The proof defines the actual zeroth-order field by

`v ↦ DG(background(z), ξ(z))(0,v)(∂t ξ(z)) + DF(background(z), ξ(z))(0,v)`.

Thus the derivative of the principal coefficient acting on the transverse state derivative is retained. The derived bound is `max 0 BG * B + max 0 BF`; the principal field is bounded by `max 0 BJ`. Both use the original derivative bound for ξ. The production `exists_stripCRJetCoefficient_lp` then supplies the L∞ representative, including the longitudinal identity slot.

Continuity of the transverse derivative is needed only on the open strip. It follows from the supplied closed-strip smoothness, openness of the interior, and equality of within and ordinary derivatives there. The proof does not require a smooth extension outside the strip. The final chain-rule calculation identifies the partial fibre derivative of F, so the a.e. identity is exact. The production `boundedCompositionDomain` definition is exposed and is exactly the closure-of-range inclusion used here.

This theorem assumes proper normed background/fibre spaces, an open coefficient domain, smooth G/F on the original ball, a bounded smooth ξ with strict sup-norm margin, and a nonnegative bound on its actual closed-strip derivative. It derives existence of the coefficient; it does not export a numerical norm estimate for that coefficient or any inverse theorem.

## 2. Original retained-state derivative

`RetainedReadoutAt.coordinate_firstJet_bound` uses the compact readout domain, vertical injectivity, feature first-jet bound and physical readout first-jet bound of the same certificate g. The accepted `RegionalReadoutJets.exists_readout_coordinate_deriv_bound` supplies the coordinate derivative bound at the same C and x. The finite-dimensional ambient hypothesis is actually used by that analytic theorem; it has not been removed as an allegedly redundant assumption.

`RetainedReadoutAt.exists_stateCoefficient` freezes the literal original coefficients at the supplied current parameter a, uses `C.tube.fullBoundedValue x`, and retains `C.tube.radius`, δ and `C.planes`. The strict margin and derived derivative bound are obtained from g. There is no change of chart, coordinate state, parameter or represented map.

The actual completed derivative equality follows from the existing `retainedContinuation_state_fderiv_ae`, the weak/classical derivative identity at the same state, and `stripJetOperator_ae`. The reused relative-section theorem comes from the fixed-parameter affine identity that retains the actual offset `Ψ(0,a)`; it does not identify the relative section globally with a normalized section or set a equal to the original centre parameter. The nonnegative-weight premise is used by the weak/classical derivative theorem. The final longitudinal coefficient identity follows from the literal four-term expression.

No target derivative equality, coordinate bound, zero residual, or new witness is added as an input. The hypotheses do require the existing retained readout certificate for this exact C/x. This result does not supply that certificate for an arbitrarily chosen weaker chart.

## 3. Actual preglue centre derivative

`FramedSectionAt.exists_centreCoefficient` applies the generic coefficient construction to the zero coordinate state on the original fixed coefficient ball. The original background is admissible by `W.background_mem_domain`; the original radius is positive. The state derivative bound is zero.

The completed equality uses `W.hasFDerivAt_sectionMap_zero`, whose production proof differentiates `spatialSection + W.offset`. The actual offset remains in the section and is not assumed zero. The residual can therefore be nonzero at the preglue. At zero coordinate state the mixed DG term vanishes because the base-state transverse derivative is zero; the partial derivative of the actual zeroth coefficient remains. In particular this does not discard the moving-frame derivative already encoded in that coefficient.

The spatial linearization and raw-jet operator use the same W, original weight δ, exponent 4, boundary planes and target completion. No translation, gauge isometry, kernel statement or right inverse is introduced.

## 4. Explicit binder/index amendment

The original retained owner declared C/x as ambient section variables and used short positional `RetainedReadoutAt (X := X) incl C x` applications. Earlier hosted geometry diagnostics showed that this exact style can lose the dependent chart binder and cause state-index elaboration problems. The now-accepted geometry owner at `eef58a648dac0e91197484fffa725110bcd1be75` supplies the working explicit declaration-local pattern.

The amendment removes only the ambient C/x line. Each of the two theorem declarations then binds the same `{C : Chart}` and `{x : StripW1p δ C.planes 4}` locally and names every original `RetainedReadoutAt` index, including incl/C/x. It adds no premise or field and changes no state norm, weight, radius, brane, background or conclusion.

Both proof bodies, all imports/options, and every remaining source byte are unchanged. Exact forward and reverse text transformations were checked, and the complete unified delta is saved. This is an intended-type-preserving explicit-argument amendment; no comparison of successfully elaborated old/new kernel types is claimed, because these new owners have not been compiled.

## 5. Remaining elaboration observation

The generic proof's two untyped local `have h' := ...` expressions use `le_max_right _ _` to bound DG/DF. This repeats the earlier residual-reader inference pattern whose actual hosted diagnostic was repaired with explicit `le_max_right 0 BD`. The appropriate bounded specialization here is `le_max_right 0 BG` and `le_max_right 0 BF`.

The reviewer notified the root, who owns that generic source, and did not edit it. This is historical-diagnostic-backed static advice, not a reproduced failure of the reviewed generic bytes. It does not affect the mathematical argument. A subsequent root-owned proof-only annotation should be recorded as a separate exact delta before the fresh compiler gate. No heartbeat or warning policy change is recommended.

## Scope and remaining work

The source-written public inventory is four theorems: one generic construction, two retained-state theorems, and one preglue-centre theorem. There are no named private theorem helpers in these three owners. The retained owner has two named local proper-space instances and an anonymous Fact instance; the preglue owner has an anonymous Fact instance. A future actual-origin audit must inspect generated declarations rather than infer its count from this source inventory.

This package supplies genuine bounded coefficient representatives and exact completed derivatives. It does not establish coefficient smallness between different patches, cutoff commutator bounds, phase normalization, a gluing right inverse, or completion of action #213. The manuscript-level geometry is preserved: the arbitrary actual central coordinate state is not replaced by zero, and the non-solution preglue is not treated as a solution.

All source checks were read-only except the explicitly authorized isolated retained-source amendment and review artifacts. There was no compiler, workflow, manifest, production source, cache or blueprint mutation. Fresh source-bound compilation, exhaustive origin/axiom output, and independent actual-contract review remain required.
