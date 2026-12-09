# Retained native-chart transfer: exact data assessment

Agent: ownership_and_target. Date: 9 December 2026. Read-only assessment; no peer implementation changed. This is a source/contract assessment, not an impossibility theorem or completed Lean proof.

## Finding

The existing `RetainedNativeChart` record does not expose the bounded geometric transition data required by the maintained completed-operator transport APIs. Its physical coefficient and zero-set certificates do not themselves give a proved weighted Sobolev chart transition to a separately constructed chart. The maintained moving regularity producer already constructs the necessary concrete compact geometry and then erases it from the final record. The shortest honest integration route is to retain that geometry with the same selected chart and carry it through regular-parameter selection.

I have not proved that index invariance is logically false for every possible record satisfying all its fields. The precise conclusion is that the necessary geometric bounds and differentiable transition are neither fields of the record nor consequences established by the current APIs. A topological zero-set homeomorphism cannot be used as if it were the missing derivative conjugacy.

## What the actual records provide

`SpatialStripTube` stores a bounded linear value reader, one positive radius, a physical tube, a continuous compactified tube, equality between their pullbacks, smoothness of the physical tube on the closed strip times the radius ball, fibre injectivity, and a pointwise continuous linear frame inverse to the fibre derivative. It has no field giving smooth compactified fibre derivatives, a uniform inverse-frame bound, bounded source derivatives of frames, or invertibility at the compactified strip ends. Smoothness on the noncompact physical closed strip alone is not a uniform estimate.

`ContinuationSectionCoefficients` stores a bounded finite-dimensional background, a smooth open coefficient domain, smooth principal/zeroth functions, exact native coefficient readbacks, literal section equality and literal linearization equality. Its `exists_stateCoefficient_bound` theorem bounds the native principal and potential of its own section. It does not record a finite smooth physical tube readout or any comparison of the tube frame with a certified compactified rotation frame. Boundedness of one equation's coefficients is not the required two-way geometric frame bound.

`RetainedNativeChart` adds the original centre, full endpoints and side supports, exact physical trace tangent equations, smooth section and both derivatives, Fredholm state derivative, onto joint derivative, coefficient record, original physical residual, smooth-core recovery, and a native zero-set homeomorphism preserving parameter and whole map. These are substantial physical certificates, but the homeomorphism is only defined on zeros. There is no ambient nonlinear coordinate-change function, its differentiability, invertible derivative, or actual two-way completed frame map in the record.

`NativeRegularAt` retains a witness chart C and represented state x. It explicitly gives the derivative at x, its Fredholmness and surjectivity, and equality of its index with C's centre index. It does not assert comparison with the derivative in any other chart about the same physical map. Its documentation explicitly avoids that assertion.

## Exact linear transition and obligations

At two states representing the same original physical solution u and the same original weight δ, the natural field is

`A(z) = newTube.frame 0 z ∘ (oldTube.frame x z)⁻¹`,

with the actual same-map tangent cast understood. Its reverse is the pointwise inverse composition. Pointwise inverse identities follow from the linear equivalences. The two exact lower/upper tangent readbacks give preservation of the corresponding moving trace planes. Smoothness along a smooth-core state is a local geometric calculation.

The missing global completion inputs are the following.

1. Both A and its inverse are essentially bounded on the original physical strip.
2. Their full product-rule raw-jet symbols are essentially bounded. This requires source first-derivative control, not only continuous compactified values.
3. The actual old section derivative at its represented state and the actual new derivative are realized by the corresponding raw coefficient symbols.
4. Those symbols satisfy the exact first-jet intertwining identity for the same original continuation datum. The root agent is developing this pointwise continuation naturality; it must retain the actual source coordinate and independent-data parameter.

The first two are the fields `valueBound` and `jetBound` of `StripFibreMap`. They are not furnished by `RetainedNativeChart`. A smooth-core coordinate is a smooth weighted W¹,⁴ state, but that alone does not bound its first derivative pointwise. To obtain such a bound from the given native solution's physical derivative bound, one also needs a uniformly controlled inverse vertical tube derivative.

For an actual finite smooth feature readout, these estimates are plausible concrete consequences: take the compact closure of the finite feature range and a strict smaller fibre ball containing the represented coordinate, use injectivity throughout that compact set, bound the inverse vertical derivative and its derivatives, and combine them with the retained first-jet background and the actual solution's full-end derivative bounds. This is exactly the kind of geometry retained in the maintained trine off-centre comparison.

The bare tube conditions allow degeneration of fibre derivatives toward a compactified end; continuous compactified tube values do not exclude it. A model tube of the form ε(s)x, with ε(s)>0 on finite s and ε(s)→0 at an end, illustrates why compact value continuity alone does not yield a uniform inverse-frame bound. This observation concerns the tube record; it is not presented as a counterexample satisfying every full native-chart field.

## Maintained transport APIs that can be reused

| API | What it proves | Additional input needed |
|---|---|---|
| `StripFibreMap.sourceEquiv`, `targetEquiv` in `FibreGaugeIndex` | Actual continuous linear equivalences on the original weighted source and Lᵖ target | Smooth bounded two-way fields with bounded full jets, trace preservation and pointwise inverse identities |
| `stripJetOperator_intertwines_fibreMap` in `FibreGaugeConjugacy` | Exact equality of completed operators from the full raw-jet identity | Actual coefficient symbols and their pointwise product-rule intertwining |
| `ContinuousLinearMap.index_comp_equiv`, `index_equiv_comp` | Integer index invariance under the constructed linear equivalences | The preceding exact operator equality |
| `fredholm_index_stripJetOperator_of_fibreGauge` in `FibreGaugeIndex` | Index invariance with a decaying compact defect | The same bounded frame maps plus a proved decaying CR correction |
| `Analysis.index_eq_of_local_section_morphism` | Actual derivative index equality from a local nonlinear section morphism | Differentiable source change with an invertible derivative and a fixed bounded target equivalence |

The last theorem does not itself construct geometric chart changes. Moreover, a physical residual coordinate change ordinarily has a state-dependent target frame. At a zero its derivative term multiplying the zero residual vanishes, but that calculation must be proved; one cannot silently treat the nonlinear target change as fixed.

`TrineSpatialOffCenterRegularity` deliberately retains the literal geometric tube, its actual transport, exact physical background jet, coefficient feature domain, represented core state and actual map. `TrineSpatialOffCenterFrameMaps` then constructs the bounded two-way `StripFibreMap`s, and `TrineSpatialOffCenterFrameJetIdentity` proves their full symbol identity. These are the closest maintained precedents. They do not apply directly to a generic continuation `RetainedNativeChart` lacking those fields.

## Minimal honest integration route

In `exists_actualMovingContinuation_retainedRegularChart`, the proof already obtains F, the compact tube T, compact clock c, raw tube Raw, both trace witnesses, the original coefficient record, planes equality, raw compact-tube equality, gauge equality, exact background/readout and `MovingFrameRotationData` from `exists_planarGauge_nativeContinuationSection_withGeometry`. It then builds the retained record and returns only the centre identities. No new geometric construction is needed merely to retain these witnesses.

An additive strengthening should return the same C together with a separate `ActualMovingGeometry C` certificate containing exactly those discarded geometric identities and bounds. It should not add an assumed index equation. This can be done without changing the existing record type or invalidating other consumers. The strengthened producer should retain radius inequalities and original-frame readback as well as the actual background jet and literal compact tube, since the current proof discards some of these with underscores.

Next, strengthen the retained local/global regular-parameter selection with a predicate or certificate carried by the same C. The existing local proof constructs `NativeRegularAt` using its original fixed C; retaining an extra certificate in that existential is direct. A stronger physical-regularity predicate can forget to the existing predicate. Re-run the common-parameter selection for this stronger predicate once, retaining the exact same selected original family/weight/parameter data throughout. One must not infer the stronger certificate from an already erased arbitrary witness.

This immediately permits the centre index formula to be applied to the exact selected regularity chart, without choosing a second centre chart. For represented nonzero states, the existing `NativeRegularAt` index equality already connects them to that same centre. The maintained `ContinuationNativeClassLocalConstancy.Radial.exists_radial_native_homotopy` gives a whole-map homotopy from the zero state to every represented state in the original region. The proof uses the bounded linear value reader to keep the entire radial segment in that same region. Full ends and original moving sides are fixed along it. Applying the same inverse taper to this radial homotopy gives a fixed-label homotopy, so an additive collared-class consumer can preserve the original relative Maslov class from the two centres to the two represented states. This route needs an actual class-equality proof, but does not require arbitrary-chart derivative comparison.

It is not valid to recover an erased property merely by inspecting the existence proof that originally built a record. If an existing `Classical.choose` selects from the broad `RetainedNativeChart` predicate, strengthening that proof alone does not force the chosen chart to satisfy the extra predicate. The enriched chart must be selected before forgetting its extra certificates, and the same selected chart must then be carried through the stronger regularity theorem. Likewise a new residual set of good parameters cannot be asserted to contain an arbitrary previously fixed good parameter.

For general comparison with arbitrary independently supplied charts, retaining geometry does not replace the required frame-bound proof and the root's first-jet naturality theorem. It provides the exact concrete hypotheses from which they can be proved.

## Why zero-set topology is not a ready shortcut

The zero homeomorphism preserves actual maps and parameters, so it is useful for native topology and local class constancy. It does not identify ambient Banach-space derivatives. At a regular state one can identify an index with the finite dimension of its kernel, but this requires surjectivity for the compared derivative as well. A topological zero-set homeomorphism does not supply that surjectivity. An argument via dimensions of two regular finite-dimensional fibres would also need local manifold structures and a proved topological dimension invariance theorem, plus a nonempty common regular fibre and a controlled index-constant neighborhood. No maintained result providing this route was found. It cannot cover arbitrary nonregular finite-H members by assertion.

## Source binding

The accompanying JSON contains the SHA256 of each inspected record and transfer implementation. This report does not count as a compiler or axiom-audit receipt.
