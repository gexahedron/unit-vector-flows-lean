# Independent source-math full-contract referee: selected represented quotient

Verdict: **PASS**. Review kind: `source-math-full-contract`.

The three exact sources prove the existing action `mixed-regularity--selected-represented-quotient`: for an arbitrary original ordinary-stage member `P`, retained `StageWeight δ`, nonempty stage and full original chord pair, every actual nonstationary strip `u` has an actual-represented phase-zero weighted carrier homeomorphic to an open neighborhood of its orbit in the original native translation quotient. The carrier, physical map, section and bounded linear slice are all on exactly the retained `selectedSection` and unchanged weight. No mathematical or full-contract blocker was found.

This reviewer did not author any of these three implementation sources and reviewed all final source bytes, their public signatures and the supporting phase/carrier arguments independently. This is a source mathematical and full-contract review only. No compiler, kernel acceptance, exhaustive axiom/origin audit, receipt freshness, artifact lineage, blueprint acceptance or publication is independently certified. No Lean process, source edit, blueprint edit or Git mutation was performed.

## Exact source and API bindings

| Source | SHA256 | Required public API |
| --- | --- | --- |
| `JainFirst/Pairwise/NativeSelectedStagePhaseKernel.lean` | `619573d6fe5803a8be03dce51a316d397f275ba64564f82ec21eb23a9bd32223` | `JainFirst.Pairwise.NativeSelectedStageQuotient.exists_phaseKernel` |
| `JainFirst/Pairwise/NativeSelectedStageActualPhase.lean` | `34933fa53815ebe96ed0a6a8c9300ae1b38055a33403d0537d7662abac399cfa` | `JainFirst.Pairwise.NativeSelectedStageQuotient.ActualPhase`; `exists_actualPhase` in that namespace |
| `JainFirst/Pairwise/NativeSelectedStageRepresentedQuotient.lean` | `1a2030119b80ccc5f7cde462d15ed839c376c4342f76e99ecaf3d855fa311552` | `JainFirst.Pairwise.NativeSelectedStageQuotient.exists_selectedStage_representedQuotient` |

All 466 final source lines were bound to frozen read snapshots. The final Kernel is identical to the initially reviewed snapshot. The final Phase and Quotient deltas from that snapshot only spell out the standard analytic sphere instance, downgrade it to smooth regularity and form the same product instance. They introduce no new mathematical hypothesis, model, map or public contract. Final current source hashes were rechecked after the review.

## Exact original quantifiers and same selected witnesses

The existing node asks for a homeomorphism of the actual-represented phase-zero weighted carrier to an open neighborhood in the original native translation quotient. Its assumptions retain `P`, the full original chord paths and branes, the one positive weight chosen before the strip, `Cᵤ`, its frame/tube/moving planes and the same represented orbit. The final theorem (Quotient 75–93) has exactly the original contextual parameters `G`, `φ`, `P`, `hw`, `hs : stage ≠ ∅`, original `i/o`, `u : Strip (P.data stage) i o` and `hn : u.Nonstationary`. It assumes no phase, inverse, homeomorphism, represented-map theorem, weighted action or unknown-zero regularity.

The state space is literally `StripW1p δ C.planes 4` for `C := selectedSection G φ P hw hs u`. Its physical map and section are literally `C.chart.map` and `C.chart.sectionMap`. The output phase data is `ActualPhase C (selectedOrbit G φ P hw hs u)`. The family and member are never replaced. The same full original dart product, frame, tube, trace planes, selected weight and original endpoint types remain in every construction.

A normalized averaged slice and an observation window are constructed once and stored in the same `ActualPhase Q`; the final carrier and homeomorphism use that same `Q.slice`, `Q.window` and `Q.phase`. The preexisting existential theorem `selectedOrbit_slice` did not retain a named slice witness that this construction would have to reuse. The already named selected shift lift and its radius are not redefined.

## Genuine finite physical phase

Kernel 46–102 constructs a globally smooth scalar observation agreeing with the actual finite inverse on the required neighborhood of the original physical strip. It extends the existing smooth finite-feature recovery function across a compact subset of its smooth domain, then multiplies by a smooth test supported inside the open strip. Smoothness is needed only where the test is supported; possible nonsmoothness of compactified parameter clamping outside the open strip is removed by the support condition. The extension is exactly the original inverse where its identity is used, rather than a replacement inverse.

Phase 101–103 obtains that finite inverse from `exists_mixedStageCompatibleCoreSpatialRecovery` for the SAME `C.frame`. The half-radius recovery keeps its values inside the original full-radius tube; it does not construct a smaller replacement `C` or change the weight. Phase 145–169 proves that the inverse coordinates of every regional state with a sufficiently close literal physical map equal `C.tube.fullBoundedValue b`: both map to the same point in the SAME injective tube. This identity does not require the completed state to be smooth, to have finite energy, or to be an actual strip.

The compact-open observation window is the intersection of the original region with the preimage of a genuine open ambient map neighborhood (Phase 126–135). It contains zero. Thus the exact readout identity is available on an open neighborhood of zero in the unchanged Banach source, including all represented states needed later.

Phase 104–125 constructs the physical phase by `stripShiftIntegral`, with actual argument `ι ∘ stripMap f`. Moving translation from the continuous map into the fixed smooth compact kernel gives a jointly continuous phase and jointly continuous shift derivative. It requires only continuity of nearby physical maps, not differentiability of those maps or an action on the weighted space. The exact positive translation covariance follows from `stripShiftIntegral_compactStripShift` (Phase 136–138). The datum remains the original possibly nonzero-Hamiltonian `P.data stage`; no constant-end or zero-Hamiltonian substitution occurs.

## Same orbit and phase slope +1

Phase 180–186 constructs a compactly supported normalized averaged functional on the SAME retained nonzero `selectedOrbit`, using `selectedOrbit_ne_zero` and the existing actual value reader. In particular its normalization is `slice orbit = 1`, not a supplied slope or an orbit chosen in another frame.

Phase 187–200 takes exactly the already named `selectedShiftLift G φ P hw hs u`. Its established continuity and eventual physical representation give eventual equality between the actual physical phase along the original shifted map and the slice of that same lift. The established `selectedShiftLift_hasDerivAt` and the bounded linear slice's derivative then give phase slope exactly `+1` at zero. The normalization, translation sign and vector are consistent. No different lift is chosen per window, no radius is redefined and no completed-space translation action is assumed.

## Literal original native quotient and weighted homeomorphism

Quotient 60–70 verifies that actual native strip maps are an embedding in their induced compact-open topology. Quotient 97–121 applies the accepted actual-native inverse to the same original `P.data stage`, chord pair and centre, restricts it continuously to actual nonstationary native strips, and pulls the fixed weighted observation window back to an open native neighborhood of the original strip. The inverse's value at the centre is exactly zero.

Quotient 122–128 applies `exists_stripPhase_openSlice` directly to `(P.data stage) i o`, with the constructed physical phase and its positive slope. This generic native theorem uses the original native translation relation and quotient map, local scalar-root uniqueness and native separation of large shifts. Its required inputs are all proved here or supplied by the already established original native topology results; an open slice or homeomorphism is not assumed. The target is literally `Floer.StripModuli i o` with `stripPoint (P.data stage) i o`. There is no final-time-frame quotient requiring a missing return map.

Quotient 129–148 restricts the SAME inverse reader to the resulting native neighborhood. It supplies exact regional membership, original physical map, original section zero and uniqueness throughout the fixed weighted window. These premises are explicitly proved before applying the generic weighted carrier theorem.

The carrier in Quotient 87–90 is exactly the set of states in `Q.window` with original section zero, `Q.slice = 0`, and literal physical map equal to an actual nearby nonstationary original strip. The generic `exists_mixedStageCobordismRelativePhaseWeightedSliceHomeomorph` identifies this carrier with the native phase-zero slice via the continuous inverse reader and its uniqueness, then with the open image in the original quotient. Its required native open-embedding premise is supplied here by the proved native open-slice theorem, rather than assumed. The final conclusion includes `0 ∈ B` and states for every represented `b` and original native `v` that `(H b).val = stripPoint (P.data stage) i o v`. Consequently the zero state maps to the original orbit, and no quotient-point or physical-map witness switch is hidden.

## Proof-use dependency and limits

The chosen proof genuinely uses the already formalized `mixed-regularity--selected-shift-derivative` to construct the physical phase slope. Root should add that dependency to `mixed-regularity--selected-represented-quotient` alongside its existing actual weighted inverse and translation-jet nonzero dependencies. No new helper node is needed.

This establishes the one topological represented-quotient action. It does not assert that every completed weak zero is native, construct a weighted translation action, prove smooth quotient charts or coverage, extend the retained section to the empty stage, or create a new correction/native strip. Those broader statements remain separate. The genuine scope is exactly actual represented zeros near each supplied original nonstationary strip, at the same retained weight and selected section. Source and mathematical acceptance here remain distinct from all compiler/audit/provenance/publication checks.
