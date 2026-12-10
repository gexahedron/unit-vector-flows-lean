# Independent source review: completed readout equivalences

Reviewer: `evidence_review`, with a separate bounded completion/API review by `compile_monitor`.

**Decision: PASS for the stated mathematical implications and source-level API comparison. UNCOMPILED research; no kernel acceptance, exhaustive axiom audit, or action acceptance is claimed.**

## Exact source and dependencies

Reviewed implementation: `JainFirst/Pairwise/NativeSelectedContinuationReadoutCompletedEquiv.lean`.

- SHA256: `2beee02c51716fee43b3ffc6b979a55e33b81540fdfd8d8d3441184cbe910fac`.
- Size: 12,321 bytes, 236 lines.
- Geometry dependency snapshot: `81c6c478d26e09ee3f00d11b8fac70289911f59e`, published as research outside production.
- Production/API reference: `4152c8c12dfbdfed2709d3403e1e2b4870d8000f`.

All four production dependency hashes and all six geometry hashes in the extension's provenance were independently checked against their referenced bytes. They match. The six-file geometry snapshot remains uncompiled research, and acceptance of the regional analytic candidate is not assumed by this review.

| Production reference | SHA256 |
|---|---|
| `JainFirst/Analysis/RegionalReadoutJets.lean` | `bf6229a54e539269f8baf6deaea6afc03a03ae24ce08ce9d3ca35958add205f0` |
| `JainFirst/Native/StripAnalysis/FibrePartition.lean` | `2e703c532c38369098266698a82af12d9dc7487dc36594fc4f6ff0f04ff5ff21` |
| `JainFirst/Native/StripAnalysis/FibreGaugeIndex.lean` | `1d8838c4302b4c51000c1c79ee9e1829f3f2cd827f28156e85342f6e0b05a185` |
| `JainFirst/Native/BlockF2FibreFieldTransport.lean` | `1c3927e701d025527b8e21616ed8c455a6b06fdae729f19739b0bef98541c02c` |
| `JainFirst/NativeInterface/V2/StripSpaces.lean` | `58f99553fd3f7d54ab8e19f0268226af9bcd304d338f5e953207a7741a7372d2` |

The immediately used geometry modules have SHA256 `ba615d1ee8b0663dbb54e1e698315d29001c0c893a28178395daba93e3092b7a` for `NativeSelectedContinuationReadoutFrameChange.lean` and `96bf677a5c3d8b59cbdf6219caba769300e261fdd8169c73a74b5236eb1328f0` for `NativeSelectedContinuationReadoutGeometry.lean`.

## Every fibre-map field is derived

`retainedReadoutFibreMap` fills all five fields of the production `StripFibreMap` record.

| Field | Source of its construction |
|---|---|
| `toFun` | The literal finite readout expression at the original states `x,y`. |
| `smooth` | Closed-strip smoothness from `RegionalReadoutJets.readout_frameChange_memLp`. |
| `valueBound` | The same theorem's L-infinity bound for the actual field. |
| `jetBound` | Its L-infinity bound for the complete three-slot product-rule field. |
| `mapsPlanes` | Both original trace-plane equivalences, used in their forward direction with equality of the represented physical maps. |

The analytic application supplies the exact compact injective domains, feature first-jet bounds from the retained coefficient backgrounds, coordinate smoothness from the original cores, and physical readout derivative bounds. It assumes no coordinate-derivative, frame, inverse-frame, or frame-jet bound. The low-level `RetainedReadoutAt` input explicitly contains the physical first-jet bound; the final native-solution theorem derives that input from the existing end jets instead of adding it as a new estimate hypothesis.

Interchanging the readouts derives the reverse field's smoothness and both bounds. The bounds do not require equality of the represented maps; that equality is used separately for the actual frame identification, inverse, and trace-plane compatibility.

## The source action preserves the original weighted completion

The frozen production source defines the raw weighted jet by

\[
J_\delta\xi
=e^{\delta|s|}\bigl(\xi,\partial_s\xi,\partial_t\xi\bigr).
\]

`retainedReadoutSourceEquiv_ae` invokes the existing exact `stripFibreFieldTransport_ae` theorem. For the actual field A, the source map acts almost everywhere on the completed raw jet by

\[
(u,u_s,u_t)\longmapsto
\bigl(Au,\;Au_s+(\partial_sA)u,\;Au_t+(\partial_tA)u\bigr).
\]

Both derivative slots and both product-rule corrections remain present. The same original `delta` (Lean `δ`) and exponent `4` occur on both sides. No derivative of the weight is omitted: the production convention weights the ordinary derivative slots, and the cited transport theorem proves the identity for precisely that convention.

The completion is the literal closed span of the original curved-boundary, compactly supported weighted jets. The production transport proof preserves the boundary planes and compact support on this core and extends the bounded jet multiplier to its closure. No replacement Sobolev space or renorming is introduced.

The target is the original `StripLp (E := E) 4`. `retainedReadoutTargetEquiv_ae_frames` identifies its action with multiplication by the actual frame composition,

\[
f(z)\longmapsto
\operatorname{frame}_{C',y,z}
\bigl(\operatorname{frame}_{C,x,z}^{-1}f(z)\bigr).
\]

## The inverses are the actual reverse maps

The pointwise inverse theorem uses the previously reviewed geometric frame identity and equality of the whole represented maps. Restricting the closed-strip identity to the open-strip measure gives the two almost-everywhere inverse hypotheses required by the production completion APIs.

`targetEquiv` receives the forward map, reverse map, both inverse proofs, and `4` in the correct order. `sourceEquiv` additionally receives the same `δ` and explicit `hδ : 0 ≤ δ`. Completeness of the fibre is derived from its stated finite dimensionality.

The source inverse theorem uses the existing injectivity result for the weak value reader to recover equality of the complete weighted jet. It does not discard the derivative slots or assume their cancellation as an extra hypothesis. The nonnegative-weight hypothesis needed by that existing result is explicit; an original admissible positive weight supplies it.

`compile_monitor` independently checked these API applications and all six terminal `rfl` equalities. `ContinuousLinearEquiv.equivOfInverse` retains the supplied forward and reverse continuous linear maps definitionally. `atNativeSolution.toChartReadoutGeometry` reduces to the original certificate, and the constructed fibre map's `toFun` reduces to the original frame expression. Proof irrelevance handles the double symmetry of the map-equality proof in the reversed construction. The exposed definition bodies needed for these reductions are available in the pinned imports.

The separate review is `readout-completed-equiv-definitional-review.md`, SHA256 `5ca8420b03dcbbd5713d2caa500211bf3d56ceec3c925fb57ec27a07d90e5301`.

## The final application uses the same native solution

`exists_readout_completedEquivalences_atNativeSolution` constructs both state certificates from the same `v` and the same `hEnd : ContinuationStripFullEndJets v δ`, using the respective explicit equalities

```lean
C.tube.map x = v.map
C'.tube.map y = v.map
```

The physical bounds therefore belong to the maps represented at `x,y`. Neither state is replaced by its chart centre. The output identifies each equivalence and each inverse continuous linear map with the corresponding constructed `sourceMap` or `targetMap`, rather than returning unrelated existential equivalences.

The theorem still requires the geometric certificates on the exact charts. It does not retrofit such certificates onto previously chosen witnesses of the weaker regularity predicate. Migration of the prospective stronger selection interface remains separate work.

## Scope and validation limits

The claimed equivalences compare two retained charts of the same whole continuation component, with the same family, weight, embedding, and full boundary-brane data. Collar-only agreement between a preglue and a component does not satisfy the theorem's whole-map equality.

The implementation does not establish completed derivative conjugacy, a bound uniform in neck length, a vanishing operator defect, a parametrix, a changed Fredholm index, or the sliced inverse. In particular, no first-jet covariance identity for the actual continuation linearizations is assumed or claimed. Those limits agree with the source documentation.

All prospective imports resolve against the pinned production source plus the reviewed geometry overlay. The import header is correctly ordered. No `sorry`, `admit`, or new axiom commands were found. No concrete mathematical or source-level API blocker was found by this review. Actual elaboration, emitted theorem contracts, exhaustive axiom checking, and the normal fresh compiler gate remain required.

No compiler or source edits were performed for this review. This report records source review only and does not mark any theorem or blueprint action accepted.
