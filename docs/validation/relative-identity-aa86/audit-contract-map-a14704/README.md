# Focused preparation for the actual identity Audit transcript

**Preparation only; no compiler or mathematical acceptance is asserted.** The
published proof is `a14704f62ecdfda050ceb353c2e7cb522b1807fe`, tree
`3330058653b7dea52f063d4bcc876a38044eccc0`. The original action and input statuses
are read at main `58abe02da7f225570adffc57046f083269e20a33`. The eventual review
must use authenticated output bound to this exact source, rather than source
comments or an earlier successful dependency build.

This is a narrow map for reviewing actual elaborated types and the eleven
printed definition bodies. The earlier independent source reviews remain the
proof-body review; this document does not repeat that audit.

## Narrow rebind from the historical preparation map

The preceding map remains unchanged at recovery commit
`ad592ec28c331066acd6e64355467b7fcae0e0ae`, in
`docs/validation/relative-identity-aa86/audit-contract-map-8b58ed/`.
Earlier 2e643, 9e6 and cbc481 maps are preserved as well.

Exactly one implementation hash changes: ReferenceAdoption now constructs the
local frame and compact tube with their original data fields literal. The frame
retains `Fr.frame` and `Fr.matrix`; the compact tube retains `T.radius`,
`T.tube` and `T.smoothReadout`. The known identity-gauge equality transports
only proof fields. The readout smoothness theorem receives its implicit
`T` argument explicitly, and its first-jet bound uses the same canonical
SpatialJets product norm as the accepted owner.

The constructor statement and its three following projection theorems, including
their `rfl` proofs, are byte-identical. The changed expanded definition must be
inspected in the real Audit for the literal data retention just described.
No other expanded definition body changes. The 81 public names/kinds/owners,
eleven expanded-definition names, fifteen origins and Audit bytes remain exact.
The inventory SHA-256 is now
`058d8f7d7f1e0f8785ecceb88f618ca8236fa4545e83e3c2358ea14e2644c486`.

The constructor stays at source line 97. Its projection theorem locations shift:

| Declaration suffix | Previous line | Current line |
|---|---:|---:|
| `_planes` | 181 | 214 |
| `_tube` | 185 | 218 |
| `_rawTube` | 189 | 222 |

The authenticated V10 run 48499944792 tested source
`8b58ed06c72d5c2501f7f0242c073159b252b9b2`: twelve owned incremental passes,
one failed module and two blocked descendants, with all 64 dependency targets
and the complete non-owned boundary passing. Its diagnostic archive is artifact
16381506589, SHA-256
`87710b414750bb621968f2a46b60d078911b050470e7c4f6c1845cb5b793b3e5`.
No strict fresh cohort or actual Audit ran. That diagnostic result does not
validate the new source.

The main58abe record/status snapshot is retained from the **2026-12-10 pinned
baseline review**. This rebind did not reread main, repeat a source audit or run
another baseline builder. Final publication still requires a then-current-main
check. No current-source validation run is assigned by this preparation map;
the next actual helper/run must be bound explicitly.

## Current attachment contract and the historical review

The earlier [original-node-status review](https://github.com/gexahedron/unit-vector-flows-lean/blob/a14704f62ecdfda050ceb353c2e7cb522b1807fe/docs/validation/relative-identity-aa86/original-node-status.md)
correctly described the older route: a compatible section was constructed
independently, while the actual producer still chose a different reference.
That review is preserved unchanged. Its missing-attachment conclusion must
not be read as the current source state.

The later [local selected-section contract review](https://github.com/gexahedron/unit-vector-flows-lean/blob/a14704f62ecdfda050ceb353c2e7cb522b1807fe/docs/validation/relative-identity-aa86/local-section-contract-review.md)
and [current evidence protocol](https://github.com/gexahedron/unit-vector-flows-lean/blob/a14704f62ecdfda050ceb353c2e7cb522b1807fe/docs/validation/relative-identity-aa86/evidence-review-protocol.md)
describe the implemented route. The active export
`retainedMovingSection_at_regularMember` names the actual local packet P.
Its native-properties theorem and identity-regularity theorem concern that
same P and P.sectionMap. Its zero-neck branch passes the original certified C
and canonical Q.restrictedTube into the supplied-reference native producer.
The nonzero branch retains the existing generic producer.

This explicit selection supplies the producer attachment missing from the
historical source. It does not identify an unrelated independently chosen
section, and it does not assume a new chart-compatibility or global-atlas
hypothesis. Compiler/Audit acceptance remains pending. The original
parameter-sections obligation, including the same local native and relative
boundary-chart realization, remains an original Open input.

At the preserved main58abe baseline snapshot, the identity record and all five predecessor records
are unchanged from 5248247, and retain their original statements and
quantifiers. Identity remains reachable from the final proof root with the
same four immediate consumers. Four immediate predecessors are Proved;
parameter-sections is the sole Open immediate predecessor. The earlier
local-contract review's two-Open status report was explicitly pinned to its
older main; this current status observation supersedes that dated count.

## Actual packet and final theorem

Namespace `JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference`:

```lean
let P := retainedMovingSection_at_regularMember hQ W s p b
  Kplus Kminus bplus bminus p₀ u S hStage hIncoming hδ outgoing incoming
```

The actual public type of
`retainedMovingSection_at_regularMember_identity_regular` must conclude

```lean
Surjective (fderiv ℝ
  (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,p₀)) 0)
```

under `hp₀ : p₀.1 = 0`, for that literal selected `P`. The selected packet's
`properties` retain the native section contract; surjectivity must not concern
a second existentially selected section. The separate `_native` theorem returns
the original existential predicate with `P.reference`, `P.sectionMap`,
`P.stateDerivative`, and `P.parameterDerivative` as the witnesses. For downstream
same-witness uses, the record fields and `P.properties` expose the witnesses
directly; selecting again from the existential predicate is unnecessary.

## Quantifiers and original inputs

| Original requirement | What to inspect in the actual type or definition |
| --- | --- |
| Every proper stage, including the empty stage | The final API quantifies over arbitrary `s : Finset E`. There is no nonempty-stage restriction. Apply the already retained `hStage` at that same `s`. |
| Exact original cylindrical member | `Datum` is `retainedData hQ W p s b`, with the supplied `p`, `b` and `S`. The packet definition must not select another member. |
| Both required profiles | `forward : Bool` remains general. `exists_startingProfileRegular` transports exactly `S.outSelect s b`, or `S.inSelect s hs b` under the existing incoming condition `edge ∉ s`. |
| Every ordered pair of complete chords | The implicit `input output` are full `HamiltonianChord Datum ...` values, passed through their entire `.val` paths. There is no generator index or finite selected-chord restriction. |
| Every native identity solution | `u` is an arbitrary `ContinuationStrip` of the literal `translatedData` and `lowerTrack`; no index, nonstationarity, or extra energy bound occurs. Its usual finite energy is part of that strip type. |
| Every retained relative parameter | `p₀ : ℝ × (HilbertParameters × HilbertParameters)` is arbitrary with `p₀.1 = 0`. Thus the two Hilbert parameters remain unrestricted at zero neck. |
| Original common positive weight | One `δ` indexes `S`, the retained rate witnesses, the reference, state space, section and operator. The API accepts `0 ≤ δ`; the original positive weight supplies this by weakening its inequality, without choosing another weight. |
| Actual identity datum and stationary starting track | The zero-neck conversion uses accepted `translatedData_zero` and `lowerTrack_zero`, and transports equal carriers while retaining the full map and chords. |
| Actual state operator on the actual joint section | The final conclusion is a Fréchet derivative of `P.sectionMap`, with equality to its supplied state derivative obtained from the same packet's `HasFDerivAt` field. |

The original five inputs stay in order:

1. `cylindrical-test-curves--all-strip-regularity` — Proved.
2. `continuation-analysis--parameter-data` — Proved.
3. `continuation-analysis--parameter-sections` — Open.
4. `continuation-analysis--common-weight` — Proved.
5. `cylindrical-test-curves--selected-comparison-endpoints` — Proved.

The existing all-strip producer is
`JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity.select_originalPacket_and_regularCylindricalMembers`.
It supplies the original positive `δ`, `pStar`, `S`, and one `bStar s`, with
`SelectedStageParameterRegular ... S s (bStar s)` for every `s`. Its fixed-witness
variant `select_regularMembers_at_retainedWeight` preserves an already supplied
weight and selections. Neither must be rerun to replace the user's retained
tuple in this application.

After all actual evidence is accepted, the intended action remains conditional
only on the original open parameter-sections input. That parent still owns its
remaining native-section coverage/regularity obligations. There is no additional
global-atlas premise in the node text, and the adopted local packet removes the
earlier independent-chart compatibility issue. No status change is authorized by
this preparation document.

## Focused proof-chain inspection

| Actual public head | Required elaborated meaning |
| --- | --- |
| `Adoption.NativeSectionChosen` and `.mk` | The record retains one reference, one joint section, its state and parameter operators, and all nine native property blocks listed below. |
| `Adoption.zeroChosen` | From the original `RetainedMemberSelection`, `RetainedProfileRegular`, same `δ`, and arbitrary zero-neck native strip, produce a packet whose own state operator is onto. It must not require a regularity certificate for the target continuation operator. |
| `Adoption.exists_identityCompatibleChosen` | The resulting packet has `p₀.1 = 0 → Surjective P.stateDerivative`; the source proof uses `zeroChosen` at zero and the existing generic producer otherwise. |
| `Adoption.exists_retainedStageChoice` | Supply that same result from the existing `S`, stage regularity and incoming condition, with the existing rate witnesses. |
| `Adoption.selectedSection_identity_stateDerivative` | Replace the selected packet's CLM by the derivative of its actual section using `P.properties.2.2.1.fderiv`. |
| `Reference.movingRelative_nativeContinuationSection_at_reference` | Preserve the supplied reference and provide the full native joint-section packet. No independent reference existential occurs before that supplied input. |
| `certifiedMovingIdentity_stateDerivative` | With continuity and physical readout discharged by the supplied-reference producer, identify the actual slice derivative with the exact original `C.linearization`, for every relative parameter `c`. |
| `identitySlice_fderiv_eq_certifiedLinearization_on_shrink` | A smaller positive local radius preserves the same `StripW1p δ planes 4` completion and compares to the original, unmodified `C.linearization`. |
| `certifiedSection_residual_on_valueBall` | The original completed cylindrical section has the actual ordinary residual on the original tube's smooth core in a suitable value ball. |
| `sections_eqOn_of_identity_readout` and `fderiv_eq_of_identity_readout` | Continuity and equality of physical residuals on the dense smooth core imply equality on an open neighborhood and then equality of derivatives. |

In the already reviewed source proof of `zeroChosen`, `v` is the same-map ordinary
strip, `C` is extracted once from `hReg.2.2 v`, and `Q` is constructed once from
that `C`. The reference is `certifiedReference_as_movingReference ... C Q hδ`.
The supplied-reference producer then supplies `Ψ,L,B` and all nine properties.
The actual derivative is proved equal to `C.linearization`, hence `L` is that
same operator, and the original `hOnto` closes the proof. The native form's
nondegeneracy and the retained datum's zero Hamiltonian are discharged by existing
theorems inside this construction, rather than becoming final capstone inputs.

## All nine native property blocks

Check these in the actual constructor/public predicate, with identical reference,
state space, weight, datum, tracks and section throughout:

1. Joint `ContDiffOn` on the reference tube region times all parameters.
2. The centre is a zero of the chosen section.
3. The supplied state operator is the state slice's `HasFDerivAt` derivative.
4. The joint derivative is `stateDerivative.coprod parameterDerivative`.
5. The state operator has the literal native principal/zeroth readback.
6. The parameter operator differentiates the actual geometric map and frame.
7. Core maps are smooth and the section equals the weighted physical residual.
8. On the core, section zero is equivalent to the pointwise native equation.
9. Completed section zeros satisfy the stated weak equation almost everywhere.

## Eleven expanded definition bodies

All rows below must be present as complete `RELATIVE_IDENTITY_CONTRACT` records,
with their exact owner and no ellipsis/open expression. The qualified names and
source bindings are included in `contract-map.json`.

| Definition | Body property to confirm |
| --- | --- |
| `CertifiedIdentitySliceRegular` | Universal same-`C` local identity-slice implication, concluding equality with `C.linearization` and onto-ness. This supporting transfer predicate is not an added capstone premise. |
| `identityToStrip` | Preserve `u.map`, both complete endpoint paths, boundary conditions, smoothness and finite energy; only rewrite the identity residual. |
| `CertifiedReferenceReadout.restrictedTube` | Exactly `C.S.shrink Q.radius Q.radius_pos Q.radius_le_original`; keep `δ`, planes and completion unchanged. |
| `certifiedReferenceFiniteReadout` | Use the original `T.smoothReadout` on the original feature and displacement; discard only the appended source clock. |
| `certifiedReferenceSourceClock` | Extract the appended clock and original physical time coordinate. |
| `certifiedReference_as_movingReference` | Assign both `tube` and `rawTube` to `Q.restrictedTube`; copy literal `Fr.frame`, `Fr.matrix`, `T.radius`, `T.tube`, `T.smoothReadout`; transport only proof fields by the identity-gauge equality. Retain original planes, readout and full endpoints. |
| `Adoption.zeroNeckChord` | Retain `x.val`; transport only the equal zero-neck boundary carriers. |
| `Adoption.zeroNeckOrdinaryStrip` | Retain the arbitrary native strip's map, full endpoints, smoothness and finite energy while rewriting `translatedData_zero` and stationary tracks. |
| `Adoption.select_retainedStageSection` | One `Classical.choose` of `exists_retainedStageChoice` with the supplied tuple, stage and witnesses. |
| `Reference.RetainedMovingNativeSectionAt` | The original full existential native-section predicate, including all nine blocks; no weaker replacement. |
| `Reference.retainedMovingSection_at_regularMember` | Exactly the preceding selected-packet definition with the same arguments. No second generic choice. |

## What the real transcript must establish

The candidate Audit expects **15 actual implementation origins, 81 required
public heads (66 theorems, 11 definitions, two inductives and two constructors),
and 11 fully expanded definition bodies**. Check the authenticated records and
the controller's strict success evidence for all 16 roots, including the Audit.
All origin declarations, including generated and private declarations, are
enumerated and recursively checked against `propext`, `Classical.choice`, and
`Quot.sound` only. Preserve the distinction between these mechanical checks and
the original-contract review above.

The actual public-type rows must have complete closed elaborated types with the
correct owners and declaration kinds. Specifically inspect that the recently
made explicit continuity/readout and retained-selection arguments occur in the
actual types; their presence must not be inferred solely from source variable
commands. Any unexpected target-Fredholm, target-surjectivity, alternative-chart,
replacement-weight, nonstationarity, or finite-generator premise blocks this
acceptance mapping and must be explained from the real transcript.

