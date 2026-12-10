# Independent review of the constructed identity-face consumers

## Review identity and status

- Action: `continuation-analysis--identity-face-regularity`, claim #204, PR #205.
- Reviewed immutable source commit: `ed535494c1e1629ab87cd0b7efa5f45ae31a6639`.
- Reviewer: the `paper_audit` subagent, independently of the author of the five files listed below.
- Review type: static mathematical, interface, and original-contract review.
- Compiler status: **not accepted by this review**. The first hosted attempt reported exported-definition reduction errors in an earlier `IdentityNative.lean`. The corrective source is reviewed below; a passing fresh owned-root check and exhaustive axiom audit remain separate required evidence.
- The four constructed-consumer files are byte-for-byte unchanged from the initially requested review head `99ae00ecf6872b896f9d9d12d65937608ecb4f66`.

**Verdict on the reviewed theorem statements:** no mathematical defect, added target-regularity premise, internal witness substitution, or section-argument-order defect was found. They construct an actual local moving joint section on the deterministic radius restriction of the original cylindrical certificate and identify its state derivative with that certificate's operator at the original weight. This is substantive supporting construction. **It does not yet discharge the original blueprint action for the separately selected parameter-sections witness. That action must remain Open until actual producer adoption or a proved chart comparison is implemented, even after these source checks pass.** No paper amendment is indicated.

This review does not independently certify the four coefficient-construction files authored by this reviewer; those received the separate `claims_audit` review. Earlier independently authored certificate-transfer files are covered by `source-review.md` and `source-review-addendum.md`.

## Exact source identities

Paths are under `JainFirst/Unconditional/RelativeIdentityRegularity/`. SHA256 values were computed from the UTF-8 contents returned for the immutable commit, independently of Git blob identifiers.

| File | Git blob | SHA256 |
| --- | --- | --- |
| `IdentityNative.lean` | `279aaaeb3483e7b78216c6ad394aaffb0e395367` | `a0f02ad3ea42bb9ec4d8bb51ae4c138e9d3ec737d54a281f7f685ecdd5f542d1` |
| `CertifiedMovingIdentity.lean` | `e78dcf09a34ad3721960c05f07a8e22fc14b7eff` | `0622e51f510256d4c1473ef8faa9de2b7754c967eecb90a1c9f77a88032f7e7e` |
| `ConstructedIdentity.lean` | `8d579cca5e87a9845fe1348d446d87a2f3843638` | `96609e66325bfd16cd505cbab82c9befc1cd02c49275632512edf473039c5c5f` |
| `LevelConstructedIdentity.lean` | `b9c743a13d1100cd8ca22317b623ee4c26a9d376` | `a98be499b441a5e9b0529d2361d76c4d6363d95701f83041c2f68dbc026e2ccb` |
| `RetainedConstructedIdentity.lean` | `01039dcb5cae78d6d40afb7c426cdae882be5d5b` | `068ee41c71e08d761df090639761902057107f2ec903eb968174e29d21ee4ec5` |

## Original-contract comparison

The original action requires every ordered pair of complete chords and every native solution of the literal identity datum on the stationary starting track, at the retained positive weight. It requires the actual state-operator identification with the original cylindrical certificate; a new regular member or weight would not suffice.

The five original dependencies have the following source roles. The parameter-sections witness attachment remains unresolved, as detailed below; this table does not assert an implication from the five original statements to the full target.

| Original dependency | Concrete role in the reviewed proof |
| --- | --- |
| `cylindrical-test-curves--all-strip-regularity` | `CrossBlock.LevelRegular` supplies one original certificate `C`, its weight certificate, and `Surjective C.linearization`. The same witness is retained in the output. |
| `continuation-analysis--parameter-data` | The physical section uses the existing `translatedData Kplus Kminus bplus bminus` and `relativeMovingTube`. At zero neck, `translatedData_zero` and the reference map/frame identities recover the exact identity datum and original reference. |
| `continuation-analysis--parameter-sections` | A literal `spatialRelativeSection` is constructed from one pair of finite coefficients on `Q.restrictedTube`. The output retains this same function, its joint smoothness, physical readback, zero, joint derivative, and coefficient provenance. No target-Fredholm or target-onto premise is introduced. |
| `continuation-analysis--common-weight` | The state and range use the original `δ` throughout; the original weight certificate is retained. The auxiliary operation shrinks only a local chart radius. It does not change the completed state space, weight, datum, or boundary planes. |
| `cylindrical-test-curves--selected-comparison-endpoints` | The native input carries the complete `HamiltonianChord` paths. `identityToStrip` preserves their maps, order, boundary conditions, equation, and finite energy. Comparison families and parameters are universally quantified and can be the exact retained original choices. |

The auxiliary nondegeneracy input in the generic construction is discharged in `LevelConstructedIdentity.lean` by the existing theorem `Pairwise.NativeCylindricalAdmissible.form_isSymplectic D`. It is not a new selected-level assumption.

## Same certificate, reference, and completed section

`CertifiedMovingIdentity.lean` instantiates the already reviewed shrinking-radius derivative comparison with the exact `Q.radius`, its positivity, and its bound by `C.S.radius`. The moving readback at neck zero gives the literal identity residual on that restricted chart. The comparison extends equality from the dense smooth core to an open neighborhood and then identifies the derivative with the original `C.linearization`.

`ConstructedIdentity.lean` calls the actual section producer once. The existential function `Ψ` is used unchanged for the physical readback, zero, every fixed-parameter state derivative, joint derivative, and coefficient-construction equality. Its fixed-slice derivative `L` is identified with `C.linearization` by uniqueness of the derivative; the already supplied joint derivative is then rewritten with this same equality. The surjectivity conclusion is consequently about that same actual completed section, for every retained relative parameter `c`.

The record's coefficient field is stronger than an unspecified smooth extension: it retains `G`, `F`, their smoothness proofs, and an equality with the literal `Q.restrictedTube.spatialRelativeSection` constructor. No replacement function is chosen after regularity is proved.

## Quantifiers and selection preservation

`RetainedProfileConstructedIdentity` quantifies over both full `HamiltonianChord` endpoints and **every** native `ContinuationStrip` of `ofStripData (retainedData ...)`. The conversion to an ordinary strip imposes no index bound, nonstationarity condition, simple-image condition, or additional energy bound. Stationary solutions are therefore included.

The outgoing profile uses the original `S.outSelect s b`; the incoming profile uses `S.inSelect s hs b` exactly when `edge ∉ s`. The construction applies to every stage in the retained tuple. In particular `s = ∅` is present, and its incoming obligation is obtained from the elementary fact `edge ∉ ∅`.

The final packet theorem invokes `select_originalPacket_and_regularCylindricalMembers` once. It returns the same cap, rate, positive `δ`, local packet, end tuple, stationary/cross regularity, `pStar`, `S`, and `bStar`, appending the new identity property. It does not rerun a generic selector or substitute a new regular member.

## Stationary-track and parameter-section scope

The final property is universally quantified over the window, direction, comparison families, and relative parameters. Specializing the window to `NativeCylindricalAdmissible.bufferedWindow T` and the families to the original selected families preserves those exact choices. Existing `compactClock_zero`, `profile`, and `lowerTrack_zero` identify the zero-neck lower track with the starting outgoing profile for the forward direction and the starting incoming profile for the reverse direction. Thus the literal track notation can be obtained by substitution of existing parameter-data equalities; no additional analytic or geometric hypothesis is needed.

The constructed chart is a candidate compatible identity chart, but the original node names the joint section supplied by parameter-sections. Main also records `homotopySection = continuation-analysis--parameter-sections` as that predecessor's selected witness. The original predecessor statement does not promise to choose our `C/Q/Ψ`. These files do **not** assert equality with an independently selected peer chart on a different tube, nor do they construct its coordinate transition. Existence of our regular chart cannot replace regularity of that already selected section.

At PR173 head `02089e00486f928e7c2e69f0369a462a69b58b9a`, `RetainedMovingNativeSectionAt` in `NativeRelativeContinuationSectionMovingSelectedAttachment.lean` (blob `c815aedaec06ce136dd4d09806d00544e1587504`) existentially chooses its own `C`, `Ψ` and `L`; `exists_retainedMovingRelative_nativeContinuationSection` invokes the independent reference constructor. The reference constructor in `NativeRelativeContinuationSectionMovingReferenceSelected.lean` (blob `6f31073c71154ae43548fc1d2131dcb71d443e7a`) uses the original rates but has no equality with our supplied cylindrical certificate. The given-reference adapter under `docs/validation/relative-moving-sections-0d075/research/NativeRelativeContinuationSectionMovingProducerOfReference.lean` (blob `da24377381650fa62a875ba405a917b78b8f6be4`) is explicitly uncompiled research and explicitly does not construct its retained readout from a separately certified tube.

Consequently, a Conditional record requiring parameter-sections to use our compatible chart (or to supply a transition) would add an unresolved premise beyond the original predecessor statement. That wording is not approved by this review. The earlier tentative suggestion to use such Conditional wording is withdrawn. The original action remains Open with supporting accepted evidence until the actual producer is formally made to adopt these identity charts, or a genuine same-weight chart comparison is proved. Sharing the original datum, solution and weight is necessary but does not itself identify coordinate operators in distinct reference frames or completed state presentations.

This contribution also does not close the general parameter-sections node's separate global atlas or other parameter-face obligations. It supplies the prescribed-reference identity attachment needed here.

## Lean interface audit

The explicit section-variable orders in the reviewed applications agree with the source declarations:

- `certifiedMovingIdentity_stateDerivative`: ordinary strip, original tube and boundary proofs, window/direction, comparison families and fixed parameters, then `C`, `Q`, and the one section.
- `exists_regularIdentityMovingSection` and its record: ordinary strip, tube/boundary proofs, `C`, `Q`, then window/direction and comparison data.
- `ConstructedIdentityFaceRegularity`: the body binds its own window, families and parameters, so those outer section variables do not leak into its declaration parameters.
- The native producer is applied to `u.toContinuation`; its map is definitionally the same map used by the original certificate.

The potentially relevant finite-dimensional instances for the jet space are supplied by main mathlib: `ContinuousLinearMap.instModuleFinite` and `FiniteDimensional.proper_real`. The absence of duplicate local instances in the new record is not a missing mathematical premise. This static observation is not a substitute for elaborating the final module.

## Review of the IdentityNative correction

The corrective `identity_complexStructure` proves that pulling the original almost complex structure back through the source-time projection preserves its full target tangent endomorphism. Its simplification list is the one already used by `ContinuationData.ofStripData` and `Strip.toContinuation` in main `JainFirst/Floer/ContinuationCore.lean`.

Adding `import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family` makes the existing family definitions available for these explicit reductions. It adds no mathematical axiom, changes no chosen structure, and introduces no hypothesis. The residual, principal, and zeroth-coefficient identities now use the proved complete-endomorphism equality explicitly, rather than relying on exported reducibility. Hamiltonian and energy terms remain the original ones.

This corrects a Lean visibility/reduction issue while preserving the original statement. Fresh compiler evidence is still required for the revised source hash.

## Acceptance boundary

This review supports the mathematics of the constructed-chart result as supporting progress. It does not grant original-action, compiler, axiom-audit, CI, or merge acceptance. Two distinct gates remain: (1) the immutable revised source must pass the required fresh checks with exact commit/run evidence; (2) the joint-section producer's actual selected identity charts must be attached to these certificates, or related by a proved comparison. Until gate (2) is met, keep the original action Open even if gate (1) succeeds. After attachment, re-review the unchanged five-prerequisite application before considering any Conditional publication; Formalized additionally requires those original prerequisites to be accepted.
