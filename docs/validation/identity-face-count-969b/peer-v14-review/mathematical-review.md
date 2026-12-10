# Independent review of the V14 dependency slice used by the identity count

Reviewer: `/root/paper_alignment`, with a separate read-only contract review of the generic attachment and certified-transfer lemmas by `/root/frontier_audit`.

Date: 2026-12-10.

## Decision and scope

**Approved as compiled mathematical dependencies for the identity-count contribution:** the fourteen exact source blobs listed in `docs/validation/identity-face-count-969b/peer-dependency-map.json` at count source `0970776ee1dfee2b8645c09560b53301fe6c29d0`.

These are the same blobs compiled by peer V14 source `2a2f3e7872c69b925ab55e7051879c1602fb64f5`. This review found no hidden assumption of the target identity derivative's surjectivity, Fredholmness, or index, and no replacement of the physical datum, original complete endpoint paths, weight, or supplied reference geometry in the attachment used by the count. The ordinary regularity used by the zero-neck producer is the explicit original `RetainedProfileRegular` input, transported from the original `S.outSelect` or `S.inSelect`.

The decision is limited to reuse of these fourteen source files and their stated hypotheses. It does not change issue #204, claim its blueprint action, approve an unreviewed integration diff, or accept the still-running twelve-root identity-count contribution. Peer ownership and attribution remain with PR #205 / issue #204. The preferred integration is still the peer owner's complete accepted PR; a coordinated fourteen-file fallback must retain this exact provenance.

## Authentic compiler and audit evidence

The recovered evidence is the complete actual hosted transcript, including strict receipts and output facets, rather than a status summary. The producer was run `48525338043`, attempt 1, job `149078480457`, on helper `7b01294632671a39873a09c6ac104b09c17b907c`. The build agent independently re-fetched its final completed/success state and the artifact metadata.

| Evidence | Binding |
| --- | --- |
| Diagnostic artifact | `16397803649`; 19,134,955 bytes; SHA256 `59e5e6c4b6f220a2ff718c59e97905f798b4a5a217144ac2bf75941f1b360245` |
| Complete Audit log | 569,598 bytes; SHA256 `fcabe63513f701c54984ceef3000acdd914aa3f909c9449dd5e67cf873efcf65` |
| Fresh build log | 1,209,858 bytes; SHA256 `644461b9618b4e11c71b02f26507392c27029b5f24dea8468f26273393d90ee3` |
| Strict receipts | SHA256 `2a4b3c53b4e1db339d85eb6654326f1b8f441c89c38896da7f845b99492df724` |
| Guard | SHA256 `1f7fb3cac033e365c1356e7cb3e649d286c7118982572a01f32307bfb9d77967` |
| Final status artifact | `16398224100`; 17,407 bytes; SHA256 `21e4e32c1752815263acf448a3c783594383ad72fdceba6f01110eca31ebbcd2` |
| Compiler | Lean 4.36.0; SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |

I independently rehashed the diagnostic ZIP, Audit log, and strict-receipt file; checked every strict row's source and log binding against the immutable V14 commit; and reconciled every recorded public, contract, axiom, origin, and total row. The build agent separately checked all 311 ZIP member CRCs and every one of the 96 strict output facets against its receipt. Its integrity record is `peer-v14-integrity-recheck.json`, SHA256 `62367dce46463300087d938386fc42be696d6a7caa0666b10686400bff829dfa`.

All sixteen fresh roots—fifteen implementations and Audit—have passed receipts with exit code zero and stable inputs. The summary is `strict-roots-passed-review-required`; it is not being reinterpreted as an automatic mathematical acceptance. The independent mathematical review is recorded here.

The complete Audit has 81 required public heads, 11 expanded definitions, 653 actual declarations, and 15 implementation origins. I checked distinct names, the exact source inventory's owner/kind pairs, required-public flags, public visibility, type fingerprints, all expanded-definition names, and per-origin declaration/private/export/public/axiom counts. The recorded types and bodies are nonempty and contain no omission marker or `sorryAx`. Every declaration's recursively collected axioms are contained in `propext`, `Classical.choice`, and `Quot.sound`.

The imported fourteen-file slice accounts for **76 public heads, nine expanded definitions, and 549 actual declarations**. The excluded selected-attachment module accounts for the remaining five public heads, two definitions, and 104 declarations. The peer Audit itself is not represented as a new subset audit.

## Mathematical contract review

| Source group | Reviewed mathematical role and preservation |
| --- | --- |
| `IdentityNative` | The identity continuation datum has the same time derivative, density, complex structure, and full nonlinear residual as the ordinary datum. `identityToStrip` retains the literal continuous map and complete endpoint paths; the two round trips are exact. No index or nonstationarity condition restricts the conversion. |
| `SameTube`, `CertifiedTransfer`, `CertifiedIdentity` | The actual ordinary section and the actual identity readout agree on the same dense smooth core. Continuity extends equality to a common open neighborhood, so the literal Frechet derivatives agree. The separate surjectivity transfer assumes onto-ness only for the original ordinary certified linearization. It does not assume onto-ness or a numerical index for the target derivative. |
| `ReferenceGauge`, `MovingIdentity`, `CertifiedMovingIdentity` | At the reference neck the physical gauge is the identity on the complete compactified chart map and inverse frame. At every relative parameter `(0,c)`, the translated datum is the original identity datum. The same weight and source trace planes are retained. The certified moving comparison uses a deterministic radius shrink of the original tube, with exact map/frame readback on that region. |
| `ReferenceReadout`, `ReferenceRadius`, `ReferenceMoving` | The bounded source clock is appended to the original physical feature; the finite vertical readout is literally `T.smoothReadout (p.1.2,p.2)`. The original certified background gives the first-jet bound. The constructed radius is positive and bounded by both original radii. Its entire coefficient neighborhood is controlled. Shrinking changes the local radius, preserving the original state reader, compact tube, fibre tube, maps, and frames where used. No new asymptotic or regularity premise is inserted. |
| `ReferenceGeometry`, `ReferenceAdoption` | Completed regional values satisfy the original curved trace planes by continuity from the dense core. The full endpoint paths are fixed. The native reference is built from the same original frame and compact tube, with proofs retagged through the reference identity; its source planes and raw tube are explicitly retained. The expanded runtime body shows those fields, including `Fr.frame`, `Fr.matrix`, `T.tube`, `T.smoothReadout`, and `Q.restrictedTube`. |
| `NativeRelativeContinuationSectionMovingAttachment` | `movingRelative_nativeContinuationSection_at_reference` consumes a caller-supplied moving reference and constructs the joint section and its actual state/parameter derivatives from that reference's physical readout. It does not reselect the frame, tube, or reference. The existing existential producer obtains a reference from the full-end-jet inputs and invokes this producer; its public existential signature is byte-identical to the inspected main version. |
| `SelectedIdentityAdoption` | `NativeSectionChosen` retains all nine native properties: joint smoothness, the zero equation, actual slice and joint derivatives, the raw state formula, the actual parameter derivative, smooth-core physical readout, core zero equivalence, and regional zero-to-weak-equation implication. At zero neck, `zeroChosen` uses the original all-strip regularity witness once, derives actual derivative equality, and returns a packet with onto state derivative. `exists_startingProfileRegular` transports the actual `S.inSelect` or `S.outSelect`, with its existing radius and limit. The installed selector chooses from this proved producer, keeping all original family, parameter, weight, and full-path arguments. |

The runtime public constructor types for `CertifiedReferenceReadout` and `NativeSectionChosen` are included in the audited public inventory, so the records' physical obligations are visible in the complete transcript as well as in the source. The nine relevant definition bodies were checked against their role above. In particular, the selector body is `Classical.choose` applied to the exact `exists_retainedStageChoice` with the original arguments; `zeroNeckChord` retains the original path value; and `zeroNeckOrdinaryStrip` retains the original map.

The review of the generic attachment and certified-transfer contracts was independently corroborated by `/root/frontier_audit`: it found no circular target Fredholm/index/onto premise and confirmed that the supplied reference is used directly.

## Limitation of the old selector and how the count addresses it

The peer zero-neck proof locally proves equality with the original certified ordinary linearization, but its existential result retains only the native packet and surjectivity. That fact alone does **not** justify recovering an index certificate from the weak selector's `Classical.choose`.

The identity-count source does not make that inference. Its `RetainedComparison` proves the actual index comparison for every already supplied packet using the packet's original reference geometry and exact frame conjugacy. The final `selectedNativeIdentity_*` corollaries then instantiate the peer's existing selector itself. The dependency review therefore does not silently strengthen the peer selector's contract.

## Source and integration boundary

Every proposed dependency blob was independently compared both to V14 commit `2a2f3e7872c69b925ab55e7051879c1602fb64f5` and count commit `0970776ee1dfee2b8645c09560b53301fe6c29d0`. All fourteen match exactly. The complete file list and blobs remain in the count's source-qualified dependency map.

This review authorizes reliance on the exact compiled lemmas under their actual hypotheses. It does not itself establish that a later fresh-main integration retains the same imported dependency graph, nor does it excuse the count's own fresh implementation/Audit build. Any changed imported source or owned-root blob needs the corresponding renewed qualification. No peer source, blueprint status, or ownership was modified during this review.
