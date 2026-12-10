# Independent review of the original ordinary translation wrapper

**Result: PASS for the bounded mathematical and source/API review. UNCOMPILED; no kernel acceptance is claimed.**

The reviewed implementation is `JainFirst/Pairwise/NativeOriginalOrdinaryTranslationOrbit.lean` at research checkpoint `90057b6ce0d23d8a429d42749880642cd1bb81d7`, under `docs/research/continuation-readout-retention-6e96/original-ordinary-translation-retained-hypotheses-candidate/`. It is 7,172 UTF-8 bytes / 149 LF-terminated physical lines, SHA256 `6b5fa20261045849dca5a35b0d3aa07d88184f5a0fbe45cd15cefb971df00aaf`, Git blob `1bbb2aefb04b4e2bde5d095064c65261becba7dd`.

## Historical hypothesis correction

I compared the complete corrected source with the original `5de3ba8e447df36e9b95c1697b139a1583d427dc` candidate, SHA256 `da82ba09bbbd524cf4393a3f1dcff371b42abae3b27049869d497c26cbd8cca8`. Removing exactly the two `include hw in` lines recovers every original byte.

The added commands retain the existing `hw : StageWeight G φ P δ` in each public declaration. This corrects an omitted proof-only section hypothesis in the historical candidate; it changes the intended exported theorem telescopes and is not described as a theorem-type-preserving or purely proof-local edit. The Hamiltonian identity, nonstationarity, nonempty-stage condition and original-packet inputs are already declaration-local. This was a static correction following the independently observed section-hypothesis issue in the separate directional package; no compiler diagnostic for this translation candidate has been produced.

## Same original section and native weighted state

The private helper applies `exists_mixedStageCompatibleCoreTranslationOrbit_of_ambientChordJets` to the literal supplied `C`. I checked the full production signature and argument order: original graph and vertex data, axes, strip, `C.frame`, Hamiltonian identity, nonstationarity, strict rate margin, `hEnd u`, then `C.tube`, its original canonical compact-tube equality, bounded background, coefficient domain, openness, background membership/equality, and the original two coefficient smoothness fields.

The completed witness belongs to `StripW1p δ C.planes 4`. The raw representative is the full original three-slot `stripJet δ` of the physical longitudinal derivative read by `C.tube.frame 0`. Neither the chart nor its weight, moving boundary planes, strip, tube, coefficient data or Hamiltonian is selected again. No frame-tail certificate, alternate completed section, Fredholm premise or right-inverse premise is added.

The result retains four separate facts: full raw weighted-jet equality almost everywhere, its physical value-slot equality, nonvanishing of the completed state, and its membership in the kernel of the original `C.linearization`. The second follows by projecting the first slot of the same almost-everywhere equality. The exposed `stripJet` body uses `exp (δ * |s|)` times the value and the two within-derivative slots on `Floer.closedStrip`; the measure is the restriction to `Floer.openStrip`. It does not replace the derivative slots by an unweighted or truncated surrogate.

I also checked the exposed `CompletedPhysicalSection.planes` and `linearization` definitions. The production helper's planes and spatial linearization are exactly the maps defined from these same fields, so its kernel conclusion has the required original target. The auxiliary normalized slice produced by the upstream construction is discarded. This wrapper neither identifies it with the original physical phase nor changes that phase.

## Rate supply and quantifier order

For `exists_originalOrdinary_translation_of_stageWeight`, the explicit `stage ≠ ∅` premise feeds the existing `memberEndJets_of_stageWeight` theorem at the supplied `hw`. Its result is one rate strictly above the original `δ`, for the given original end chords and every strip between them, with all-order ambient end jets. The wrapper uses those actual jets for its fixed `u`; it does not infer a strict rate margin from a merely first-order estimate at `δ`.

For `exists_originalOrdinary_translation_of_originalPacket`, the existing `NativeOrdinaryStagePhaseSliceInverse.exists_retained_ambientEndJets` is called with the same stage, chords, retained weight and `OriginalLocalPacket`. Its production proof handles the empty stage from that packet and the nonempty stage from `hw`. The packet is an explicit retained-data premise at the same family, parameter and weight. No new packet or parameter is chosen, and no nonempty-stage premise is silently imposed on this second theorem.

The native `AmbientEndJets` predicate is the exact all-order closed-strip derivative bound toward the original parametrized end chords required by the production orbit theorem. The wrapper does not promote the separate exterior geometry's first-order-at-δ estimate to this stronger input.

## Pinned API availability

I independently fetched every file below at both `823065e09d10b0251c770b0f399ce9424fd15f50` and `ddf9be6c554ab60181fd0a97709930fd7aa34159`, checked the complete text and recomputed SHA256. Each pair has identical bytes and Git blob identity. These are the five direct imports and the two additional directly used definition owners.

| Source | SHA256 |
| --- | --- |
| `JainFirst/Pairwise/MixedStageCompatibleCoreTranslationOrbit.lean` | `906d6ae796d1931e38fcffda5f8adaf5583fa03497b94540a82dd6df60b607c5` |
| `JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseOrbit.lean` | `5e5e926cebc47c108d66cf6b45a029b470d06a9abd12dc8d3a52d8eee9e4ccd4` |
| `JainFirst/Unconditional/SelectedEndJets/Main.lean` | `5c5122a09642dccb9c962bcf27299f8329017c05ba6def8e8ddeee0d1cc21005` |
| `JainFirst/Unconditional/SelectedSection/Interfaces.lean` | `0662053b9b604012a738bccf46281c0a4a0d452581413181647478db377ba860` |
| `JainFirst/Unconditional/SelectedEndJets/Interfaces.lean` | `972b4683eb1564845eef20c4579be7b6fe28e902aac39fee18a95d2c5019d393` |
| `JainFirst/NativeInterface/V2/StripSpaces.lean` | `58f99553fd3f7d54ab8e19f0268226af9bcd304d338f5e953207a7741a7372d2` |
| `JainFirst/Pairwise/NativeBaseStageOriginalPacket.lean` | `674fe0ad85658ab8b12b67d7693b9e03aed41072aada08c3867ae1c08f5c4247` |

The interface bodies used for reductions are exposed; the candidate also directly imports-all both relevant section/end-jet interfaces. I found no concrete source/API blocker in the reviewed applications. This seven-file availability check is not an exhaustive transitive build-closure or recipe-admission claim.

## Acceptance boundary

The explicit source inventory is two public theorems and one private helper theorem. The anonymous local `Fact (1 ≤ 4)` instance and any generated declarations must additionally be included by an eventual actual-origin audit; the three explicit theorem commands do not describe that future total.

No compiler, cache restoration, production source edit, workflow activation or mathematical acceptance was performed for this candidate. Its eventual validation must inspect the actual exported types, including both retained StageWeight hypotheses, the private helper, every actual-origin declaration, recursive axiom sets and source-bound fresh receipts. The overall breaking-sliced-inverse action remains Open.
