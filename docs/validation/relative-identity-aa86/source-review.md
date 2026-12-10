# Identity face: independent source and original-contract review

Date: 2026-12-10. Reviewer: the independent paper-audit agent for claim #204.
Source checkout HEAD at this review: `e5d072f1366cbc186c769c36c41118dc574dfb7f`. The table below, rather than HEAD alone, identifies the reviewed source snapshot because several implementation files were not yet committed.

**Status: static source review only; uncompiled.** No strict compilation receipt, exhaustive compiled axiom audit, or full-action acceptance is asserted. The compatible native cache was still being recovered when this review was written. Any later edit changes the reviewed snapshot and must receive a corresponding follow-up review.

## Independently reviewed source snapshot

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/RelativeIdentityRegularity/IdentityNative.lean` | `dde5cc85ef8a8d644d8733e909efe531b931628f51311e2109de55974d55c67a` |
| `JainFirst/Unconditional/RelativeIdentityRegularity/SameTube.lean` | `deac92a152504c62f16a2cb9cd4e9c22cc42734a506f8548599886c90e5ec07c` |
| `JainFirst/Unconditional/RelativeIdentityRegularity/ReferenceGauge.lean` | `cac10f78b466fb44c796b169ee60954209337998fbe0d543b3cb15948c18a7c7` |
| `JainFirst/Unconditional/RelativeIdentityRegularity/CertifiedTransfer.lean` | `d6de4c540784dd77c03695d45be30f8154b8cee9d4cf6d11cb3b870965bba501` |
| `JainFirst/Unconditional/RelativeIdentityRegularity/RetainedSelection.lean` | `ce018306efcbc49e1bf8153d022fca0fb486ae7f8dcb07c0d7976bf63ddd6a28` |

The reviewer did not author those five files. The two reference-attachment files listed at the end were authored by this reviewer and are not represented as independently reviewed here.

## Original mathematical contract

The active action is `continuation-analysis--identity-face-regularity`. Its conclusion concerns the state derivative of the actual joint continuation section at neck zero, at the original weight, for every ordered pair of complete chords and every native identity solution. The data must remain the same selected cylindrical member, with its full almost complex structure. Stationary solutions and the empty proper stage are included. The lower boundary at zero neck is the stationary starting test graph and the datum is literally `ContinuationData.ofStripData A`.

The intended route has five original inputs: cylindrical all-strip regularity; parameter data; parameter sections; the common weight; and the selected comparison endpoints. Parameter Fredholmness is not one of those original inputs. A proof that requires target Fredholmness, a different selected datum, a smaller weight, or a separately chosen unmatched chart would need explicit further work and cannot close this action under its original contract.

The paper agrees with that contract. In `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, the round-trip clock is zero at zero neck, the relative Hamiltonian vanishes there, and the same selected comparison parameters remain held fixed. The text explicitly retains the whole selected almost complex structure, including the possibly nonsplit central region. No manuscript amendment is indicated by the present identity argument.

## Findings by mathematical step

### Literal identity datum and all solutions

`IdentityNative.lean` identifies the actual time derivative, density, and off-shell residual of `ofStripData A` with the ordinary strip quantities. It retains all of `A`, including its Hamiltonian and almost complex structure; the general identities are not restricted to zero Hamiltonian. `identityToStrip` keeps the compactified map, both ordered complete chord maps, both boundary conditions, smoothness, equation, and finite energy. Its inverse is the existing `Strip.toContinuation`.

This is the right direction for consuming all-strip regularity at an arbitrary native identity solution. It does not impose an index condition, nonstationarity, a new bound on energy, or a replacement chord carrier. The principal and zeroth identities use the supplied spatial tube and actual coefficients. No seed product structure is substituted for the selected datum.

### Equality of completed derivatives without a new Fredholm assumption

`SameTube.lean` uses a common open set `U` inside the supplied tube region. Both completed sections are continuous there and have the same actual residual on `U` intersected with the smooth core. The core is dense in the tube region; since `U` is open it is dense locally in `U` as well. Equality of the physical residuals gives equality in the Lp target, and continuity extends this equality to `U`. Consequently the completed section germs and their derivatives agree at zero. Surjectivity is transferred from the original certified derivative by actual equality.

This argument is mathematically sufficient without Fredholmness of the target derivative. It does not try to deduce a closed range from a dense image and does not rely on a one-way chart-to-selection implication. It also makes its essential limitation explicit: both maps and inverse frames must come from the same supplied `S`. A mere equality of zero sets, a topological atlas identification, a pointwise symbol comparison, or a readout on a separately selected tube does not satisfy this hypothesis.

### The moving reference frame

`ReferenceGauge.lean` proves that a gauge acting identically on the target retains the inverse vertical frame on the original coordinate region. The proof uses the existing vertical-frame identity of the actual postcomposed tube. Applied to the relative moving gauge at its reference neck, the entire physical gauge is the identity. Therefore the frame is the original `S.frame`, for either direction of the round trip, at every state of the original region.

Together with the existing complete-map identity, this supplies the frame and map equality needed for the off-shell residual comparison. It preserves the original state reader, weight, curved trace planes, and full endpoint paths. It does not assume that the full moving family is stationary away from its reference neck.

### Realizing the original certified cylindrical section

`CertifiedTransfer.lean` obtains the actual ordinary residual of the existing `C.sectionMap` on a smaller open value ball. The positive local radius is bounded by the original spatial radius and the original compact tube radius. This restriction is necessary because the public certificate does not itself retain a comparison of those two radii. It is a restriction of a neighborhood in the same weighted Banach space; it does not change `C.S`, the weight, the frame, the map, the section function, or `C.linearization`.

The physical residual proof uses the exact original finite readout and its whole first spatial jet, including derivatives of the actual frame. The zero-Hamiltonian premise is explicit and is satisfied by the retained cylindrical data. The realized-chart construction additionally uses the original curved boundary tangents, bounded original inverse frames, and the exact ambient inclusion norm identity. Its center is the original solution, its section vanishes there, and its derivative is exactly `C.linearization`.

`LevelRegularInOriginalChart` retains both the original weight certificate and the same `C` extracted from `CrossBlock.LevelRegular`; it does not discard the witness before selecting a replacement. The existence of Fredholmness inside the inherited cylindrical weight certificate is harmless: no Fredholmness of an independently constructed continuation operator is assumed or inferred here.

### Retaining the selected members and the one weight

`RetainedSelection.lean` applies the construction directly to the supplied `S.outSelect s b` and, for `edge ∉ s`, `S.inSelect s hs b`. The datum remains `retainedData hQ T p s b`, and the lower/upper embeddings and their carrier equalities are those of the selected profiles. The definitions quantify over every pair of complete Hamiltonian chords and every actual strip. The empty stage is not removed and stationary strips are not excluded.

The assembly theorem calls the original packet-and-member selector once, destructures its tuple, and returns that same tuple augmented by the realized-chart property. The original positive weight, common packet, end parameter, windows, and stage member parameters remain unchanged. The profile transfer is an implication for an arbitrary supplied selection, not a second choice of generic parameters.

## Remaining full-action obligation

The inspected sources establish the ordinary identity equation, realized regularity in the original certified chart, and an exact derivative transfer for a moving section already attached to that same chart. They do **not** by themselves construct the actual completed joint continuation section on that prescribed reference.

To close the original action, the producer for `continuation-analysis--parameter-sections` must supply, on this exact reference state space and a common open neighborhood of zero:

1. the actual joint moving section and its continuity/smoothness;
2. an off-shell residual formula for the fixed identity slice, including the actual moving map and inverse vertical frame;
3. identification of its state derivative with the derivative of that fixed slice;
4. literal retention of the selected datum, endpoints, common weight, and comparison parameters.

The reference-attachment sources constructed in this contribution make a finite geometric input for that producer from the exact `C.S`. They do not prove the missing completed-section producer. PR #173 contains a supplied-reference producer in its research sources, but that research was uncompiled when inspected and must not be used as an accepted theorem. Independently selected existential charts from that PR are also insufficient without a reference-preserving attachment theorem.

A different route could use a genuine bounded coordinate equivalence of the completed weighted spaces, with the actual sections related by the corresponding target bundle map. The present sources do not claim such a coordinate-change theorem. A transfer lemma requiring target Fredholmness would instead introduce an extra original-contract premise.

**Disposition:** the mathematical reduction is faithful and useful at the source level. Full action status must remain Open until the prescribed-reference joint-section attachment is supplied and the owned sources, exhaustive axiom audit, and independent final contract review are completed. There is no identified paper/formalization mismatch requiring a paper edit; the outstanding issue is an explicit formal attachment obligation.

## Authored reference handoff (not independent review)

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/RelativeIdentityRegularity/ReferenceReadout.lean` | `f3b841bc227dc8dc1c8f40e12002e099316fac2e2a445782bcc0ca2e06e7c49c` |
| `JainFirst/Unconditional/RelativeIdentityRegularity/ReferenceMoving.lean` | `92d2f5e729336de5c7a11c205c73173e27a3b0ed45c3197c3cda431c7c3981e1` |

`ReferenceReadout.lean` obtains a bounded whole first jet after appending the longitudinal clock directly from `C.background`, and chooses only a positive local coefficient neighborhood inside the same completion. `ReferenceMoving.lean` constructs that input in the shear-invariant ambient sphere domain, proves preservation of its coefficient neighborhood for every neck, and identifies its physical readout with the actual relative moving tube near the reference neck. These files use main-source interfaces and make no assumption that the moving coefficient/section producer has already been accepted.
