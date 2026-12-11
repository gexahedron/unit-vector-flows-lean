# Independent source review: central third compiler repair

## Result and exact scope

**PASS for the bounded source repair at `b77b119d45077a20c40ed96a93cd82d659b93ad1`.** I found no concrete mathematical or inspected API blocker in its four disclosed edit groups. This is an independent source, original-diagnostic, and immutable-tree review. It is not a successful compilation, fresh-receipt acceptance, or acceptance of the full continuation sliced-inverse construction.

The reviewed commit has tree `e22aafa7410dfe0ec9a8eb9309434848f81ddfc3` and sole direct parent `9764c798605e55b4a31f3758816e51903c9f43d4`, whose tree is `63c1ddb5323814089a33a7b925c2365f6b18e813`. I read the complete old and new owner, its complete repair note, the relevant unchanged audit sections, and the pinned primary API definitions identified below.

The source is [NativeContinuationPreglueReadoutRegionalFrame.lean at the reviewed commit](https://github.com/gexahedron/unit-vector-flows-lean/blob/b77b119d45077a20c40ed96a93cd82d659b93ad1/JainFirst/Pairwise/NativeContinuationPreglueReadoutRegionalFrame.lean). The authorial repair note is [third-compiler-repair.json](https://github.com/gexahedron/unit-vector-flows-lean/blob/b77b119d45077a20c40ed96a93cd82d659b93ad1/docs/validation/continuation-central-cutoff-commutators-6e96/source-promotion/third-compiler-repair.json).

| Object | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| Parent owner | 14,311 | `e7e4e95acfabf77512776ca39fdaa7fe0d047ced78701b6c4a7f190b86996fb2` | `06e09b6c09395cfdffcb78b2db0cb2c108d0be48` |
| Repaired owner | 14,444 | `ecf053ede9ce08fb64d3e85c7fb267b1543a6e5b40f7f2fed5351a05e7a5b848` | `37d0270109af86020481ef33327f41971bbf4c32` |
| Repair note | 2,252 | `f1a007fc1fa753ef3521ca1b37f5060b62be6a0f9fde8e17147cf6916153b94c` | `bf4da9d443a67d86afb76803c2053382dedf9238` |
| Unchanged central audit | 30,527 | `fd8b5fe7aa738dea83f186b2780547daea3550f1792f23c32853bd5146f8b7c7` | `b7bd61902c5350a55088fcc6c59aededf65bf4c4` |

The complete nonrecursive Git-tree comparison visited seven changed tree pairs. Each returned tree was complete and its Git tree object identity was independently reconstructed. Exactly two leaf paths changed: the owner was modified and the repair note was added. Every sibling outside those paths remains identical by Git object identity. This verifies that the other thirteen selected roots, audit, parser, manifest, compiler controls, workflow files, and budgets are not changed by this source commit. No conclusion here depends on a capped repository comparison.

## Original failure binding

I independently retrieved the complete decoded original hosted log for run `48675094130`, attempt `1`, job `149610915220`. The original readable index identifies the push producer as `778c457d5104d0957f936812ac134e9b228cca7c`, with the matching workflow SHA and repository. Its source copy is the parent owner's exact 14,311-byte `e7e4e95a…` content.

| Original record | Bytes | SHA-256 |
| --- | ---: | --- |
| Full timestamped job log | 161,783 | `88c9424b3ab701096167553281f250ff4ff3b92a198af43ebeec0f48dfa16fcc` |
| Recovered original incremental log | 5,003 | `84238cc550405a3aecac36d1e68cb336c31038de0f2f184fc1556612f26008d1` |
| Recovered printed readable index | 4,868 | `697341b89af2bd1224215e092b02863bae041ff275f38bd1bd22e12a11a7ef6f` |

The incremental recovery retained the original text and newlines and removed only the Actions timestamp prefix from each line. Its independently computed size and hash exactly match the original printed index. The indexed increment has one unused-section-variable warning and three error headers, all in this owner:

1. The private `preglue_vertical_atCentre` unnecessarily retained `[FiniteDimensional ℝ Amb]`.
2. The Gram left-inverse application used the literal compactified feature `W.features (stripParameter z.1, chordParameter z.2)`, while the goal still used `stripMap W.features z`.
3. The lower forward boundary `change` encountered the original frame at `(s, 0) + (0, 0)`.
4. The upper forward boundary `change` encountered the original frame at `(s, 1) + (0, 0)`.

The hosted command was the unchanged fourteen-root incremental build with warnings treated as failures. The original output ends with this owner failing and build exit code 1. It supplies no successful fresh replay or accepted audit for this candidate. No archive extraction, binary replay, or successful acceptance-wrapper invocation is asserted by this review.

## Exact edit reconstruction

I independently counted and applied the disclosed substitutions to the original text, obtaining every byte of the repaired owner. Applying their inverse in reverse order recovers every byte of the original owner. There are four groups and five occurrences:

| Group | Occurrences | Effect |
| --- | ---: | --- |
| Add direct `import all JainFirst.Floer.StripDomain` | 1 | Makes the actual compactified strip-map body directly available to the explicit simplification |
| Add scoped `omit [FiniteDimensional ℝ Amb] in` immediately before the private preglue vertical theorem | 1 | Removes precisely the class reported unused |
| Extend the Gram readback's `simpa only` list by `Floer.stripMap` | 1 | Normalizes the same literal feature argument on both sides |
| Extend `rw [hFrames]` to `rw [hFrames, hPairZero, add_zero]` | 2 | Normalizes the already literal zero shift in the forward lower and upper plane proofs |

The existing direct import of `CompactFiberDerivative` is retained. No option, heartbeat limit, implicit-variable policy, existing domain, datum, radius, shift, coefficient, coordinate, or theorem assumption is changed. No linter is disabled. The new omission is scoped to the one private declaration and precedes it directly; it does not affect a following public declaration or an intervening doc comment.

## Mathematical and primary API review

### Actual fibre derivative and compactified features

The literal fibre derivative is the full derivative at the given feature/fibre point composed with the vertical inclusion. The new proof does not replace that derivative, discard a derivative term, or assume a desired inverse. It uses the same injectivity certificate already retained in `FixedCoefficients`.

At the reviewed commit, `stripMap u z` is defined as `u (stripParameter z.1, chordParameter z.2)`. Therefore the new `Floer.stripMap` entry normalizes the exact argument at which `A.readout_injective` was obtained from `W.features_mem`. The two sides of the actual reported mismatch then have the same derivative, same feature point, same vertical inclusion, same Gram left-inverse, and same vector `W.tube.frame 0 z a`.

The pinned Gram theorem takes the actual continuous linear map, its injectivity proof, and then the input vector, and concludes its left-inverse identity. The repaired application has exactly that order. It does not add a surjectivity, isometry, coefficient exactness, or point-recovery premise. It does not unfold the adjoint or the total derivative to evade the reported transparency boundary.

The preceding rewrite still uses `readout_vertical_centre_frame W hz a`, which derives the actual ambient derivative of the original inclusion from the retained centre-frame and readout data on the closed strip. The original state, original feature map, and original tube are unchanged.

### The scoped private-helper omission

The complete private theorem statement and proof term remain textually unchanged. Its proof still obtains the existing vertical centre-frame identity at `(W.tube.frame 0 z).symm a` and simplifies the fibre derivative and the continuous linear equivalence's inverse identity.

Removing `[FiniteDimensional ℝ Amb]` strengthens the intended private telescope by eliminating precisely an unnecessary class. This is not described as literal equality of the old and new inferred private theorem types. The actual compiler identified the class as unused; the public geometric assumptions are not weakened or replaced. No omission is applied to the Gram left-inverse helper, which continues to use the finite-dimensional ambient construction it needs.

### The two forward trace proofs

Each proof already defines
`hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point)`
by reflexivity. It already specializes the physical-coincidence frame theorem to shift zero and derives its shifted point premise by the same `hPairZero` and `add_zero` identities. The new rewrite performs that normalization in the resulting frame-composition goal as well.

For the lower trace, the frame argument becomes the literal original `(s, 0)`; for the upper trace it becomes `(s, 1)`. Both preserve the same physical coincidence hypothesis, component state `x`, original component core membership, original preglue zero state, original branes, and original lower/upper plane fields.

The subsequent tangent argument is unchanged. It compares the original component tangent statement with the original preglue tangent statement at the same physical point, using `V.centre_map`. It does not identify arbitrary tangent presentations from equality of supports. The reverse plane statements and the two-direction frame inverse theorem are unchanged.

### Independently fetched primary definitions

All five complete files below were fetched at the reviewed `b77b119d…` commit and rehashed. Their Git blob identities also agree with the primary files used in the preceding independent half-strip repair review.

| Primary file | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| `JainFirst/Floer/StripDomain.lean` | 2,554 | `838141116f23eb85b7ba97d6c3c346008fd9a7091818b65c5b822a1e88d22b93` | `62cb92abf9466078052440dff701bfe872ce5452` |
| `JainFirst/Floer/V4/PairExistence/CompactFiberDerivative.lean` | 6,001 | `09e11a45ae413acee780d969f027db5c453f8df8c6baac5bd8a7e30f4de0b31b` | `6d8ea24eef4b77515581e48c875278e8e5e57630` |
| `JainFirst/Pairwise/CobordismFixedBoundaryAmbientLeftInverse.lean` | 6,991 | `92c7bd01571ce259641a077d8a807567717feed6800fdd707c6c726542e55f8b` | `c2ca5b076d94d7df9248a962cf60188c1fe54422` |
| `JainFirst/Unconditional/ContinuationPreglueResidual/Norm.lean` | 9,823 | `c150b05b269ea0fcccf8d400fa6cfe314691117cf6c85fdbc59a5f00ee4843e9` | `bafc1b632c7de62f26a31bbc4e31422b508d63e8` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/Interfaces.lean` | 38,746 | `04f4bdb0a04c9dc6ab9d2c74dd3386af1197c75d10a0d850a31817c57d85aeee` | `211f77a8006aa61664a9e69bfe470d4b260bb789` |

These are primary source definitions and theorem signatures, not an inference from a successful downstream compilation.

## Public contracts and unchanged exhaustive audit

An independent source-header extraction and byte comparison found the same seven complete public theorem headers, in the same order:

- `componentToPreglueReadout_eq_frames`
- `preglueToComponentReadout_eq_frames`
- `preglue_component_readout_inverse`
- `componentToPreglueReadout_mem_lower_plane`
- `componentToPreglueReadout_mem_upper_plane`
- `preglueToComponentReadout_mem_lower_plane`
- `preglueToComponentReadout_mem_upper_plane`

All are in `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft`. The ambient variable commands, notation, local instances, and all seven public statement bodies before their proofs are unchanged. The source contains four explicitly private theorem helpers and four local instance commands; these are source-written counts, not a prediction of generated Lean declaration counts.

The unchanged audit explicitly lists all seven public heads and all four private helpers of this owner, including the newly scoped `preglue_vertical_atCentre`. It resolves each private helper only within its actual owner bucket, requires a unique private user-name match, verifies the exact theorem kind and origin, and emits the complete closed actual type. No expected textual private telescope is weakened or replaced to accommodate this repair. The newly compiled private type must be reviewed from the next actual fresh output.

The broader unchanged inventory remains thirteen implementation owners, fifty required public heads (forty-eight theorems and two definitions), two required public bodies, and thirteen required private theorem contracts. These are the existing source-design inventory, not actual counts from this failed run. The actual-origin pass, body checks, closedness checks, safety checks, and permitted standard axiom set remain unchanged. The parser and manifest are byte-identical by the complete tree comparison.

## Validation performed and remaining boundary

Performed independently:

- Read the complete old and new owner and the entire repair note.
- Recomputed UTF-8 byte counts, SHA-256 values, and Git blob identities.
- Verified the commit's exact sole parent and exact tree.
- Reconstructed all changed Git tree objects and the complete two-leaf delta.
- Recovered the original indexed incremental text from the complete hosted job and matched its original size and hash.
- Verified all four edit groups and all five occurrences in both directions, recovering every original byte.
- Compared every complete public source header and inspected the original same-data hypotheses and conclusions.
- Fetched and checked the five complete primary API files, including the literal strip-map and fibre-derivative bodies and Gram theorem argument order.
- Checked that the altered private helper remains covered by the unchanged actual-origin audit.

The native workspace was unavailable. I did not run Lean, Lake, a local parser/AST executable, a receipt wrapper, an archive restore, or a binary replay during this review. The pure JavaScript byte/hash/reconstruction checks were executed and cross-checked with standard hash vectors and the returned Git object identities. No production owner, manifest, controller, branch, or acceptance gate was modified by the reviewer.

The source is suitable for the next unchanged hosted validation lane. Actual acceptance still requires successful compilation with warnings treated as failures, all fourteen fresh roots, the complete fresh audit and private types, original receipt/source/control bindings, and independent mathematical contract review. The full `continuation-maps--breaking-sliced-inverse` action remains Open.
