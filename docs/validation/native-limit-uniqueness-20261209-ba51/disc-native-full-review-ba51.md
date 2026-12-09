# Independent review of all six DiscNative theorems

Date: 9 December 2026. Reviewer: `claims_audit`, independent of the DiscNative author. This is a new exact-source mathematical review, recorded remotely after the shared workspace became unavailable. It covers every statement and proof in `DiscNative.lean`, including the final half-plane alias repair.

## Exact source

The target was fetched at proof commit `3c7ae393c26252cd3de8c4592a5e19f8a5b175c3`. Its Git blob is `8da79cebd02598febb35101608ba4895f7106611` and UTF-8 SHA-256 is `c478814f59d660ee0c9be093914ace20a00ad68489a1c5ad1edffd773e4ac4d6`. It is byte-identical to the independently reviewed alias-fix candidate.

These supporting APIs and definitions were inspected. Their hashes attach the review to unchanged bytes in later checkpoints.

| Source | Git blob | SHA-256 |
| --- | --- | --- |
| `JainFirst/Unconditional/NativeLimitUniqueness/DiscNative.lean` | `8da79cebd02598febb35101608ba4895f7106611` | `c478814f59d660ee0c9be093914ace20a00ad68489a1c5ad1edffd773e4ac4d6` |
| `JainFirst/Unconditional/NativeLimitUniqueness/DiscCompare.lean` | `4276205419a1b8f254f767b38386802a6a80ebb9` | `757d1e8e01707bac3010395d9f242cd511958e5e6c11eb9ae771fc791b9b0988` |
| `JainFirst/Unconditional/NativeLimitUniqueness/DiscFaces.lean` | `1c7503c1c60525ce69247de4de4c7f86cd0b21b6` | `d2c74c5839f15317a042b3952409e9bdc78c97613a3b76626f8e8b547170f70a` |
| `JainFirst/Unconditional/DiscNativeConvergence/Main.lean` | `5677aaeca4499c92268f0c2f27893c12a72b83fd` | `724f9a2ab693345d220fc350c22aed9c1084d2014a7d4197d65ebc500f086194` |
| `JainFirst/Unconditional/DiscFaceBuildings/Face.lean` | `cbf3f5f6d68e1c670a64451b2718061a7409e823` | `929ec85c1dc58450c601270bf5f6327498b8f3216e201b61557266eede526db5` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/MarkedDiscArea.lean` | `763eb68858d9687915fa8b13f2dd2c9283dba837` | `b7238d547d135c24b048c31b0af4dba5754697476d34a95a3cf0fcbeaa20e207` |
| `JainFirst/Native/NativeDiscFacePreglueDomain.lean` | `efa23915921a38730a8d3a330b4e6d396931658a` | `abcabe0955a4ae16dcaf4919d3734b02a31b9cf6aa5b8a46e7a941ef7b843ccc` |
| `JainFirst/LagrangianBoundaryEnergy.lean` | `505ed5e41efb3839cc0f15d75fb05801d04ef978` | `f8eed793560e0042171c551a50124274e9374e69672011889b3f88d773afcc12` |

## Mathematical review

### normalizedFibre_halfPlane_smooth_area

The theorem uses the supplied `NormalizedRep a` itself. Its auxiliary attached disc has exactly `v.val.map.val`, mark `oneBoundary`, and the existing evaluation equality `normalizedRep_apply_one v`. Applying the published marked-disc area theorem therefore supplies smoothness, integrability and the full area identity for this same map and actual area. Multiplication by the mark one simplifies literally; no new representative is chosen.

The local `hHP` identifies two exposed definitions that are both literally `{z | 0 ≤ z.im}`. Its reflexivity proof and its use in the simplification list only expose this common domain. They change no orientation, measure, derivative convention or density normalization.

### faceDiscRead_smooth_area

The two cases are the actual first-label and second-label stationary-bubble alternatives. Each uses the existing `normalizedOut` representative at the original chord endpoint and the first theorem. I checked `faceFibre`, `faceUpper`, `faceRepOut` and the published `faceDiscRead` definitions: the target is exactly the named normalized reference disc read through the standard Cayley coordinate. The published `faceDiscRead_eq` also identifies it with the original chosen marked representative and its actual unit mark. All three analytic conclusions thus concern the same target consumed by native convergence.

### nativeFace_area_pos_of_monotone

The explicit `harea` hypothesis is applied to the actual normalized face disc. Its original relative class is recovered by `normalizedRep_class`, and the existing Maslov-two fibre property makes its area `Real.pi * 2`. This is positive. Positivity is derived from the stated original area/Maslov identity and existing fibre membership; it is not an extra compactness, nonconstancy or positive-area assumption.

### nativeFace_eq_of_retained_readings

Both readings use exactly the same supplied strip sequence `w`, original pair datum and complete chord. Their target maps and areas are the actual named face reads and face areas. The previous theorem supplies the required smoothness, integrability and area identities for both.

I checked the comparison interface: `discReadings_positive_affine` obtains equality of the two areas from the two energy limits of this same original sequence, so positivity of the first also gives positivity of the second. Its comparison retains the supplied nodes and scales, and returns equal sides and a positive affine source relation without an extra bounded-relative-scale hypothesis.

The equality direction is correct. The comparison returns `faceDiscRead g z = faceDiscRead f (r*z+d)` and `faceUpper f = faceUpper g`. The proof calls `face_eq_of_affine_read g f` with the reversed side equality, yielding `g = f`, then reverses that equality to conclude `f = g`. It does not assume an inverse affine relation.

The inspected face/fibre comparison preserves the original marked disc quotient and relative class. Its positive boundary-affine gauge fixes the marked boundary point. Thus the conclusion identifies the actual native faces, including their side and full chord indices, rather than only their images.

### nativeFace_eq_of_fullConverges

The physical sequence is literally

`fun n ↦ unaryConfigurationStrip D a b z z (hI.markedStripData a b) (u n)`.

Each input full convergence witness is read using exactly the existing named `nativeDiscReading hTP hI hab ...`. I inspected this API in `DiscNativeConvergence/Main.lean__: it returns a reading for that same strip sequence, original side, named face read and actual area. The wrapper neither passes to a different sequence nor assumes invariance of arbitrary full-building convergence. The two original node/scale choices remain those of the two named readings; their relation is supplied by the analytic comparison.

### nativeFace_eq_of_fullConverges_of_monotone

The final wrapper applies the preceding theorem and discharges its sole positive-area input with the Maslov-two positivity theorem for the same face and same `harea`. No extraction, existence or uniqueness premise is added. The generic geometric hypotheses remain explicit; the ordinary-stage/base and retained trine family wrappers discharge their area hypotheses with the already published family identities.

## Verdict and evidence boundary

I found no mathematical gap in these six statements or proofs. The original source sequence, complete chord, side, actual disc representative and quotient class are preserved. No new target selection, bounded relative-scale assumption or uniqueness premise is introduced.

This result concerns the original designated native disc faces. It does not assert global Hausdorffness or uniqueness for arbitrary full-building equivalence classes. Within that scope, it matches the paper's disc-bubble argument: exact total area gives exhaustion, retained core overlap identifies the side and relative location, nonconstant limits give a positive affine change, and the original marked quotient identifies the face. No paper correction is indicated.

This is source-review evidence. It does not itself certify compiler acceptance, a complete fresh contribution, an exhaustive final recursive-axiom audit or action closure. Those checks and the separate analytic energy/area and scale-comparison reviews remain required.
