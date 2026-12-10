# Independent review of the actual central cutoff maps

**Result: PASS for the mathematical construction and the inspected source/API interfaces. This is an uncompiled research candidate, with uncompiled geometric ancestors. No kernel, fresh-audit or production acceptance is claimed.**

## Exact reviewed source

Reviewed [0df275282b94d1b182f327c14d42733991852a4f](https://github.com/gexahedron/unit-vector-flows-lean/commit/0df275282b94d1b182f327c14d42733991852a4f), path `docs/research/continuation-readout-retention-6e96/central-cutoff-maps-candidate/JainFirst/Pairwise/NativeContinuationPreglueCentralCutoffMaps.lean`.

The exact source is 22,829 UTF-8 bytes and 409 LF-terminated lines, SHA256 `daf45f982dbccb24fb0bab79e09c2855c5e7b30c5354721d71f8379d74e97c0d`, Git blob `e9fa75437f7ff6c8762aa6a6fec7b3d0223d9cff`. I read the complete file: both signed public theorem statements and proofs, the private cutoff assembly helper, and the local instance and parameter declarations.

The inspected research dependencies were rehashed against their immutable source records:

| Dependency | SHA256 |
| --- | --- |
| NativeContinuationPreglueReadoutUniformJets | `5d3c8fea5d4273395d4b458f1d08c7355aec767d0fa6b9cd0b9a54cd5f31e8f4` |
| NativeContinuationPreglueReadoutRegionalFrame | `b316d186d09fd2300d19b5405200b237ebd94553d68e15296b72b7397530da0f` |
| NativeContinuationPreglueReadoutActualCollars | `54d92be1f13c091c6e180fd1696fda37fa0c07dc651428738af18a44398f68d2` |
| ExactCentralCutoffs | `4055ba21906d211a76436ddf7995ace957fb74a784f4972c0d08a4f90cf7e83c` |

The first three are the frozen research sources present at `5397b06f880bf3dc543aca661955502e5706d69f`; the cutoff source is at `b80a6578a4986a109c76c0869688c60faa1c0a99`. The production interfaces were read at `823065e09d10b0251c770b0f399ce9424fd15f50`: `ContinuationBreakingFrames/Interfaces.lean` (blob `211f77a8006aa61664a9e69bfe470d4b260bb789`) and `StripFibreCutoffUniform.lean` (blob `c0670f16001df4b8c496e50ee8a5c37081d04a57`), together with the already reviewed `FibrePartition.lean` source-map APIs.

## Same chart, state, parameter and frame family

Each signed theorem explicitly binds the original retained chart C and then its original dependent state x. The premises retain x in C's core, the literal equality `C.tube.map x = w.map`, and full end jets of that same continuation solution w at the original weight delta. They also retain the original negative or positive breaking-frame family T, its fixed coefficient data, its actual preglue certificate and both named brane families.

The negative chart runs from the original input to the middle chord, while T's preglue runs from that input to the ordinary component's outer chord. The positive endpoints are the reflected arrangement. I checked the named input/output arguments in the uniform bound call against these exact production frame-family types. The uniform readout theorem permits the component and preglue endpoints to differ; it keeps their own original types rather than identifying the complete maps.

There is no choice of a new chart, coordinate recovery, state, parameter, weight, radius or frame. The hypothesis `ChartReadoutGeometry` must already be attached to this same C. The result does not enrich an arbitrary previously selected weak chart after the fact.

## Uniform bounds precede the neck

The call to `exists_uniform_preglue_component_bounds_atNativeSolution` first derives Braw from the fixed preglue coefficient readout and this exact component C/x. Its physical-map derivative input comes from the end jets of w via the stated map equality. Its conclusion is uniform over every admissible framed centre W and every source shift. No frame or coordinate derivative bound is added as a premise.

The proof then chooses B = 2 Braw + 1 before introducing R, its scalar condition R >= 64, or the original admissibility proof `T.start <= R`. Hence one strictly positive B works for all those actual T.frames. The theorem is stronger than an eventual-neck statement in this respect: the sole added numerical restriction is R >= 64.

The finite fields are evaluated at shift zero. The original chart geometry retains delta; the constructed completed source maps are explicitly instantiated at weight zero. There is no translation of a weighted completed source and no implicit isometry assertion.

## Full support lies in the actual central equality region

For negative breaking the open geometric patch is s > -R/2 + 1; for positive breaking it is s < R/2 - 1. The inspected scalar theorems place the entire closed support of the central guard and the entire closed support of the complementary weight in those respective open sets when R >= 64. This is a support inclusion in the whole coordinate plane, not merely an interior-strip inclusion.

Smoothness of the finite fields is used only on the intersection of that patch with the closed strip. The production cutoff constructor uses the full support inclusion to extend the multiplied fields smoothly by zero outside the patch. Thus the source geometry is not required at points outside the strip or outside the patch.

On the patch, the original T.preglue_at central clause and the original map equality identify the actual preglue centre with the represented continuation component. The finite readout expressions therefore equal the actual opposite frame changes at C/x and T.frames/zero. The inverse equation used by the cutoff construction is the corresponding second component of the already inspected two-sided frame identity. It is asserted only where that physical equality has been established.

## Both trace directions and complete first jets

At each of the two boundary lines, the component and preglue have the same retained named brane, not merely equal brane supports. The RegionalFrame proofs combine C's actual lower/upper tangent certificate at x with the actual framed section's certificate at zero, rewriting the physical point using the central equality. This establishes both forward and reverse plane maps on the patch. The reverse direction also uses the genuine frame inverse.

This central argument does not need the ordinary-side inverse-coordinate recovery or a new reverse-trace certificate. It relies on the already retained tangent certificates for the identical named branes. No claim is made that equality of unrelated brane supports would suffice.

The private assembly helper applies the production `exists_stripFibreMap_cutoff_uniform` separately to the guard times the forward frame and to the complementary weight times the reverse frame. It supplies all required closed-strip smoothness, both trace-plane maps, bounded values and full first derivatives. Its completed maps are genuine `StripFibreMap` values, with the full three-slot source action supplied by the existing implementation.

For k = 64 D/R, where D is the existing scalar cutoff derivative bound, the multiplied fields have value norm at most B and derivative norm at most B + k B. The complementary cutoff has the sharper 16 D/R derivative estimate, which is correctly enlarged to k. Since R >= 64, k <= D. The full source norm is consequently at most B(2 + D), and each target norm is at most B. Frame derivatives remain in these estimates; they are not treated as constant or discarded.

## Exact complementary partition term and scope

On the whole closed strip, forward-after-reverse multiplication equals the complementary scalar weight times the identity. Where that weight is nonzero, its support places the point in the actual central patch, and the proof uses the actual frame inverse plus guard-times-weight equals weight. Where the weight is zero, linearity gives the same equality directly, without an off-patch geometric assertion.

I found no additional concrete mathematical or direct API mismatch in this candidate. Its imports include the needed direct import-all for the private closed-strip neighborhood helper, and the inspected source-map and cutoff interfaces have the required argument order and scope.

This does not certify the frozen dependency tree as compilable. The geometric research ancestors remain uncompiled and retain earlier bare strip-domain spellings and section-parameter patterns that must be addressed through the separately reviewed compiler repairs. The present candidate consistently spells the Floer domains and binds C/x locally; no ancestor was changed by this review.

The result supplies actual central completed cutoff maps, their uniform norms and their complementary partition term. It does not prove coefficient covariance, a global right inverse, a phase or index statement, or the full breaking sliced inverse. Those remain separate integration and validation obligations. The full action remains Open.
