# Independent source review: fifth half-strip compiler repair

## Decision and exact source

**PASS for the bounded source and inspected API repair at `ff308621b4923f963bbd1be81687f78144fae7ff`.** I read the complete 385-line repaired owner, its parent, the complete original indexed diagnostics, the repair note, and the relevant primary definitions and theorem signatures. The three edit groups preserve the intended estimates and actual frame identities. I found no concrete mathematical or inspected API blocker.

This is a source-only review. No successful compilation, fresh audit, receipt acceptance, or completion of the continuation sliced-inverse construction is asserted.

The reviewed commit has tree `2b7e32378e3696f366bb281bfb8afbdcc362c302` and sole parent `c9e91740ee7d8ba7255d7e2e293b13a9de96ba6c`, with parent tree `b4f19eb1cad2be445a5585d13c7c2421ecce0b76`. The source is [NativeContinuationPreglueOrdinaryOffCentreReadout.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/ff308621b4923f963bbd1be81687f78144fae7ff/JainFirst/Pairwise/NativeContinuationPreglueOrdinaryOffCentreReadout.lean). The authorial record is [fifth-compiler-repair.json](https://github.com/gexahedron/unit-vector-flows-lean/blob/ff308621b4923f963bbd1be81687f78144fae7ff/docs/validation/continuation-ordinary-halfstrip-symbol-6e96/source-promotion/fifth-compiler-repair.json).

| Object | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| Parent owner | 21,496 | `a434cd20c10a9111ce807feec2bf2a7c811437b2323a72bd8af01ef9a26b1ebe` | `acc8067b53308e22737cd127abe5e9997f412837` |
| Repaired owner | 22,575 | `a3aae641e9d369f4c94a9ad95da21604daede1e35726bab173c58df081fa8396` | `74517bf611dae585c18cc39a5798556be1e8d23e` |
| Repair note | 4,165 | `dfa46084b1c90865477c4ae90d637d5df8ed5745a4ed032e5b4209f38942ddd1` | `12f76555d3d34ea7f8909e7f4ad1557a542d2352` |
| Unchanged half-strip audit | 27,955 | `01b5a9df32c2ec3d20db47afc2a19fa12124c1511523e4ba0bf8a320cdc65f30` | `b545219d31e5c762db7fe0366ac7d40bb09a600f` |

A complete Git-tree comparison visited seven changed tree pairs and independently reconstructed each complete tree object. Exactly two leaf paths changed: this owner was modified, and the diagnostic note was added. The other eleven selected roots, all controls, audit, parser, manifest, workflow files, and budgets are unchanged by this commit. This scope check does not rely on a truncated repository comparison.

## Original compiler evidence

I independently fetched the complete decoded original job for run `48677937545`, attempt `1`, job `149620811233`. The original readable index binds the push producer and workflow to `debdf82f314eda84a49b9f4a0521d1a100caf8db` and the failed source to the exact parent owner.

| Original record | Bytes | SHA-256 |
| --- | ---: | --- |
| Complete timestamped job log | 183,533 | `1335f582d3ec89ada7c400f427ecbcffcff55b022d5165fccb6c4994971ce5de` |
| Recovered original incremental log | 17,466 | `eb480574f33821bde5f612ee563c73cf64186c2779820b09fae18e6870046ebc` |
| Recovered printed readable index | 4,480 | `19021800827868a3222c48bcd35ef71a9b00fa933e96ae3d7e8cf5698637bddc` |

The incremental text was recovered by removing only the Actions timestamp prefixes and retaining the original newlines. Its complete size and SHA-256 match the original printed index. The record begins with `SpatialTubeAmbientPairJet` successfully built in 6.0 seconds, then reports only the off-centre owner as failed. There are six error headers and no owned warning header in this increment:

| Old source site | Actual diagnostic |
| --- | --- |
| 232 | Composition smoothness does not infer the outer coefficient map needed for `M` |
| 234 | The corresponding inference mismatch for `N` |
| 244 | Rewriting a derivative of `M - M₀` does not match the literal `fun q ↦ M q - M₀ q` derivative |
| 307 | The ordinary vertical identity uses `sphereProductInclusion`, while the goal uses the coerced smooth-embedding wrapper |
| 311 | A physical-point rewrite leaves a tangent-frame application ill-typed under the stated transparency level |
| 330 | The reverse ordinary-reader identity has the same inclusion-function wrapper mismatch |

The repair of the second, reverse subtraction rewrite is a bounded static propagation of the exact same literal-expression issue. The failed proof stopped at the first subtraction rewrite; I do not claim a separate observed compiler error at the second one.

The original run failed the incremental build. It supplies no fresh acceptance for this source or any unbuilt descendant. No failed-run acceptance wrapper was invoked in this review. The offline review does not claim a native ZIP extraction, cache restore, or binary replay.

## Mechanical delta and unchanged public contract

I independently separated the changes into the same three logical proof blocks, applied each old-to-new block exactly once, and recovered every repaired byte. Applying their inverse recovers every original byte:

| Proof block | Original block bytes | Repaired block bytes |
| --- | ---: | ---: |
| Typed outer maps and literal smooth compositions | 268 | 556 |
| Pointwise-subtraction derivative rewrites | 254 | 210 |
| Actual-frame proof using fixed model spaces | 2,833 | 3,668 |

All bytes outside these blocks agree. In particular, the complete import/option/ambient-variable prefix, both reader definitions, all five complete public source headers, and the final inverse theorem with its whole proof are unchanged.

The five public heads consist of **two definitions and three theorems**, not five theorems:

| Kind | Public name in `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft` |
| --- | --- |
| Definition | `ordinaryOffCentreToPreglueReadout` |
| Definition | `preglueToOrdinaryOffCentreReadout` |
| Theorem | `exists_regional_preglue_ordinary_offCentre_readout_bounds` |
| Theorem | `ordinaryOffCentreReadout_eq_frames` |
| Theorem | `ordinaryOffCentreReadout_inverse` |

The two definition bodies are byte-identical, including the retained actual finite derivative and Gram-reader expressions and the literal shift. There are no new global declarations, private helpers, structures, instances, or axioms. The owner's two existing local instance commands are unchanged. These are source-written facts, not generated-declaration counts.

The repair adds no new mathematical premise. It retains the same `G`, `φ`, `axes`, original strip `u`, `A`, `C`, `W`, centre, `δ`, shift, displacement `ξ`, original tube radius, and physical-point equality. It changes no compiler option and disables no linter.

## Analytic proof: explicit composition and full derivative differences

The local compact-domain argument is unchanged. It constructs the same `Φ₀` and `Φ₁` on the same open product domain and evaluates them at the same pair `(a z, ξ z)`. The new `hΦ₀At` and `hΦ₁At` declarations explicitly state the outer map and evaluation point before applying composition.

The subsequent `change` identifies `M` and `N` with the literal functions
`fun q ↦ Φ₀ (a q, ξ q)` and
`fun q ↦ Φ₁ (a q, ξ q)`.
These are exactly their unchanged reader definitions. The proof composes the original outer smoothness with the original `ha.prodMk hξ`. It does not assume an additional derivative, neighbourhood, or global physical equality.

The compact-domain membership still follows from the original feature membership, the original coefficient domain, and the same pointwise displacement bound inside the auxiliary radius. The constants `r > 0` and `B > 0` still precede every actual preglue member, source shift, displacement field, and evaluation point in the public theorem. The actual tube radius is not replaced by the auxiliary estimation radius.

At pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the exact public theorem `fderiv_fun_sub` concludes

```lean
fderiv 𝕜 (fun y => f y - g y) x = fderiv 𝕜 f x - fderiv 𝕜 g x
```

from the two original differentiability hypotheses. This matches the literal expression in the failed `hDiff₀` and its reverse counterpart. The older `HasFDerivAt.sub` result is written with function subtraction `f - g`, which is the exact failed matching pattern in the original log.

Both replacements retain every first-jet term. The estimates still bound the sum of the value difference and the operator norm of the full derivative difference, by the same constant times
`‖ξ z‖ + ‖fderiv ℝ ξ z‖`.
The original absolute bounds, centre bounds, triangle inequalities, and quantifier order are unchanged. No derivative term is discarded and no state derivative is assumed zero.

## Geometric proof: equal points in a fixed model space

The problematic old proof rewrote the physical point inside a dependent tangent-space application. The original diagnostic explicitly reports a frame with domain
`TangentSpace Iₛ (C.tube.tube (...))`
where the rewritten application expected the domain at
`stripMap centre z`.

The repaired proof gives the already retained frames explicit fixed-model types:

```text
FO : Fibre ≃L[ℝ] Fibre = the original C.tube.tube_frame at (z + (shift,0), ξ z),
FP : Fibre ≃L[ℝ] Fibre = the original W.tube.frame at state zero and z.
```

The mathematical frame maps are unchanged. These are local definitions of the exact original objects, with their original ball-membership proof `hx`. They are not reselected frames and do not assert constancy, closeness to the identity, or a new coordinate recovery.

The derivative of the same inclusion is written as a fixed-model map

```lean
DIncl : Pt → Fibre →L[ℝ] Ambient
```

with value `mfderiv Iₛ 𝓘(ℝ, Ambient) incl p`. Applying `congrArg DIncl` to the original `hPoint` gives equality of two continuous linear maps with the same fixed domain and codomain. Applying that equality to `FO.symm v` or `FP.symm v` therefore transports the derivative value without rewriting the domain of either retained frame.

This is the same fixed-model derivative-map technique present in production `compactWeightedTrace_ambientTangent`. It uses the given equality of physical points; it does not infer equality of tangent presentations from support equality.

### The actual inclusion function

The local `hInclFun` is proved, not added as a hypothesis. Its exact proof matches the production sphere-product-frame construction:

```lean
rw [cobordismFixedBoundary_sphereProductInclusion,
  SmoothEmbedding.coe_ofIsSmoothEmbedding]
```

It identifies the same smooth embedding's underlying function with the original `sphereProductInclusion D`. This addresses the two actual wrapper mismatches without replacing the inclusion or requiring its opaque body to reduce automatically inside an unrelated simplification.

### Forward frame identity

The original ordinary vertical theorem gives the derivative of the actual ordinary finite map as `DIncl` at the actual displaced ordinary point, applied to `FO.symm v`.

The unchanged production centre-frame theorem gives the preglue derivative at its original centre, applied to `FP (FO.symm v)`, as the same inclusion derivative at `stripMap centre z` applied to `FO.symm v`.

The new `hPointD` identifies those two inclusion-derivative maps at the original equal physical points. Their transitive combination `hRead` is therefore an equality between the two actual ambient derivative values. The final Gram left-inverse application uses the same retained injectivity certificate and the same vector `FP (FO.symm v)`. Its explicit `fiberDerivative` and `Floer.stripMap` normalization is retained from the independently reviewed preceding repair.

This establishes the original forward frame composition `FP ∘ FO⁻¹`. There is no newly assumed inverse, coefficient estimate, physical equation, or off-centre injectivity premise.

### Reverse frame identity

The production preglue centre identity first reads its derivative of `v` as `DIncl` at the preglue centre applied to `FP.symm v`. The symmetric `hPointD` equality moves that derivative map to the original displaced ordinary point while the vector remains in the fixed model fibre.

The original ordinary-reader theorem then returns `FO (FP.symm v)`, using the same actual coefficient-domain membership derived before the proof. The reverse composition is consequently `FO ∘ FP⁻¹`, exactly the unchanged public conclusion.

The subsequent two inverse identities remain the unchanged algebraic consequences of these actual frame compositions. The proof does not infer inverse identities for unrelated Gram maps away from the retained physical-coincidence premise.

## Primary source pins and argument order

The four provenance-listed primary files were independently fetched in full at their exact stated revisions and matched their byte counts and SHA-256 values. I additionally fetched the actual ordinary vertical/readout theorem owner and the coefficient-domain caller at the repaired commit.

| Primary owner | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| Mathlib `Analysis/Calculus/FDeriv/Add.lean` at `fc4f59e5…` | 36,536 | `86be6346861130e39c34d477b5936ee8198bdb4eeb1796633d5dc6a938bf0efd` | `214c5e9bcb7bcdb6e137e9871b0ad2deb28e6dda` |
| `JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrame.lean` | 14,464 | `391fe128bebdb60b1cf5f981c21678242415bbc147c7bc2e66c6f9c7bd5f2473` | `2455c600f1bbcb225310c2a25dd43b69cf689eaf` |
| `JainFirst/Pairwise/CobordismFixedBoundaryOriginalSideTangents.lean` | 6,959 | `29d776c798ffded536db651daecf1a2330fb3cd8638202a3d6954c39864a6601` | `d009a4d446dc63393b93cb25658a688db277fb77` |
| `JainFirst/Unconditional/ContinuationPreglueResidual/Norm.lean` | 9,823 | `c150b05b269ea0fcccf8d400fa6cfe314691117cf6c85fdbc59a5f00ee4843e9` | `bafc1b632c7de62f26a31bbc4e31422b508d63e8` |
| `JainFirst/Pairwise/MixedStageCompatibleCoreSpatialCoefficientIdentification.lean` | 11,400 | `82d8f68b6d8e276ae7038e7e1371282c0fa24cdf41ae065294a767eb1bc40212` | `d2f779b0c3a253178660d537db0c322215d76c4a` |
| `JainFirst/Unconditional/StageGluing/RightInverse/Retained/Comparison/Coefficients.lean` | 12,834 | `cabdd2bfadbd7b5726e7120be88884fc33ce4e4382ffd9c065f5fa77704f1921` | `cc0ca1fc6a9025c947097ba2e9a596d37ec9507d` |

The project files listed from the parent are unchanged at the new commit by the complete two-path tree comparison. The Mathlib file is pinned by the unchanged repository manifest. The [literal subtraction API](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Add.lean) is a primary source, not a guessed convenience lemma.

The ordinary vertical theorem takes the original graph data, core, retained frame, retained tube, exact compact-tube equation, actual shifted point, actual displacement, original-radius membership, and vector. The ordinary readout theorem additionally takes the actual coefficient-domain membership before the tangent vector. The repaired calls preserve this order and these exact data.

The fixed-model derivative argument is limited to the actual sphere-product model already present in the source. This review does not generalize the result to arbitrary tangent presentations or change the original mathematical API.

## Unchanged audit and validation boundary

The unchanged half-strip audit explicitly requires both reader definitions, all three public theorems of this owner, and the complete stored bodies of both definitions. The repaired source therefore cannot silently replace the readers while satisfying only a theorem-name check. Their bodies were also independently compared here and are byte-identical.

The broader unchanged source-design inventory remains eleven implementation owners, forty-five public heads, twelve public body contracts, and five explicit private helpers, with actual-origin enumeration covering generated declarations and instances. These are inventory requirements, not claims about counts emitted by a successful run of this candidate. The parser, manifest, twelve-root fresh requirement, body/closedness/safety checks, and permitted standard axioms remain unchanged.

The native workspace was unavailable. I performed immutable Git reads, pure JavaScript byte/hash/tree checks, exact old/new reconstruction, and independent mathematical/API inspection. I did not run Lean, Lake, a native AST checker, an archive restoration, or a receipt-verification wrapper for this candidate. No production file or controller was changed by the reviewer.

The original dependency build success is recorded only as progress from the failed run. The revised owner and all twelve selected roots still require successful warnings-as-failures compilation, fresh replay, complete actual declaration/body audit, original receipt/source/control checks, and independent actual-contract review. The full `continuation-maps--breaking-sliced-inverse` action remains Open.
