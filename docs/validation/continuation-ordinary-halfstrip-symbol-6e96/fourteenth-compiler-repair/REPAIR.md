# HALF14 authored repair candidate: actual ResidualCovariance elaboration

## Status and ownership

This is an **authored, uncompiled repair candidate**, not an independent review or compiler acceptance. It changes one logical owner, `JainFirst/Pairwise/NativeContinuationPreglueOrdinaryResidualCovariance.lean`, from exact production source `77f871aff890354c0b691696bc41299c0db4b0ba`. Root must independently review it before promotion and controller activation. No Lean, Lake, compiler, native Python, or native syntax checker was run while the workspace was offline.

The original failed run is `48710470354/1`, job `149732199772`, producer `93c932a0016d5f3558cd56054fd6bb53e2b53507`. I independently fetched the complete original incremental diagnostic blob `4d304ef7d7971ff2d91e2b6d50c61b758ace8a68`: **9,186 bytes / SHA256 `d236470de5d332ebf3b523cca7d2485b55615e0fbf4ab2998efe344c262c4a89`**. It is copied unchanged beside this candidate. The monitoring lane recovered it from the original indexed terminal job, whose full internal identity is 172,289 bytes / `441f05c46c8fca128e9f26ebde286017ac7bebb22b6b471ecdac37c1a317dd34`. The complete index and job are not exported here.

I independently bound the source tree/parent and original terminal run/job API. Step 14 failed; collection, readable upload, save, packaging and checkpoint upload succeeded. The original log explicitly says `OrdinaryAmbientJet` built in 26 seconds without a warning. That successful owner is untouched. The sole failed target in this diagnostic is `OrdinaryResidualCovariance`; no failed-run acceptance wrapper was invoked.

## Exact source identities

| Item | Bytes | SHA256 | Git identity |
|---|---:|---|---|
| Original ResidualCovariance | 19276 | `87d13a145ef3916663444f9434111e557ee9eda360283b0530e020fb02dd49d3` | blob `4d65dbb3ae658bd6d8094f5201c018c7041c7c0d` at `77f871aff890354c0b691696bc41299c0db4b0ba` |
| Authored candidate | 20000 | `e2f852bc00c7d1f4e5d4548d2c76b6a3c9d49708345919d0791ff442210234f1` | Research copy; production promotion remains separate |
| Original incremental | 9186 | `d236470de5d332ebf3b523cca7d2485b55615e0fbf4ab2998efe344c262c4a89` | blob `4d304ef7d7971ff2d91e2b6d50c61b758ace8a68` |

The candidate has 347 LF characters. Exactly **12 replacement groups at 18 positions** reproduce it from the original. The complete ordered replacement ledger reverses byte-for-byte to the original, including all comments, mathematical statements and unchanged proofs outside the specified edits. The unified diff and original source are preserved separately for independent inspection.

## 1. Observed blockers and concrete corrections

### Literal strip domain

The original errors at 103/108, 139/143 and 182/185 distinguish the locally resolved `closedStrip` from `Floer.closedStrip`. Six proof-local occurrences are now explicitly `Floer.closedStrip`. The shifted closed-strip proof also explicitly changes its input membership to `q.2 ∈ Icc (0 : ℝ) 1`, matching the already-built OffCentre proof. A direct `import all JainFirst.Floer.StripDomain` makes the actual defining abbreviations and strip-map definition available.

The pinned `StripDomain` defines the native closed strip as the set of real pairs whose second coordinate lies in `Icc 0 1`; the open strip uses `Ioo 0 1`. The longitudinal shift therefore leaves the second coordinate unchanged. No support, radius, interval, weight or public theorem statement is altered. In particular, every public `openStrip` hypothesis is byte-identical.

### Matrix feature norm instance

The log reports missing `NormedAddCommGroup (RoundGraphSpatialFeature E)` and its product with the fibre, with a cascade through the feature/reader smoothness proofs. The candidate opens `Matrix.Norms.Operator`, exactly as the already-built AmbientJet and OffCentre owners do. The full feature contains finite real matrices, and the actual production readout API uses that scope.

This supplies the intended matrix-feature instance during elaboration. It does not replace an original fibre norm, alter a mathematical estimate, or weaken a typeclass requirement. The old failed declaration was not a successfully elaborated alternative theorem; no claim of equality between two compiled telescopes is made.

### Physical inclusion, fibre derivative and the literal zero shift

At line 110 the original simplification leaves three concrete mismatches: the bundled smooth-inclusion coercion versus its underlying function, `fiberDerivative` versus `fderiv` composed with `inr`, and `z + (0,0)` versus `z`. The original diagnostic explicitly names the unexposed `SmoothEmbedding.ofIsSmoothEmbedding` and `sphereProductInclusion`.

The candidate adds direct import-all visibility for the three exact defining owners already directly imported by the built OffCentre owner:

- `JainFirst.Floer.V4.PairExistence.CompactFiberDerivative`;
- `JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm`;
- `TauCeti.Geometry.Manifold.SmoothEmbedding.Basic`.

The actual preglue vertical-readback simplification adds the literal typed equality `((0 : ℝ), (0 : ℝ)) = (0 : Point)`, proved by `rfl`, and `fiberDerivative`. Its existing frame cancellation and bundled-inclusion coercion lemma remain in place.

These are exact primary definitions: `fiberDerivative R p` is `(fderiv ℝ R p).comp (ContinuousLinearMap.inr ℝ Z V)`; the sphere-product inclusion is pointwise coercion; `SmoothEmbedding.coe_ofIsSmoothEmbedding` is the exact underlying-function equality. The successful OffCentre proof and the generic retained-centre readout theorem use the same frame/inclusion orientation.

No derivative or residual is assumed zero. No equality between entire nonlinear reader maps is added. The local recovered physical germ, original radii and actual full displacement jet remain unchanged.

### Warned private section instance and unused simp term

The original strict warning at 207 identifies only `[DecidableEq E]` as automatically included but unused in `pointJet_clm_apply`. A single scoped `omit [DecidableEq E] in` is placed immediately before that private theorem. Its explicit source header and proof remain unchanged except for removal of the separately reported unused `add_comm` from its simp list.

The helper is the ordinary continuous-linear-map product rule on the fixed real fibre. Its statement uses no graph, finite-set decision procedure or equality decision. The current call supplies differentiability proofs only. This deliberately removes an unused automatically included private premise; **it is not described as theorem-type-preserving**. No linter or warning-as-error option is disabled, and no omission is applied to an entire section.

The original unused `add_comm` warning at 213 is addressed only by deleting that argument. The other product-rule identities are unchanged.

### Typed real product projections

The original error at 247 cannot infer the expected `HasFDerivAt` input from `(hasFDerivAt_id z).snd`. The candidate supplies two explicit derivative witnesses:

```lean
have hFst : HasFDerivAt (fun q : Point ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
  hasFDerivAt_fst
have hSnd : HasFDerivAt (fun q : Point ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
  hasFDerivAt_snd
```

The existing affine full-jet test function and its derivative sum are unchanged; the two witnesses simply replace the ambiguous chained projection calls. The pinned Mathlib `FDeriv/Prod.lean` gives those exact real product-projection theorems. The resulting derivative still has the original independent first- and second-coordinate columns. No scalar is changed to a natural-number coordinate and no jet term is dropped.

## 2. Explicitly disclosed static propagation

The candidate contains four groups whose later locations are not claimed to have independently failed in the original log. They repeat the exact already-observed normalization requirements:

1. The reverse physical compatibility proof uses the same retained-centre readout theorem. Its existing simp list receives `fiberDerivative`, matching the observed notation mismatch in the first vertical readback.
2. The final covariance proof receives one local, literal `hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl`.
3. Its zero-shift physical-germ simplification uses that equality.
4. Its two zero-shift ambient `J` and `X` evaluation simplifications use the same equality.

The original compiler stopped earlier in that final proof at the projection-derivative error, so these later uses are a bounded source-level propagation, not additional observed diagnostics. They normalize the identical `SpatialStripTube.ambientShift` expression at shift zero. They leave the entire physical germ, full nonlinear residual, `J`, `X`, source shift, displacement and derivative values intact.

## 3. Preserved mathematical contract and audit scope

The exact source-header comparison covers all eight declarations:

- two public reader-correction definitions;
- five public theorems;
- one private product-rule helper.

All eight explicit headers are byte-identical. Both public definition commands, including their complete bodies, are byte-identical. The private helper's unused section premise is intentionally omitted as described above; all other binders and assumptions are retained.

The final residual-aware covariance still has the original `P.hamiltonian = (mixedStageRoundData axes).hamiltonian` hypothesis, actual continuation plateau, local physical germ equality, original recovered coordinate and its full derivative, actual ordinary and preglue readout fields, and both reader-residual correction terms with their original signs. It neither substitutes a zero residual nor assumes the desired covariance. The full first jet remains three independent fibre components.

The original ordinary chart `C`, framed preglue `W`, fixed coefficients `A`, physical map, branes, input/output, weight `δ`, shift, state and original tube balls are unchanged. There is no new Fredholm, inverse, readout, desired-estimate, zero-Hamiltonian or zero-state premise.

The existing exhaustive audit, parser, contribution manifest and all eleven other roots are untouched by this research candidate. A future real strict run must freshly recompile the twelve roots and audit the actual private telescope/generated declarations. It must not infer acceptance from this static source comparison.

All options are unchanged:

```
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
```

## 4. Exact checks actually performed

The available JavaScript environment performed UTF-8 byte/SHA256 checks, full public source fetches, all ordered replacement occurrence checks, complete forward/reverse equality, and exact explicit declaration-header/body/option comparisons. The source and diagnostic were read completely. The relevant pinned production and dependency definitions were inspected directly.

No native parser, native shell check, Python AST check or Lean elaboration occurred while the workspace was offline. The outcome is a concrete reviewable candidate, with compiler behavior still pending. This report is authored provenance; it must not be relabelled an independent review.

The source baseline remains `77f871`. A subsequent controller can keep the existing reviewed HALF8 donor and all authentication/restore/fresh gates. The newly built AmbientJet's 26 seconds alone does not require a donor change. No controller or validation branch is activated by this checkpoint.

## 5. Exact inspected primary sources

All project rows use the immutable original proof baseline; dependency rows use the revisions from its exact `lake-manifest.json`. Directly added import-all modules were already direct imports of the successfully built OffCentre source, so this proposal does not introduce an unrelated dependency.

| Primary file | Revision | Bytes | SHA256 | Git blob |
|---|---|---:|---|---|
| `JainFirst/Pairwise/NativeContinuationPreglueOrdinaryOffCentreReadout.lean` | `77f871aff890354c0b691696bc41299c0db4b0ba` | 23421 | `d2c8f0c974f39092add6d57a0a09cb563744d4cc38c18225ba6634f02d014c49` | `0cf421fc93e1ccffc5b80256beffcfaadaa46a54` |
| `JainFirst/Pairwise/NativeContinuationPreglueOrdinaryAmbientJet.lean` | `77f871aff890354c0b691696bc41299c0db4b0ba` | 11364 | `9b1f95fa9c716bbf212db3f6a4f5e4b6f8f47f40d825d838fe7f19e1d39cd8a9` | `2286b927447d19455465f6492538a602d038e254` |
| `JainFirst/Floer/V4/PairExistence/SpatialTubeAmbientPairJet.lean` | `77f871aff890354c0b691696bc41299c0db4b0ba` | 11788 | `b6e60d610426ebe7ffc6f982475ad42aae7d3863c2d92b160b7948f73225b7fd` | `0dd337136e037bb0bae426d15124466a82bcb4c9` |
| `JainFirst/Analysis/RegionalReadoutJets.lean` | `77f871aff890354c0b691696bc41299c0db4b0ba` | 14909 | `a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d` | `bb6f6f06a9360c78a9463a12ff5582ef9e4790c3` |
| `JainFirst/Floer/V4/PairExistence/CompactFiberDerivative.lean` | `77f871aff890354c0b691696bc41299c0db4b0ba` | 6001 | `09e11a45ae413acee780d969f027db5c453f8df8c6baac5bd8a7e30f4de0b31b` | `6d8ea24eef4b77515581e48c875278e8e5e57630` |
| `JainFirst/Floer/StripDomain.lean` | `77f871aff890354c0b691696bc41299c0db4b0ba` | 2554 | `838141116f23eb85b7ba97d6c3c346008fd9a7091818b65c5b822a1e88d22b93` | `62cb92abf9466078052440dff701bfe872ce5452` |
| `JainFirst/Floer/V4/PairExistence/StationarySphereFrameNorm.lean` | `77f871aff890354c0b691696bc41299c0db4b0ba` | 8523 | `663b0bf75e744e1436ff42b7b5723ef43aad2221ac8e4c9dcf72cd1b7b8b0206` | `f7c4b318e054dc4cd0a3168997eaa771293c0678` |
| `TauCeti/Geometry/Manifold/SmoothEmbedding/Basic.lean` | `aa3cfad1274c06cff25f2b58848498b3c3f68d0f` | 15090 | `455b144fc75bdb91f438b4bf890959132b854472f78b144f4c55e66d911e8727` | `04571d35cba8bc9f993177653ebe555aba0345e6` |
| `Mathlib/Analysis/Calculus/FDeriv/Prod.lean` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` | 26720 | `e7ecc434dce627691c5d2d757d9719cef9b784407e0559382c56d1ccf3d24375` | `ca6c9ca11a73874b92fc7b30708b6af1fafb3c61` |
| `JainFirst/Unconditional/ContinuationPreglueResidual/Norm.lean` | `77f871aff890354c0b691696bc41299c0db4b0ba` | 9823 | `c150b05b269ea0fcccf8d400fa6cfe314691117cf6c85fdbc59a5f00ee4843e9` | `bafc1b632c7de62f26a31bbc4e31422b508d63e8` |

## 6. Reproducible bounded delta

`exact-edits.json` contains every literal old/new replacement, expected occurrence count, and observed-versus-static classification. Applying the 12 groups in order yields the exact 20,000-byte candidate. Reversing them in reverse order reproduces every original 19,276-byte source byte. `source.diff` is a line-oriented view of the same change, and `SOURCE-CHECKS.json` records the header/body/option comparisons.

The original failed incremental text is retained unchanged for review. No original archive, full job, inherited inventory, full index or verifier output is copied into this research package.
