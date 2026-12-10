# Non-author source review of the owned generic phase import cut

Date: 2026-12-09  
Reviewer: independent non-author `/root/final_contract_review`  
Action: `continuation-maps--breaking-phase-slice`  
Repository: `gexahedron/unit-vector-flows-lean`

## Verdict and scope

**Bounded source-level GO** for the five exact source blobs carried by helper `099d799d8246758359785bfa50780d03ade3494e`, tree `b671b5d677be603f8858836ec14336bc2ecf04b3`. I found no mathematical or original-contract mismatch, weakened hypothesis/conclusion, replacement functional or retained family, shrunken radius/region, or new finite-dimensional Sobolev premise.

The PhysicalPullback change is a substantive replacement proof and was reviewed as such. It is not being treated as an import-only edit. The proof preserves the original statement and derives the physical inverse and integral equality directly from the same full-region assumptions.

The helper is a carrier for five selected blobs; its sole parent is `24a7ca091deea5d53db90778aaaf3db643fa7ea2`. This review is not approval to merge the helper's entire historical tree. The mathematical baseline is `c0d11667c07b310c17fec24e0b65c2e0e3784730`. I independently confirmed that all five original files remain byte-identical at current primary `b4e5d375f9e1a0e29ab1d447fd0281ddbcfdba81`.

I read all five actual proposed sources and the corresponding actual upstream definitions/proofs. Their fetched helper bytes match the local source files exactly. The local .diff snapshots have minor stale formatting/name qualification; the exact .lean blobs below, not those snapshots, define the reviewed candidate.

I ran no compiler, build, dry-run, or source-mutating command. I authored none of the implementation, upstream proof, or audit source. Only this additive report is published on my private review branch. Fresh elaboration, actual public types, updated complete audit inventories, recursive origins/Std3 evidence, and artifact validation remain pending.

## Exact source pins

| Owned module | Baseline blob | Proposed blob |
|---|---|---|
| ComponentTest | `c03b8395e98c0a918d4f4309407523b9de554a67` | `e2517199b9e10a8ad08f5a7896252c96bef1fb63` |
| DualContinuity | `6ba2f6d0e9575f2d558e1822bb000e88491d4b8c` | `678a040965cf84b1b6fc93ea8604eade0cbdc1ff` |
| LinearSlice | `8f32cb2084585e05cab456215cc3cb4dce87d511` | `ef85aa1448a4db5f1cc494fcb1b547ae9b9e25cf` |
| PhysicalPullback | `86d33391d10f56cd28ec0b9ea764307921000b10` | `64e54bf01365b5d12a6e5c13cea10f73e62a03ad` |
| ReferenceComponentTest | `83c0e826ddfabefd47c401c492c49d4fc3b4672f` | `03ed59a0f6246f78a86d16fcf0953daeb5bd37ad` |

The actual helper commit changes exactly these five paths and no upstream file, configuration, gate, model, audit, or functional definition.

| Proposed module | SHA-256 of local bytes, matched exactly to fetched helper bytes |
|---|---|
| ComponentTest | `44c4f8c1049009d36251c0111e857a27bc68a9d23f8af98529ba77b3bfefdb11` |
| DualContinuity | `62bc357b43d7e26e23769d31f4204fbb33c413f759a040a3d866e0dd1bc8abed` |
| LinearSlice | `7815e8e198563cc8374c10ba1c75e21fb6f1597b3ab0fffc0d0315adf4da49e9` |
| PhysicalPullback | `c2c2305e29e4d64aa8ec8b6325288f5fcca56b4f78d5bb458e4eff3d95fd3120` |
| ReferenceComponentTest | `c01c1c9b9229e3485b3f6964a64b50847f46be947ffd47c3c64378ab53074015` |

## Original API identity

I read the original ordinary modules:

- `NativeOrdinaryPhysicalPhaseSlicesAmbient`, blob `2f532606addaa8cf41e0943ec513b00cd644c162`.
- `NativeOrdinaryPhysicalPhaseSlicesTest`, blob `a9ca2005ffc8f799b88aeb1226d657be0864b085`.
- `NativeOrdinaryPhysicalPhaseSlicesPhysical`, blob `683a1beb945028dcd6207d2637a211da8529178e`.

I also read the actual generic modules used by the proposed imports:

- `NativeTrinePhysicalPhaseSlicesAmbient`, blob `325015cf9a722d6344773cb9de5cf3cc2f462c30`.
- `NativeTrinePhysicalPhaseSlicesIndependence`, blob `2ee404f6a1946271d5298ccaee8199f9573fcc39`.
- `NativeTrinePhysicalPhaseSlicesPhysical`, blob `b6d8e93ccbb2e983a3d3f9f8ffb663de57d804cb`.

All three generic modules have identical blobs at the c0 baseline and current b4e primary.

The original ordinary definition is literally:

```lean
def literalPhaseFunctional (K : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (shift : ℝ) (Θ : E ≃ₗᵢ[ℝ] E) : StripW1p δ planes 4 →L[ℝ] ℝ :=
  K.sourceFunctional hδ shift Θ.symm.toContinuousLinearEquiv
```

The generic sourceFunctional is itself the original ambientFunctional composed with the subtype continuous linear map of `StripW1p δ planes 4`. Its target source is the same weighted trace completion with the same planes. The change does not add a competing definition of either functional.

## DualContinuity and LinearSlice

Both files replace their public ordinary ambient import with the generic independence module. LinearSlice retains its existing `import all` for the upstream private separation theorem.

The only theorem-statement changes expand the literal definition above. I compared the complete affected blocks after this single definitional substitution and whitespace normalization: the DualContinuity corollary and all three LinearSlice literal-twist corollaries match. Their hypotheses, remaining conclusions, and proof bodies are unchanged.

The dual corollary still uses the supplied G, its exact neighborhood and sourceEquiv, the same δ and planes, the same shift, and the same inverse twist. It proves continuity of the resulting continuous linear maps in the fixed original source dual. No replacement gauge, family selection, operator-norm continuity of primal translation, or extra native/phase hypothesis is introduced.

The separation, nonzero, surjectivity, scalar right-inverse, and closed codimension-one proofs are unchanged. The upstream separation theorem constructs an actual compact interior state in the original StripW1p source, with zero traces on both supplied planes. The quotient finrank statement concerns the kernel quotient of that infinite-dimensional source; no finite-dimensional source assumption is added. The scalar right inverse remains unrelated to a Floer inverse or a uniform neck estimate.

## ComponentTest and ReferenceComponentTest

The new owned theorem is:

`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_normalized_componentPhaseTest`.

Its complete statement and proof, from the theorem command through its last proof line, are byte-identical to the original ordinary theorem: 1,819 characters after trimming the surrounding blank lines. Only its namespace/placement and documentation differ. Its three explicit package imports exactly match the original theorem module's package imports: HahnBanach, finite-dimensional bump construction on the two-dimensional Point domain, and TauCeti cutoff support.

The theorem uses the actual upstream InteriorPhaseTest structure: smooth scalar cutoff, compact support, support inside openStrip, and a continuous linear covector on E. It does not create a replacement test type or alter physical data.

The proof chooses a continuous dual covector detecting the actual nonzero f(z), takes a compact smooth nonnegative bump inside the region where that reading is positive, proves the integral strictly positive, and rescales the covector by its reciprocal. Its assumptions remain only a real normed vector space E, an open interior U, smoothness of the supplied f on U, and a point where f is nonzero. No finite-dimensional E or Sobolev-space assumption appears.

The existing physical-component theorem merely calls this owned generic theorem. The reference-component theorem makes the same call change after deriving smoothness and nonvanishing from the original tube frame and longitudinal derivative. All its statements, physical covector definitions, compact support, intrinsic cotangent smoothness, normalization, signs, and window/neck choices remain unchanged.

## PhysicalPullback: substantive proof review

The full statement of `physicalPhase_pullback_of_reference_tube` is byte-identical to the original. Its surrounding geometric assumptions remain the same: the original S and T, fixed chart C, exact source equality with `openStrip × ball 0 S.radius`, actual augmentedTube graph, supplied isometry e, radius equality, whole-ball plateau identity, literal `x : StripW1p δ planes 4`, and `hx : x ∈ T.region`.

The direct proof preserves every relevant quantifier:

1. For each support point w, take the actual displaced value `u = T.fullBoundedValue x (w - (a, 0))`. The original `T.value_ball hx` proves that u lies in the original full T-radius ball. There is no smaller source ball, near-zero restriction, or additional state assumption.
2. Set the reference coordinate to e(u). The supplied isometry and the original radius equality put it in the full S-radius ball. Since the longitudinal shift leaves the second coordinate unchanged, the support's original interior condition gives chart-source membership at `w - (a₀, 0)`.
3. The actual regional map equality `stripMap_eq_tube_fullBoundedValue` and the original whole-ball plateau hypothesis give the exact forward chart image. `C.map_source` supplies target membership, and `C.left_inv` gives the actual inverse coordinate e(u). C, K, and a₀ remain fixed; no new inverse or family is selected.
4. The original sourceFunctional reduces to the ambient reader of x.val. The unchanged upstream `ambientFunctional_apply_tube` rewrites it as the integral with cutoff at `z + (a, 0)` and the covector applied to e of the actual bounded value.
5. The original measure-preserving strip shift identifies that integral with the one in physical coordinates. The cutoff is zero outside its support, so restriction to the support agrees with the physicalPhase definition. The previously derived inverse-coordinate identity closes the equality.

The orientation is correct: the plateau assumption states S(e(v)) = T(v), so the inverse reference reading is e of the current displacement. The original wrapper used Θ = e.symm; unfolding its literal functional yields exactly the same e. No sign is reversed, and both reference/current shifts retain their original roles.

The proof keeps all of T.region and its original radius, endpoints, weight, planes, and nonlinear map. The original finite-dimensional hypothesis is on the physical fibre E in this geometric section, not on StripW1p. The old three reference-domain/centre/continuity theorem bodies are unchanged.

## Census, consumers, and remaining verification

A comment/string-aware source census of the five files finds exactly one new theorem head and no removed head, new definition, or forbidden proof placeholder. All old declaration names remain. The expected resulting complete inventories are:

| Scope | Owners | Heads | Definitions | Theorems | Inductives | Constructors |
|---|---:|---:|---:|---:|---:|---:|
| Primary | 33 | 258 | 55 | 183 | 10 | 10 |
| Selected-family integration | 34 | 265 | 57 | 188 | 10 | 10 |
| Native core | 12 | 49 | 7 | 42 | 0 | 0 |

These are expected counts derived from the exact source delta; this helper does not itself contain the updated complete primary/integration audit recipes. Their eventual exact inventories/checker preservation must be reviewed separately. The unchanged native-core audit directly imports none of these five modules.

The all-nine retained-family constructors, original equation-selected family, Bstar boundary certificate, original gauge projection, source probes, and final paper contracts are not changed by this patch. The source definitions and hypotheses feeding them are preserved. Actual downstream elaboration remains necessary.

A build-plan reduction in the import closure is scheduling evidence, not proof correctness. No claimed dry-run or cache availability substitutes for fresh compilation, actual public types, complete recursive actual-origin/Std3 checking, and artifact binding.

## Proposed owned workflow scheduling generation

Separately, the proposed single-line owned full-phase concurrency change from the portable-v2 suffix to generic-phase-v3 would permit the corrected full run to overlap the old warm run while retaining `cancel-in-progress: false`. With source/attempt-specific cache save keys and the earlier timeout wrapper unchanged, I see no source-level blocker to that exact scheduling change. The one-worker and memory bounds remain per job; they are not an aggregate bound across separate hosted jobs.

That workflow change is not present in the five-source helper reviewed here. Its final exact bytes and scope still need binding when composed. It changes no mathematical acceptance requirement.
