# Actual compiler-type review: continuation finite energy

## Result and scope

**No mathematical blocker was found in the 11 assigned public types and the two complete contract bodies.** They establish the required regional finite-energy implication for the original compact and full moving continuation problems. Applying that implication to the original coherent correction family requires exactly its existing regional-state clause, smooth recovery and physical equation. It does not require finite energy or native-strip membership of the desired restored map as a premise.

This review reads the actual `CONTINUATION_FINITE_ENERGY_PUBLIC` and `CONTINUATION_FINITE_ENERGY_CONTRACT` records emitted by the successful fresh compiler run, together with the source snapshots included in that packet. It covers `FramedEnergy`, `Compact` and `Moving`. The companion review covers the Preglue pair, Paper assembly, all-nine constructor coverage and the complete origin inventory. This record supplies mathematical review; authentic-provider and frozen-verifier acceptance remain separate gates. It does not change any blueprint status.

Authorship disclosure: `paper_review` authored the FramedEnergy, Compact and Moving theorem statements and contracts. This reviewer authored only the two Compact wrapper proof repairs that introduce binders after reducing the existing `let S`; `paper_review` independently reviewed those repairs. FramedEnergy and Moving are non-author reviews here. This reviewer authored the Preglue pair, which is independently reviewed by `paper_review` and is outside this assigned raw-type review.

## Exact checked material

- Repository: [https://github.com/gexahedron/unit-vector-flows-lean](https://github.com/gexahedron/unit-vector-flows-lean); action `continuation-maps--breaking-finite-energy`, issue #145 / PR #148.
- Successful scoped run: [48325027182, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48325027182), artifact `16297263218`.
- Proof head: [`51e49d24ecccd52574698a52f4e85145214fe64a`](https://github.com/gexahedron/unit-vector-flows-lean/commit/51e49d24ecccd52574698a52f4e85145214fe64a).
- Actual checked merge: [`dbdeb666c1a4cbc3966ad3f00c1b34323887a8e2`](https://github.com/gexahedron/unit-vector-flows-lean/commit/dbdeb666c1a4cbc3966ad3f00c1b34323887a8e2).
- Actual base: `cb37c63a01284fb9bf0df76d21f2e44d7a368bf6`.
- Exact public and contract record strings, their raw log line numbers, Lean fingerprints and UTF-8 SHA256 values are retained in [actual-types-gap-review.json](actual-types-gap-review.json).

| Packet path | SHA256 |
| --- | --- |
| `manifest.json` (identical outer and extracted inner packet manifest) | `f7935481bb8920760d05456153991cd11966e26f61f5c754bcb7a832ddfc877c` |
| `source/ci/lean/contributions/continuation-finite-energy-4210.json` | `5f520740abfa34d5bf018cbb479f6e762872e875c2c4eca5c625ae8780e55f02` |
| `run/logs/JainFirst.Unconditional.ContinuationFiniteEnergy.Audit.log` (116045 bytes) | `97af544db6e687c348ea311b87d9d11693e128b6f33e71c72ad317a92cf0301e` |
| `run/strict-results.json` | `f861c1713458f4cba0bbdf72212f04b6aa0ce3d91aedb5660b3468ec0400780c` |

| Source snapshot | SHA256 |
| --- | --- |
| [Audit.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/51e49d24ecccd52574698a52f4e85145214fe64a/JainFirst/Unconditional/ContinuationFiniteEnergy/Audit.lean) | `b24bb57dde9a77f8f915be8e80ca18f7b011903943c8ec461e65be1389088d79` |
| [Compact.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/51e49d24ecccd52574698a52f4e85145214fe64a/JainFirst/Unconditional/ContinuationFiniteEnergy/Compact.lean) | `2d44b4330bbd8e37fd7972d57c77d300b8d62e653f1f2a921114d9a7cb4189fa` |
| [FramedEnergy.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/51e49d24ecccd52574698a52f4e85145214fe64a/JainFirst/Unconditional/ContinuationFiniteEnergy/FramedEnergy.lean) | `334778ff209113dd6d306f4b5a15df666db894a7d616b75f2aa04494e978a4e2` |
| [Moving.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/51e49d24ecccd52574698a52f4e85145214fe64a/JainFirst/Unconditional/ContinuationFiniteEnergy/Moving.lean) | `4201a64293f6a958095d80bb407d95c1a3e3ada085cf6ea14dd1af1c5cde805f` |
| [Paper.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/51e49d24ecccd52574698a52f4e85145214fe64a/JainFirst/Unconditional/ContinuationFiniteEnergy/Paper.lean) | `695807494c2e6006923b63d31ae59aab023561c6feaecf1aec3711496666ad71` |
| [PreglueComponents.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/51e49d24ecccd52574698a52f4e85145214fe64a/JainFirst/Unconditional/ContinuationFiniteEnergy/PreglueComponents.lean) | `ddaf47bdc4c058bac26b15c406b035fe35d3eb950967baf7c664811613558774` |
| [PreglueLp.lean](https://github.com/gexahedron/unit-vector-flows-lean/blob/51e49d24ecccd52574698a52f4e85145214fe64a/JainFirst/Unconditional/ContinuationFiniteEnergy/PreglueLp.lean) | `76e8fc9b30d574361fb1e4ed0c919831bc0f296b4493ac48fda8ea07ec7edf6e` |

All seven fresh receipt records have exit code 0, status `passed`, stable inputs and six output artifacts. Each command enables `-DwarningAsError=true`. Their recorded source hashes equal the extracted source snapshots above. The receipt expressly says `compiler-results-only-independent-audit-review-required`; this review does not treat the compiler receipt alone as acceptance.

## Actual public declarations and definition bodies

Names below have namespace prefix `JainFirst.Unconditional.ContinuationFiniteEnergy`. The exact strings are in the JSON companion; the numeric fingerprints are those emitted by Lean.

| Module | Public declaration | Log line | Type fingerprint |
| --- | --- | ---: | ---: |
| `FramedEnergy` | `framedSection_physicalLongitudinal_memLp_two` | 1 | 2421271092 |
| `FramedEnergy` | `framedSection_finiteEnergy` | 2 | 1949154064 |
| `FramedEnergy` | `framedSection_finiteEnergy_of_exactEnds` | 3 | 2586358675 |
| `Compact` | `negativeCompact_finiteEnergy` | 14 | 1504411878 |
| `Compact` | `positiveCompact_finiteEnergy` | 15 | 4105878873 |
| `Compact` | `CompactFiniteEnergy` | 16 | 911530874 |
| `Compact` | `compactFiniteEnergy` | 18 | 669000208 |
| `Moving` | `negativeMoving_finiteEnergy` | 19 | 2235683717 |
| `Moving` | `positiveMoving_finiteEnergy` | 20 | 602267239 |
| `Moving` | `MovingFiniteEnergy` | 21 | 905907363 |
| `Moving` | `movingFiniteEnergy` | 23 | 6873886 |

| Contract definition | Log line | Body fingerprint |
| --- | ---: | ---: |
| `CompactFiniteEnergy` | 17 | 2754180012 |
| `MovingFiniteEnergy` | 22 | 1253572647 |

Every one of these 11 public records has a corresponding exported, non-private, required-public axiom record with the identical type fingerprint. Their axiom sets contain only `Quot.sound`, `Classical.choice` and `propext`. This verifies the assigned subset; the separate complete audit review covers private declarations, all origins and the remaining public declarations.

### Framed transfer and the physical density

`framedSection_physicalLongitudinal_memLp_two` uses the very same `FramedSectionAt W`, its original weight `δ > 0`, a state in `W.tube.region`, closed-strip smoothness of `W.tube.map b`, and the longitudinal L² estimate of its literal centre. It derives coordinate smoothness through the same retained tube, then transfers longitudinal L² to the actual physical map using the same fixed ambient readout. Its conclusion is about the derivative of `incl ∘ stripMap (W.tube.map b)`.

`framedSection_finiteEnergy` combines that estimate with the original pointwise continuation equation of K and its exact autonomous collars. Its conclusion is literally `IntegrableOn (continuationDensity K (W.tube.map b)) Floer.openStrip`. The auxiliary normalizer in that generic theorem concerns the original embedding, not a replacement physical target. `framedSection_finiteEnergy_of_exactEnds` derives the normalizer from the same smooth embedding through `exists_contMDiffOn_retraction`; no normalizer assumption or compactness of the entire moving target survives in the signed and family results.

The centre-L² hypothesis belongs only to the generic transfer interface. Both signed Compact and Moving proofs discharge it internally using `negativePreglue_longitudinal_memLp_two_of_rates` or `positivePreglue_longitudinal_memLp_two_of_rates`, with the original component strips, rate suppliers, complete limit levels, exact collars, preglue at the current neck and the actual ambient inclusion. Consequently the final signed and family theorem types do not assume the centre-energy estimate that this action is meant to establish.

### Compact and moving contracts

The two complete definition bodies quantify over both breaking signs, the original full outer path, every matched pair of chords, the same native continuation component and autonomous strip, every admissible original neck R, and every state in the full coordinate region of the same frame at R. The negative clause retains the continuation input and autonomous output y; the positive clause retains the autonomous input y and continuation output. Both complete paths remain part of the actual retained frame type.

For each clause, the body fixes `S` to the corresponding supplied frame family at `R` before quantifying over the state. Smoothness, the physical equation and integrability all refer to the identical `S.tube.map b`. The proofs only select the corresponding signed theorem; they do not choose a different frame, preglue, state or physical map.

| Original requirement | Actual retained contract |
| --- | --- |
| Compact target | `D → UnitSphere`, for arbitrary finite D |
| Moving target | Full `CobordismFixedBoundaryAmbient (D → UnitSphere)`, including the planar factor, both distinguished sphere factors and all D-indexed sphere factors |
| Moving direction | Arbitrary original `forward : Bool` and original window |
| Weight and completed source | Same `δ`, same frame planes, `StripW1p δ S.planes 4` |
| Coordinate domain | Entire original `S.tube.region` |
| Neck | Same R with the existing frame-admissibility inequality |
| Physical data | Same K, preglue centre, embedding, branes/tracks and full endpoints |
| Required conclusion | Original continuation density integrable on the open strip |

No smaller region, later threshold, extra phase condition, alternate completion, new correction selection or uniform-in-R energy bound is introduced. Finite energy is proved at each original admissible neck. The one-phase slice remains the slice of the original coherent family; this regional implication holds without needing to replace or reconstruct it.

## Application to the original coherent family C

The original action fixes C once, with its common constants, common threshold N, allowed breakings, inverse and correction states. The proof applies to those same selected witnesses as follows.

1. Keep the retained frame family supplied with C. At Paper level use the general `paperFiniteEnergy T` with that exact T. The convenience theorem for a separately chosen retained family is not a reason to replace C or its frame choice.
2. Fix any original allowed breaking and R ≥ N. Use its existing frame admissibility and the corresponding signed clause of the retained contract.
3. The original coherent-corrections statement says that its radius-r closed ball lies in the coordinate region and that `x_(b,R)` lies in that ball. This directly supplies the regional-membership premise for the same state. It is an existing clause of C, not a new selected-correction assumption.
4. Apply the original smooth-recovery premise to that literal restored map on the closed strip, and the original physical-equation premise to that same map on the open strip.
5. Instantiate the universal regional clause at `x_(b,R)`. By the original definition `g_(b,R) = S.tube.map x_(b,R)`, its conclusion is exactly integrability of the continuation energy density of K along `g_(b,R)`.

This establishes the requested implication with C, its states, its threshold, weight, preglues, phase and literal restored maps unchanged. No additional coherent-family packaging or correction-selection record is needed. The regional result is stronger than the instance needed by the original action, so the existing correction clause suffices to specialize it.

## Original target and dependency boundary

The original statement and assumptions remain unchanged. The ordered dependencies must remain:

1. `continuation-maps--breaking-coherent-corrections` — Open at the checked merge.
2. `continuation-maps--breaking-smooth-recovery` — Conditional at the checked merge, already promoted by its separate peer contribution.
3. `continuation-maps--breaking-physical-equation` — Open at the checked merge.

The full original target fields are copied verbatim into the JSON companion for comparison. Retain all three logical premises when publishing the target-only Conditional status after the remaining acceptance gates. Existing proved original end data and retained-frame constructions supply the analytic setup; no new dependency arrow is required for an invented energy premise. The contribution closes this finite-energy implication, while the coherent correction producer and physical-equation producer remain outstanding. No manuscript amendment is required by this review.

## Review disposition

Approved mathematically for the assigned actual public types, both complete Compact/Moving contract bodies and their direct same-C application, subject to the separate authentic evidence verification and the companion Paper/Preglue/full-inventory review. This report is isolated review documentation and makes no source or blueprint mutation.
