# Independent review of the ordinary completed-coefficient bridge

**Result: PASS for the exact source mathematics and inspected public APIs. This is not compiler acceptance.**

Reviewed on 2026-12-10 (UTC) by the witness-geometry agent, independently of the implementation author. The complete 380-line source and all eight pinned inputs below were read. No implementation, prerequisite, compiler option, workflow, or existing witness was changed. No Lean or Lake process was run.

## Frozen identity

- Implementation commit: `aeb932254d60e8e33af9d1188c3fb85f1bbe4093`.
- Tree: `3fecbde584bf0f216338c2221c6b94b051739e45`; direct parent: `bd272c1b68e4ce3b0ae6444f9331635835f8fbef`.
- Research source: `docs/research/continuation-readout-retention-6e96/ordinary-completed-coefficient-candidate/JainFirst/Pairwise/NativeContinuationPreglueOrdinaryCompletedCoefficient.lean`.
- Source SHA256: `7550fc2558656d99a0afdef64164300eb85bce3f44bbef5b5de32a240ad4889f`.
- Git blob: `680ee782c1db6ac01495cf49166278569d8523d9`; 20,483 UTF-8 bytes, 380 LF-terminated lines.

The source-written inventory is exactly two public theorems, one private theorem, and two local instance commands. This is not a prediction of the compiler's generated declaration count.

| Kind | Exact source-written name |
|---|---|
| Public theorem | `exists_negative_originalOrdinary_halfStrip_completedCoefficients` |
| Public theorem | `exists_positive_originalOrdinary_halfStrip_completedCoefficients` |
| Private theorem | `ordinaryCompleted_weightedDefects_le` |

## Same original data and quantifier order

Each theorem fixes the original ordinary completed physical section C, its original geometric weight δ, its coefficient `sectionCoefficient C`, and the supplied recovery function Q. The two initial recovery projections, the positive original ambient radius ρ, and the positive regional estimate constant Brec remain inputs. The source uses `include hρ hRecover hBrec hRecovery in` separately on both public declarations. Thus the proof-only recovery hypotheses are intentionally retained; they are not silently omitted by section-variable generalization.

The global recovery hypothesis still uses the original `C.tube.radius`, exact compact tube, and literal original core map. The regional estimate still concerns the actual recovery coordinate and its full source derivative. Neither theorem obtains a new Q, changes C, reduces the chart radius, or identifies a stronger choice with a previously fixed weaker choice. The two projection hypotheses are supplied by the previously reviewed stronger initial recovery construction; this theorem does not re-prove or automatically attach them to an arbitrary old Q.

The Hamiltonian equality, endpoint-rate supplier, full exact collar, and δ ≥ 0 are explicit theorem arguments. The actual family T, its original admissibility proof hR, and `W = T.frames R hR` are retained. One positive B is chosen before every ε > 0 and before the eventual R. The eventual statement also gives R ≥ 4 and covers every original hR. The actual coefficient L may be obtained for that same W inside the eventual statement; this chooses a representative of its already defined derivative and does not choose another physical preglue.

The negative theorem uses the entire ordinary half-strip s ≤ −R/4, source shift +R, and directional slope −δ. The positive theorem uses s ≥ R/4, shift −R, and slope +δ. The positive expressions consistently use `z + ((-R), 0)`, matching the original raw-symbol supplier without relying on a hidden reduction of product subtraction.

## Actual coefficient and operator identification

`FramedSectionAt.exists_centreCoefficient` returns an actual L∞ continuous-linear coefficient L with three facts used unchanged here:

1. Its almost-everywhere value is the complete four-term spatial coefficient at the literal background of W and at zero fibre displacement/velocity.
2. The derivative of the original section at zero is exactly `stripJetOperator δ W.planes 4 L`.
3. Its pure longitudinal derivative slot satisfies L(z)(0,v,0) = v almost everywhere.

The original section offset is retained by that input theorem. Its derivative removes the constant offset; no equation or zero-residual premise is added for the preglue. The value-slot derivative of the moving frame remains part of the coefficient.

The ordinary coefficient is literally `sectionCoefficient C`. The accepted theorem `ordinaryFiniteFirstJet_center_ae` identifies its almost-everywhere representative with the original finite centre jet. This identification and the original directional-symbol identity are pulled back using the public measure-preserving map z ↦ z + (±R,0) on the restricted open-strip measure. The proof uses only this measure statement. It makes no assertion that translation is an isometry of the original weighted Sobolev source.

The almost-everywhere filters retain a common point for the preglue coefficient formula, the translated original centre formula, the smooth symbol formula, the translated directional formula, and membership in the original Floer open strip. All these formulas quantify over every raw test jet at that same point.

The earlier finite expression `spatialCoefficientFirstJet` is not treated as a continuous-linear map merely by notation. The source first rewrites the actual continuous-linear maps L(z) and `sectionCoefficient C` using their representative identities. It then applies the pinned `ContinuousLinearMap.opNorm_le_bound` to the existing pointwise bounds ε·‖j‖. This derives both operator norm inequalities without assuming the desired norm bound as an input.

## Full moving-frame and residual terms

The supplied M and N are the actual off-centre readout maps at the same Q-recovered state. Both full source derivatives stay in `stripFibreJetField M` and `stripFibreJetField N`. The proof retains the original smoothness, value-plus-derivative bounds, and full jet norm bounds from the whole-half-strip supplier.

That supplier's two defects already include the actual nonzero preglue residual and both reader correction terms. This bridge does not remove or replace those terms. It only converts the resulting finite-jet estimates to the actual L∞ coefficient language.

The reverse defect is checked independently: it uses the original ordinary coefficient on `stripFibreJetField N` and subtracts N applied to the preglue coefficient. No inverse or constant-frame assumption is introduced to infer it from the forward direction.

## Weight discrepancy and signs

The private helper applies the exact variable-frame scalar-weight identity twice. The forward application has smooth preglue slope a = stripWeightLogDerivative δ s and original directional slope b. The reverse application swaps both the two coefficients and these slopes. The absolute values agree by symmetry, but the full frame derivatives remain unchanged in the two raw defects.

On either half-strip, R ≥ 4 gives R/4 > 0 and hence s ≠ 0. The actual sign of s supplies b = −δ on the negative side and b = +δ on the positive side. The public smooth-weight estimate gives

`|b - stripWeightLogDerivative δ s| ≤ δ / |s|² ≤ δ / (R/4)²`.

The last inequality uses δ ≥ 0 and R/4 ≤ |s|. The two value norms are bounded by the same B because each is bounded by its value-plus-derivative sum. The resulting two operator norm bounds are exactly

`ε + (δ / (R/4)^2) * B`.

The source does not claim that the smooth and directional weights agree exactly on the ordinary patch. It also does not silently rename this sum to ε. A subsequent caller can make the sum arbitrarily small by separately choosing the raw-symbol tolerance and an eventual threshold for the displayed scalar remainder.

The generic helper has no desired inverse premise, no trace-space replacement, and no hidden constant-frame condition. Its multiplication inequalities use the nonnegative scalar coefficient and the actual norm bounds.

## Independently checked source/API pins

Each complete public source below was independently fetched. Its UTF-8 byte count, SHA256, and Git blob OID were rechecked natively against the listed pins. These were source checks only.

| Input | Immutable source | Git blob / SHA256 |
|---|---|---|
| Whole-half-strip raw symbol supplier | bd272c1b68e4ce3b0ae6444f9331635835f8fbef; `JainFirst/Pairwise/NativeContinuationPreglueOrdinaryHalfStripSymbol.lean` | `76c5383479f568f8e907558ba9a292e6e3fa9dbb` / `a09470ac09e06a28483209d3e31dc3f16ce59f33d9eae1125ade0f969814a04e` |
| Actual preglue centre coefficient | 212b991cad55c959696cb951dffb5c2d8814d8dd; `JainFirst/Pairwise/NativeFramedSectionCentreCoefficient.lean` | `bca6cd8010aeba5f32af71be83a37a5c0181f463` / `1d016ea0cfa1918ccfc1963231cdc807eaad0ed5fa5936f0c7a7c4bcc3fe4066` |
| Full variable-frame weight identities | 539275f924986b461b6a4ae1562b9f63b859a9e5; `moving-frame-weight-candidate/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/MovingFrameWeight.lean` under the research prefix | `49db7377eb2d11baaa83831d78bcd35b6bf610e5` / `d1bf0ef2f5b804f86a3e47fbeb85e6038ecb0f70dec8316fed366895dd5bbce8` |
| Smooth-weight symbol and scalar estimate | 823065e09d10b0251c770b0f399ce9424fd15f50; `JainFirst/Native/StripAnalysis/StripSmoothWeightSplice.lean` | `4ee931071076c2054c4aed0f689faf581bc42d43` / `813115e12820c9bf0be5850f2691661a7f8afac186b9ebacd83419a895dad48c` |
| Original directional symbol | Same823; `JainFirst/Native/StripAnalysis/StripDirectionalGauge.lean` | `c160b99b3aa89371478f240790f4bd87c4387d5e` / `33f34cbd9f60741e18e7355dc24d18a6dc8ae298e9ac744f4c8e6d62496fe55e` |
| Actual measure-preserving source shifts | Same823; `JainFirst/Native/StripAnalysis/StripSourceTranslation.lean` | `db5526ca6bf1e4c101d4e8b8ccc0e618aab4fdad` / `5487925a5b7364c0102fa8159e4be7196f11d0a9ede567c30fdaaff9dfe4d470` |
| Original ordinary centre identity | 0e2d5a7acaa1681f7e9e7fce921d92664c780691; `JainFirst/Pairwise/NativeContinuationPreglueOrdinarySpliceCoefficients.lean` | `4a56a483632573df19f08569a66a86f6e6ce3581` / `3c0308b6d1331eacf770c864c52b0295e224657bf6d5a1499963e90e5698857d` |
| Operator norm bound API | mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842; `Mathlib/Analysis/Normed/Operator/Basic.lean` | `ee472dbc24591cc2192fd804db8c0f3ab1aa3511` / `04aa2e67d3eaf133fe2b1048d719c079dbfc431ed38ec3ae6514abe1bdefe190` |

## Limits of this result

The review finds no concrete mathematical or inspected-API blocker in the frozen owner. It does not certify Lean elaboration, the actual generated theorem telescopes, exhaustive origin coverage, axiom closure, a fresh replay, or compatibility of the full promoted dependency closure. Known prerequisite elaboration and fresh-gate obligations remain separately tracked.

This owner supplies the actual coefficient representative and both local operator-norm defects. It does not itself construct the completed cutoff maps, prove an actual completed commutator estimate, attach the original phase column, or construct an inverse. Those are distinct integration obligations. The original Hamiltonian and endpoint-rate/collar hypotheses remain explicit.

All implementation bytes are unchanged. No new mathematical premise, chart, weight, plane field, radius, recovery function, preglue family, or physical phase has been introduced by this review.
