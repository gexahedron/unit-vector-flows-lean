# Independent review of the first ordinary-comparison compiler repair

**Result: PASS for the bounded source/API repair. No compiler execution, fresh audit acceptance, or independent binary replay is claimed.**

## Immutable scope

Reviewed research commit `44187af2d141a3ab4978b5aa548071211a005558`, tree `a03cc984c6159ccac02053b428a599b40fdda463`, direct parent `16eeec295e0a31b874bfdbe2c25b324fd5d6cd83`. Its complete Git comparison contains exactly twelve research additions under `docs/research/continuation-readout-retention-6e96/comparison-compiler-repair-486285-candidate/`: three repaired sources, three original sources, the original incremental log, and five review/provenance/delta records. This checkpoint makes no production, manifest, audit, parser or workflow change.

| Logical owner | UTF-8 bytes | SHA256 | Git blob |
| --- | ---: | --- | --- |
| JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryGrowingOverlap.lean | 15481 | `3e8e30a9983a318a1a48a19c204b9d1084c564eecd76ea8cd14f7257004e5e97` | `f228a44d08ceb996da27f6dc7530434e08e9979f` |
| JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryHalfStrip.lean | 9785 | `6641b8d0f6c4916ea4359b2d1bb1f267a4d4e4e9adf4efd69b4954eb2d06cfe9` | `b03a07bb2e1a358e5869b422bc07dae09edba2bc` |
| JainFirst/Unconditional/ContinuationBreakingSlicedInverse/ExactCentralCutoffs.lean | 26043 | `f5b0514f5e4409638964a4e497921f61a95260a4ca8bb8c0a25ede625b48edf2` | `6083d9ad2d2fce1a8beb1f8dffca4f8c48770482` |

All three complete immutable public sources match the independently read native candidate bytes. Their original-source copies match the exact active proof `f4f661f27bc9bddfb38da1f7203871e2a386b1d4` through read-only Git access with lazy fetching disabled. The old hashes are respectively `eb6c2f025145de6ea5c1b3e4ab63949982f801f609008a5d9bab77631ef599eb`, `4287ed88092a1357582a10db68f595236090ea77e75ca33465426307c17a5bec`, and `4055ba21906d211a76436ddf7995ace957fb74a784f4972c0d08a4f90cf7e83c`.

## Actual diagnostic binding

The original 11,051-byte incremental log for run `48628572761/1` has SHA256 `2b39b8545588d5cc5b57293c1b4db826379ec80392bc40fc9d5794699708e144`. I read its full diagnostics and independently matched the candidate's copy to the preserved original indexed record. The producer is `bf7a2798d9158acdd6f9531800b9530332eadafe`, and the source is the exact `f4f661f2` proof above.

The observed failures are the two private unused-instance warnings; invalid `SmoothEmbedding.continuous` applications in the two signed half-strip proofs; function-subtraction and cutoff-under-derivative normalization failures; and the missing explicit argument in `isClosed_tsupport.preimage`. These are incremental build diagnostics. No fresh receipt or successful comparison audit is inferred from this failed run.

## Exact repair assessment

The disclosed seven substitution groups reproduce every new byte from the three originals and every original byte in reverse. The unified diff is 4,407 bytes, SHA256 `75399a898eadc06e2c895403b09df84eba32531cc9a52cc251cbcd471248a88e`; the substitution inventory is 2,621 bytes, SHA256 `760a92ebd0c3fad7e424916e58ede8a931c5275c9f9a4fb477ccd6eed7aeacf2`.

1. The GrowingOverlap private `growing_firstJet_sub_le` receives `omit [FiniteDimensional ℝ A] in`. The HalfStrip private `halfstrip_norm_bound_on_closedStrip` receives `omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in`. Both directives immediately precede their private declarations, with no intervening doc comment. They remove exactly the compiler-reported unused instances. The affected private inferred types become stronger; no public premise is removed or added.

2. All four signed HalfStrip occurrences of `i.continuous.comp` become `i.contMDiff.continuous.comp`. The bundled embedding and its original models are unchanged. The existing smoothness field supplies continuity by the pinned manifold theorem; no continuity assumption is introduced.

3. The private cutoff complement derivative proof adds `Pi.sub_def` to its existing simplification. This is the exact pointwise-function identity needed to reconcile `(fun x => 1) - f` with `fun x => 1 - f x`. The derivative sign remains negative.

4. The negative weight and ordinary-guard derivative bounds each first change the goal to the literal cutoff function. The existing `convert h using 1; field_simp` proof then acts on the scalar denominator equality after both derivative operands already agree. The literal functions retain respectively `R / 16`, `3 * R / 8` and `R / 64`, `19 * R / 64`. The original proof of the third cutoff bound already uses a literal cutoff with the same scalar proof pattern. This change supplies no estimate or differentiability premise.

5. The closed-support proof applies `(isClosed_tsupport f).preimage continuous_fst`, supplying the explicit function argument required by the pinned declaration. The set, closure, longitudinal projection and continuity proof are unchanged.

I independently checked all 48 explicit public theorem/definition headers across these three owners: 2 GrowingOverlap, 2 HalfStrip and 44 Cutoffs, including the six cutoff definitions. All headers and all six definition bodies remain byte-identical. Imports, options, opened scopes and the remaining proof text are unchanged except for the exact disclosed substitutions. In particular, the original rates, growing/half-strip domains, radii, shifts, cutoff coefficients, derivative constants, support intervals, phase thresholds and witness order are preserved. This repair adds no residual-zero premise and changes no weight or trace requirement.

## Pinned API evidence

The API checks used source bytes matched to the dependency Git objects, rather than current unpinned documentation.

- TauCeti `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, `TauCeti/Geometry/Manifold/SmoothEmbedding/Basic.lean`, SHA256 `455b144fc75bdb91f438b4bf890959132b854472f78b144f4c55e66d911e8727`: `SmoothEmbedding.contMDiff` exposes the bundled map's smoothness. The file's own continuous-map instance also obtains continuity from `contMDiff.continuous`.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Geometry/Manifold/ContMDiff/Defs.lean`, SHA256 `bf3e4d841d5a03bf772b5b047597464c501c9c67da98a359975f16597feeea82`: `ContMDiff.continuous` concludes continuity for that same map.
- The same Mathlib pin, `Mathlib/Algebra/Notation/Pi/Defs.lean`, SHA256 `660993c861fb6b17ea0b81d94581a2c7db3874ec4c52670e30df2fe7c3d52ea3`: the additive declaration generated from `Pi.div_def` is `Pi.sub_def`, the pointwise subtraction equality used here.
- The same Mathlib pin, `Mathlib/Topology/Algebra/Support.lean`, SHA256 `8a361db0b94df4ae135f1708c1869dd0dae74b9ff010151f1b4b2d632b2a792e`: the additive declaration generated from `isClosed_mulTSupport (f : X → α)` is `isClosed_tsupport` with an explicit function argument.

## Qualification and next gate

No concrete mathematical or pinned-API blocker was found in this bounded delta. This conclusion does not assert that Lean has elaborated the repaired bytes. The two unchanged trace owners, the existing exhaustive audit, parser and manifest remain separate pinned inputs. Required private contracts are checked from the actual environment, so a future fresh audit must render and review the stronger private telescopes after the omissions.

The next acceptance gate remains an actual build and fresh audit of the exact promoted sources, followed by receipt consistency and full contract/body review. No compiler, cache, production source, workflow, branch owned by another agent, or acceptance status was modified during this review.
