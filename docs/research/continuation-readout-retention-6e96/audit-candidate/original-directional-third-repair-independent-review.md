# Independent review of the third original-directional repair

**PASS for this bounded source repair. Fresh compiler and contract acceptance remain pending.**

Reviewed research commit [70c70bab93a768ead3627489316ef3a3754ec867](https://github.com/gexahedron/unit-vector-flows-lean/commit/70c70bab93a768ead3627489316ef3a3754ec867), tree `9dd1e199fb3e8a43e77d15fc9e1650b53920864e`, direct parent `4ce0dd1f9da3344f9bb97d4f5ae77089b4d25603`. The complete comparison has exactly two research additions: the candidate source and its provenance. No production path changes at this checkpoint.

The candidate is `JainFirst.Pairwise.NativeOrdinaryOriginalDirectional`, under `docs/research/continuation-readout-retention-6e96/original-ordinary-directional-third-repair-candidate/`. Full immutable readback gives 5,076 UTF-8 bytes, SHA256 `1360bbae5adb58752eb8ae0e25633cdad70251b372cc90ece7e4e5d49041a174`, Git blob `e706910cced50dcfe095bd43c3c5bebe6f9a0ac9`.

## Exact diagnostic and delta

I read and independently rehashed the complete original incremental log from run `48627719732/1`: 3,118 bytes, SHA256 `976d896b678c65797f3e89a2209de03007e96459904410f0b825361f797a2e28`. Its only three error headers are at OriginalDirectional 75:11, 77:37 and 87:6. Each reports failure to synthesize `NormedAddCommGroup (RoundGraphSpatialJetFeatures E)`. This attempt does not report the preceding heartbeat timeout, and it has no fresh audit acceptance.

The candidate changes exactly one line:

`open scoped ContDiff ENNReal`

becomes

`open scoped ContDiff ENNReal Matrix.Norms.Operator`.

Removing that one added scope name reconstructs every byte of the previously reviewed source, SHA256 `16298fc00448f64f1ec61571a434593a1c320751ab46ae5d543403ef3d87a412`. The two public theorem headers, retained `include hw hs hH`, all proof bodies, imports, options and heartbeat budgets are unchanged. This repair adds no hypothesis, geometric witness, inverse certificate, weight choice or new norm definition.

## Pinned API justification

At baseline `823065e09d10b0251c770b0f399ce9424fd15f50`, [RoundGraphSpatialCoefficientDomain](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Floer/V4/PairExistence/RoundGraphSpatialCoefficientDomain.lean) defines the feature type using real time, finite real coordinate functions and `Dart E → Matrix (Fin 3) (Fin 3) ℝ`; its jet features are a product of three copies. That production owner opens the same operator-norm scope. Its exact source SHA256 is `82afb3745eecac2db16da3ebd278b44a879a207781899c6e3b810a742bdcb688`.

Pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Analysis/Matrix/Normed.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Normed.lean), explicitly registers `Matrix.linftyOpNormedAddCommGroup` and `Matrix.linftyOpNormedSpace` as scoped instances in `Matrix.Norms.Operator` at lines 522–534. I compared the complete local source with its immutable Git object: SHA256 `1a132ab0924b1d4cc79aaf22895b8f5eab5d3d410774dc239c8b10b0c9e08993`, blob `05f0b55b590e1c33151fa20fcef9378b0422caf5`.

The production [NativeOrdinaryStagePhaseSliceInverseDirectionalRankCommon](https://github.com/gexahedron/unit-vector-flows-lean/blob/823065e09d10b0251c770b0f399ce9424fd15f50/JainFirst/Pairwise/NativeOrdinaryStagePhaseSliceInverseDirectionalRankCommon.lean), SHA256 `5f553585edd644fd4c07bcbbb371b538068567c2372f6ca93580974ebfdbbcc8`, already opens this scope while applying the same spatial-linearization and centre-coefficient APIs. The explicit `g,f` proof terms therefore use the same existing matrix norm structure as those production definitions.

This is a directly diagnostic-backed instance-visibility repair. Source inspection supports its exact scope; a new hosted run must establish elaboration and the actual exported contracts. The other four roots, audit, parser, manifest and all controllers are outside this source delta. I ran no Lean/Lake command and made no cache, proof-source, production-ref or workflow mutation. The breaking-sliced-inverse action remains Open.
