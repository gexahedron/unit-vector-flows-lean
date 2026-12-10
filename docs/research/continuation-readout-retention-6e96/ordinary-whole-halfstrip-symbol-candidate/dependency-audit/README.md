# Whole-half-strip symbol: dependency and audit readiness

Status: **source inventory only; no compiler or audit execution, no implementation change, no activation.**

Target: the frozen `NativeContinuationPreglueOrdinaryHalfStripSymbol` at `9f71be90272b8bfaaaf3e9aa822c3638d6e7a25f`, SHA256 `a09470ac09e06a28483209d3e31dc3f16ce59f33d9eae1125ade0f969814a04e`. Its two signed theorems use the same original Q/C/T/δ, the full residual correction, and actual source shifts. This inventory does not strengthen or reselect any of them.

## Minimum new implementation closure with the current imports

The unchanged import graph has **13 research implementation owners** reachable from the target. Every listed source was bound to its full immutable public Git blob and SHA256. Both comparison ambient owners are included because their separate gate does not by itself constitute acceptance in this inventory. Once their exact successor bytes are accepted, their status can be changed in a new pinned inventory.

| # | Module suffix | SHA256 prefix | Public theorems | Public definitions | Private helpers |
| --- | --- | --- | --- | --- | --- |
| 1 | `NativeContinuationPreglueReadoutUniformJets` | `5d3c8fea5d42` | 2 | 2 | 1 |
| 2 | `NativeContinuationPreglueOrdinaryReadoutUniform` | `eab05a1e282b` | 1 | 2 | 0 |
| 3 | `NativeContinuationPreglueOrdinaryOffCentreReadout` | `fdd9925c59f5` | 3 | 2 | 0 |
| 4 | `TubeHamiltonianResidualCovariance` | `242ad38d8819` | 2 | 1 | 0 |
| 5 | `SpatialTubeAmbientPairJet` | `048cabe0bfcd` | 6 | 2 | 0 |
| 6 | `NativeContinuationPreglueOrdinaryAmbientJet` | `3aabbf6473b6` | 4 | 0 | 0 |
| 7 | `NativeContinuationPreglueOrdinaryResidualCovariance` | `8ff5e22e0d3f` | 5 | 2 | 1 |
| 8 | `NativeContinuationPreglueOrdinaryReaderCorrectionBound` | `0d925b197590` | 5 | 1 | 1 |
| 9 | `NativeContinuationPreglueOrdinaryCentreCovariance` | `c494be513ba1` | 1 | 0 | 0 |
| 10 | `AmbientGlobal` | `4055a50f8988` | 2 | 0 | 0 |
| 11 | `AmbientOrdinaryGrowingOverlap` | `3e8e30a9983a` | 2 | 0 | 3 |
| 12 | `AmbientOrdinaryHalfStrip` | `6641b8d0f6c4` | 2 | 0 | 2 |
| 13 | `NativeContinuationPreglueOrdinaryHalfStripSymbol` | `a09470ac09e0` | 2 | 0 | 2 |

The full module paths, byte counts, complete hashes, direct edges and source-written declaration names are in `owner-inventory.json`. The new-owner reachability traversal gives exactly these 13, with no missing new edge. The 36 project imports at the boundary of this graph and its accepted post-base prerequisites all exist at immutable base `823065e09d10b0251c770b0f399ce9424fd15f50`.

The finite-readout branch is PreglueReadoutUniformJets → OrdinaryReadoutUniform → OffCentreReadout. The residual covariance branch is TubeHamiltonianResidualCovariance → SpatialTubeAmbientPairJet → OrdinaryAmbientJet → OrdinaryResidualCovariance → OrdinaryReaderCorrectionBound → CentreCovariance. OrdinaryAmbientJet also consumes OffCentreReadout. AmbientGlobal and GrowingOverlap → HalfStrip supply the two decay estimates. The target consumes CentreCovariance, AmbientGlobal and HalfStrip.

The as-written import closure does **not** require OffCentreActual, the older fixed-splice SpliceCovariance, ordinary ReadoutFrame/ReadoutCollars, ReadoutRegionalFrame, RecoveryBoundaryFrame or OrdinaryCutoffMaps. Those drafts are not silently included in this proposed gate.

## Already established source prerequisites

There are eight post-823 implementation prerequisites in the transitive graph:

- The six ordinary implementation owners from `0e2d5a7acaa1681f7e9e7fce921d92664c780691`: RegionalFiberDifferenceFirstJet, SpatialCoefficientFirstJetFiberBound, AmbientFirstJet, AmbientOrdinaryDifference, OrdinarySpliceRecovery and OrdinarySpliceCoefficients.
- The accepted residual-reader owner from `9542f87ad69dbb6f0f20b6dd91942af416216b9c`, SHA256 `075a90bbff26936d83f1c5dd3a01396aa72c98e134e0fafcd35a0acf374ef295`.
- The accepted retained geometry owner from `eef58a648dac0e91197484fffa725110bcd1be75`, SHA256 `301171a15a4c4636a5de6a2a760f764d7594961ad03bc12730ac7cf5785e420a`.

RegionalReadoutJets is already at base823 with SHA256 `a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d`. All direct pinned production files and the two additional ordinary transitive files have exact hashes in `prerequisite-pins.json`. This inventory binds source bytes; it relies on the separately established acceptance packets and does not repeat their receipt or mathematical-contract reviews.

In particular the minimal path into the geometry package is the one ReadoutGeometry owner. No unused selector, completed-equivalence, or derivative-conjugacy owner is added merely because it shared an earlier gate.

## Prospective exhaustive audit scope

The static source inventory contains **49 public heads: 37 theorem contracts and 12 definitions**, plus **10 private named theorem helpers** and **20 source-written local instances**. All twelve public definition bodies should be checked, because they define the actual readouts, ambient residual coefficient, nonlinear residual/jet inputs and reader corrections.

An actual-origin scan must include all generated owner declarations, the named local proper-space instances and anonymous Fact instances. The source inventory is not a prediction of the actual-origin count. No declaration may be dropped merely because it is private, generated or absent from the public head table.

A single initial gate would therefore have these 13 implementation roots plus an exhaustive audit root. The audit should retain the existing reviewed origin/import/fresh-source/axiom checks. This note does not create a contribution manifest, Lean audit, parser, controller or workflow. If previously accepted comparison owners are supplied from an accepted parent, the new gate can exclude them as newly owned roots only after recording that exact source/acceptance boundary.

## Concrete source-readiness qualifications

The public PreglueReadoutUniformJets source is SHA256 `5d3c8fea5d4273395d4b458f1d08c7355aec767d0fa6b9cd0b9a54cd5f31e8f4`, blob `b9621445873293cc150a35b5b0eb5bc76ec2cb82`. An older local snapshot had SHA256 `294d53f7…` and was not a public blob. It preceded the already-published typed projection and derivative-rewrite repairs. The old snapshot is excluded; the published bytes were recovered at immutable3c135 and independently matched at27f305. No source amendment was made here.

Historical elaboration migrations still need to be addressed in the research ancestors before their gate can be described as ready. The older uniform-reader owners contain unqualified strip domains, ambient captured sphere-model aliases, and short dependent retained-chart applications of patterns that have already produced real diagnostics in other owners. This is a source-level risk identification, not an assertion that these particular files have been compiled or that each occurrence fails. Any repair must preserve original parameters, proofs and witnesses, be separately pinned/reviewed, and regenerate the corresponding audit types.

The only use of PreglueReadoutUniformJets by OrdinaryReadoutUniform is its private compact-reader calculus helper. A future reviewed extraction of that already-proved helper could separate the ordinary branch from the unused continuation comparison declarations. No such extraction or import edit is included here, so the 13-owner count faithfully reflects the actual current imports.

This inventory makes no new mathematical theorem, no global inverse claim, no boundary-plane claim, no weighted translation-isometry claim, and no declaration that action #213 is complete.
