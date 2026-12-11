# HALF15 authored repair for the original HALF14 diagnostics

Status: source-only authored candidate. This is not an independent review or a compiler acceptance report. The workspace was offline throughout this repair; no Lean, Lake, Python, AST, shell, workflow or receipt-verifier execution is claimed.

## Exact failed input and original evidence

The production input is commit `324a7314be88d9224287095fc6effe04a01e5baf`, logical owner `JainFirst/Pairwise/NativeContinuationPreglueOrdinaryResidualCovariance.lean`, 20,000 bytes, SHA256 `e2f852bc00c7d1f4e5d4548d2c76b6a3c9d49708345919d0791ff442210234f1`, Git blob `a455ab770cd1eda84680fd9ae3b26d089d261791`. This directory preserves those complete bytes as `original.lean`.

The actual run is `48715617340/1`, job `149749276403`. Its complete original incremental diagnostic is 10,549 bytes, SHA256 `06d8c967b803cbc16bfd247769568eeba5346b9fbd525540eebb31be308d5e61`, Git blob `e4a3fad1e44c14d0d438db773d3e3ffa87c32108`. The same original diagnostic and binding were already durably recorded at `cce8a23a7f2c845b7d129cb791a28be15657ba02`, under `docs/validation/continuation-ordinary-halfstrip-symbol-6e96/failed-run-48715617340-attempt1/`.

The original log reports AmbientJet built without warnings and ResidualCovariance failed. It reports four error sites, at original lines 114, 196, 259 and 278, with two unused-simp warnings arising from the affine-jet proof at line 260. Nothing here claims that a failed or incremental run passed fresh validation. The complete job, archive and inherited inventory are not included.

## Candidate and exact scope

The candidate owner is 23,614 bytes, 412 LF, SHA256 `a2710cfabbb26563d92d4c6a505328266de102d72c60ec47adc1aa704ba53b5e`. `SUBSTITUTIONS.json` records five exact, once-only old/new blocks. Forward application recovers every candidate byte; reversing the five groups recovers every original byte.

All eight declaration headers are byte-identical: five public theorems, two public definitions and one private theorem. Both complete public definition bodies are byte-identical. The variable blocks, actual original C/W/P/K/shift/state, radii, assumptions, theorem conclusions, section instance commands, compiler options and budgets are unchanged. The existing private point-jet helper and its scoped DecidableEq omission are unchanged. No theorem, axiom, admission, inverse assumption or reader equality premise is added.

The one new import is `import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain`. This existing dependency defines the exact set predicate whose membership the original proof attempted to project. It is imported directly only to expose that definition for the derived conjunction.

### 1. Original line 114: typed inclusion and zero translation

The original final simplification left both the coercion of the smooth inclusion under mfderiv and the literal `z + (0,0)` unresolved. The repair derives the inclusion's function equality with the same two production lemmas already used in the built OffCentre owner. It states both derivative equalities as continuous linear maps from the fixed Fibre model to the fixed Ambient model before rewriting.

The exact zero-pair equality normalizes the obtained vertical-derivative equality. The actual `readout_vertical_tube_frame` theorem then identifies the readout on the inverse frame vector. The final frame cancellation is the explicit `apply_symm_apply` equality, passed through the unchanged readout by congrArg. No equality of unrelated ambient readouts is used.

### 2. Original line 196: local reader alias and dependent point rewrite

The original rewrite expanded a manifold derivative before exposing local N, and the resulting expression was not type-correct at the rewrite tactic's implicit transparency level. The repair first uses the already established finite vertical readbacks and an explicitly typed `N z = FO.toContinuousLinearMap.comp FP.symm.toContinuousLinearMap`, where FO and FP are the same two actual original frames.

The physical-point comparison is performed through the fixed codomain function `DIncl : Pt → Fibre →L[ℝ] Ambient`. The only point transport is `congrArg DIncl hPoint`. The ordinary vertical readback is exactly `mixedStageCompatibleCoreSpatialVertical_eq_tube`; the centre readback is exactly `readout_vertical_centre_frame`. Both frame cancellations use the actual continuous linear equivalences. This follows the now-built OffCentre proof's model and avoids rewriting hPoint inside a dependent tangent-space expression.

The forward variation still follows from this reverse variation and the existing actual two-reader inverse theorem. The original physical point, coordinate, shift and variation are retained.

### 3. Original lines 259–260: literal affine test field

The actual HasFDerivAt sum theorem returns a sum of functions, whereas the original pointJet simplification had already unfolded the affine field to a literal lambda. The repair gives the derivative an explicit `HasFDerivAt η ... z` type and uses the pinned `Pi.add_def` normalization once. It then rewrites the derivative while η is still named.

The two evaluations are changed to their literal scalar values at (1,0) and (0,1), and only elementary zero/one scalar identities are simplified. This derives the same arbitrary jet j; it does not specialize the value or drop either derivative component. The two unused original simp arguments are removed by replacing that proof, without changing a linter or warning gate.

### 4. Original line 278: actual domain membership

The existing `mem_coefficientDomain_of_tube` is still applied to the original C, its unchanged compact-tube equality, the literal shifted point and the original radius-ball membership. After exposing the actual domain definition, the proof changes its derived membership to the defining injectivity/conformance conjunction and takes its first component. Injectivity is proved from that existing geometric certificate, not introduced as a new assumption.

## Primary API verification

`STATIC-CHECKS.json` records complete public-file blob and SHA256 identities for the inspected inputs at the failed source commit. The decisive production sources were:

- The built `NativeContinuationPreglueOrdinaryOffCentreReadout.lean`: fixed FO/FP/DIncl, typed inclusion equality, congrArg of the actual physical-point equality, and both actual frame cancellations.
- `ContinuationPreglueResidual/Frame.lean`: full `readout_vertical_tube_frame` signature and proof.
- `ContinuationPreglueResidual/Norm.lean`: full `readout_vertical_centre_frame` signature and proof.
- `SpatialTubeAmbientPairJet.lean`: exact pointwise `vertical_ambientShift` statement, preserving the literal shift.
- `Comparison/Coefficients.lean`: `mem_coefficientDomain_of_tube` and its derivation from the canonical physical tube.
- `MixedStageCompatibleCoreSpatialCoefficientDomain.lean`: the exact injectivity and ambient-sphere membership conjunction.
- `CompactFiberDerivative.lean`: the finite derivative is fderiv composed with the vertical injection.

At pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `FDeriv/Add.lean` shows that HasFDerivAt.add returns `f + g`; `Algebra/Notation/Pi/Defs.lean` defines the generated additive `Pi.add_def` by rfl; and `ContinuousLinearMap/Basic.lean` defines smulRight and its application by rfl. These sources explain the explicit affine normalization without speculative derivative lemmas or deprecated zero-application aliases.

## Checks actually performed and remaining gate

Pure-JavaScript checks rehashed the original source and complete original diagnostic, checked all five once-only substitutions and exact inverse, compared all declaration headers and both definition bodies, and recorded the exact primary input pins. No native check or compiler run was available.

The next valid acceptance step is a reviewed production promotion followed by the unchanged complete twelve-root hosted build, strict fresh replay and exhaustive original audit. This repair may still expose further elaboration issues. The ordinary signed splice callers remain uncompiled research sources with this contribution in their prerequisite chain. The complete breaking sliced-inverse action remains Open.
