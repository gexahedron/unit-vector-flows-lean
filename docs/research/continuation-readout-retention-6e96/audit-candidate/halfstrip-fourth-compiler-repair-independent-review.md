# Independent review of the fourth half-strip compiler repair

Review date: 2026-12-10. Reviewer: evidence_review. Scope: exact source, original diagnostic and inspected production API review.

## Finding

**PASS for the final immutable source repair `c9e91740ee7d8ba7255d7e2e293b13a9de96ba6c`.** Both complete changed owners, the complete bounded delta, the actual original diagnostic and the relevant production identities were independently inspected. The repair preserves the intended original geometric data and finite readout expressions. No additional mathematical premise, desired estimate, inverse assumption, coefficient equality, radius reduction or replacement witness is introduced.

This is a source-only review. It does not claim Lean success, warning-free compilation, a completed fresh audit, receipt acceptance, a successful retry or proof of the full continuation sliced inverse. The host was offline; no compiler, parser invocation or cache action was performed. The full action remains Open.

The two new Spatial omissions affect PUBLIC auxiliary theorem telescopes. They remove precisely the compiler-reported unused class occurrences and therefore strengthen those statements. They are not private-only edits and are not described as preserving the old elaborated theorem types. Likewise, the explicit ActualFrames binders restore the intended same-object telescope at declarations that failed previously; this review does not equate the malformed earlier inferred types with the repaired types.

## Exact final source and predecessor

| Item | Exact identity |
| --- | --- |
| Final commit | `c9e91740ee7d8ba7255d7e2e293b13a9de96ba6c` |
| Final tree | `b4f19eb1cad2be445a5585d13c7c2421ecce0b76` |
| Direct parent | `03af23ae40047255d039c734ed2c040791de10a6` |
| Parent tree | `50a6e2f75ff0d51eecd1bd5c146f7e82181c6283` |

| Changed owner | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| `JainFirst/Floer/V4/PairExistence/SpatialTubeAmbientPairJet.lean` | 11,788 | `b6e60d610426ebe7ffc6f982475ad42aae7d3863c2d92b160b7948f73225b7fd` | `0dd337136e037bb0bae426d15124466a82bcb4c9` |
| `JainFirst/Pairwise/NativeContinuationPreglueOrdinaryOffCentreReadout.lean` | 21,496 | `a434cd20c10a9111ce807feec2bf2a7c811437b2323a72bd8af01ef9a26b1ebe` | `acc8067b53308e22737cd127abe5e9997f412837` |

The only other changed path is `docs/validation/continuation-ordinary-halfstrip-symbol-6e96/source-promotion/fourth-compiler-repair.json`, an added 6,233-byte diagnostic/provenance document, SHA-256 `9c36cfcab2f925cada3bfa654d1c1ab0cea9d38573a19b462c3155b7bba57046`, blob `6adabd2d6a98b56a185603e12b43416d3a0469b8`.

I checked the full GitHub comparison and independently traversed and rehashed all ten changed Git-tree pairs. Both methods give exactly two source modifications and this one added document. There is no hidden production, workflow, budget, manifest, audit or parser delta. The other nine implementation owners and the audit selected by the twelve-root contribution are unchanged.

The predecessor Spatial source is 11,678 bytes / SHA-256 `d636fb20709b01aa827545f33cabc35856c9beb19259cda0422724bd504130c7` / blob `96b61338e4d24a6a1cfa930143cffc7c2b6b3b48`. The predecessor OffCentre source is 20,622 bytes / SHA-256 `fdd9925c59f544d068f67b7d9e4bea23a48fd8a6661b98ede5733f30a6169a45` / blob `eb0be8654f76f7433dc948b3cb60d2e8ff56f179`.

[Final source comparison](https://github.com/gexahedron/unit-vector-flows-lean/compare/03af23ae40047255d039c734ed2c040791de10a6...c9e91740ee7d8ba7255d7e2e293b13a9de96ba6c).

## Original diagnostic binding

The failure being repaired is run `48671907073`, attempt 1, job `149599876479`, producer `ef9d1f761ed6f92912d4e9c28eb1ffbb1da59b41`, compiling source `03af23ae40047255d039c734ed2c040791de10a6`.

I fetched the complete decoded original job log independently: 173,941 UTF-8 bytes, SHA-256 `9d798bc71fcd496ac62dc483eb43c0550fa8468ae33101d9fa37c859b9f00e9d`. Removing only the Actions timestamp prefixes from the contiguous actual Lake output, beginning at Spatial's first build row and ending with `error: build failed`, recovers 14,524 bytes with SHA-256 `53745f5114114371edd47796cbfb177d6753e6ac316cd2a863ef75df690f5451`. That equals the original printed index's exact size and hash for `run/logs/incremental.log`.

The index itself binds this source and producer, run/attempt and push event. Its acceptance field explicitly says none. I used the full log and recovered incremental only for review; they are not exported in this report. No original ZIP extraction is claimed while the host is offline.

The actual output has 39 owned diagnostic headers: twelve warnings and twenty-seven errors. Its relevant findings are:

- Spatial's `horizontal_ambientShift` has unused section instances `[FiniteDimensional ℝ E]`, `[FiniteDimensional ℝ W]` and `[IsManifold I ∞ M]`.
- Spatial's `ambientShift_reader_frame` has only unused `[IsManifold I ∞ M]`.
- `NativeContinuationPreglueOrdinaryReadoutUniform` built in this same run. Its corrected explicit-model, fully qualified reader definitions provide an actual compiled precedent for the bounded OffCentre repair.
- OffCentre reports the textual C/W/shift/ξ/z arguments unused in its two reader declarations, then reports both reader names unknown. The ActualFrames declarations also lose C/centre/W and original G/φ/axes/u references, followed by dependent proof errors.
- The build fails before any fresh replay or completed package audit. No acceptance verifier was invoked on this failed packet.

The log does not establish a unique cause of the dropped reader declarations. The explicit-model and declaration-local-binder repair is a faithful elaboration hypothesis supported by the now-built analogous owner. It is not a claim that a particular asynchronous-elaboration or macro mechanism has been proven responsible.

## Exact change groups

### 1. Two scoped public unused-instance omissions

The final Spatial source differs from the parent only by these two scoped directives:

```lean
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem horizontal_ambientShift ...

omit [IsManifold I ∞ M] in
/-- The common-metric Gram reader ... -/
theorem ambientShift_reader_frame ...
```

The second directive is placed before its own documentation comment, following the conservative placement already used in earlier repairs. This placement is a source-syntax precaution, not an independently reproduced compiler failure.

All explicit theorem arguments, conclusions, proof bodies, definitions, imports and options in this owner are otherwise byte-identical. In particular, the full tube radius, translated physical point, horizontal and vertical derivatives, complex-structure term, original chord-vector-field term and nonzero zeroth residual remain. No unused-variable linter is disabled. The finite-dimensional assumptions needed by the Gram reader itself are retained there; only its actually reported unused manifold instance is omitted.

### 2. Original concrete model objects in the OffCentre ambient block

The ambient variable commands expand σ, Pt and Iₛ to their exact existing objects: `sphereProductForm (Dart E)`, `Dart E → UnitSphere` and `sphereProductModel (Dart E)`. The original graph, incidence equivalences, axes, strip datum, stage, endpoints, u, continuation datum, lower/upper tracks and both actual brane objects are retained. Local notation elsewhere is unchanged.

This is the same direct-model pattern used by the now-built Uniform owner. It does not introduce an extra manifold, brane, chart or validity hypothesis and does not change the mathematical model.

### 3. Preserve the two actual reader definitions

The two definitions receive their intended fully qualified root names and a `by exact` wrapper around the existing expression. Their explicit A, C, centre, W, shift, ξ and z arguments remain in the same order. The resulting intended public heads are the same names already required by the unchanged audit:

- `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryOffCentreToPreglueReadout`;
- `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToOrdinaryOffCentreReadout`.

I separately extracted both complete defining expressions. After removing only the new `by exact` wrapper, each is byte-identical to the corresponding original expression. Their normalized expression SHA-256 values are `9b8099790de91bf402cb278edf2bfe25da33557d8555ee3fcce56d7df6a95d4e` and `e07ce85d34640ba43ce28b76f06937d220218b0f7e98053ad1ada98244f62462`. In particular, ξ z remains the actual off-centre coordinate; it is not replaced by zero. The forward expression still composes the preglue Gram reader with the ordinary vertical derivative, and the reverse expression still composes the original ordinary Gram reader with the preglue vertical derivative.

### 4. Bind A/C/centre/W at the two ActualFrames declarations

The ambiguous ambient ActualFrames variable block is removed and its exact A, C, implicit centre and W arguments are inserted at each theorem declaration. Their original types keep G, φ, axes, u, δ and the same framed continuation data in scope. Existing call order remains `G φ axes u A C W shift ξ ...`.

The two theorem conclusions are still the literal opposite frame compositions and their two inverse identities. Their original assumptions remain the coordinate in the original C.tube radius ball and equality of the actual ordinary physical point with the actual preglue centre. No inverse or frame-comparison hypothesis is substituted for those assumptions.

### 5. Explicit Floer domains and local membership normalization

Exactly six bare closedStrip occurrences and two bare openStrip occurrences are qualified as the original Floer domains. The local hShift and hzShift proofs also explicitly change hq and hz to their second-coordinate interval membership before the existing affine-shift simplification. This is definitional normalization of the same hypotheses, with no enlarged or reduced geometric region.

The two local `change ... at` additions are classified as static propagation of the earlier observed Recovery/Spatial membership elaboration issue, not as new errors reported in the 486719 log. The regional theorem still fixes its auxiliary radius and positive B before every actual centre/W, source shift, displacement ξ and evaluation point. Its complete first-jet difference and absolute bounds remain unchanged.

### 6. Literal fibre-derivative and strip-map conversions

The final source directly imports all of CompactFiberDerivative and StripDomain so the exact existing bodies needed by the two conversions are available. These import-all additions expose existing production definitions; they add no new axiom or mathematical premise.

The pinned CompactFiberDerivative definition is exactly the derivative in the fibre slot:

```lean
fiberDerivative F p = (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ Z V)
```

The production `FixedCoefficients.readout_injective` and `readout_vertical_centre_frame` use this expanded fderiv-composition expression. In the forward frame proof, after the actual vertical and physical-point equalities and the centre-frame readback are rewritten, the Gram left-inverse theorem is applied to the explicit vector

```lean
W.tube.frame 0 z ((C.tube.tube_frame (z + (shift, 0)) (ξ z) hx).symm v).
```

This is exactly the vector in the current goal. The injectivity certificate comes from the same A and the same W.features_mem point. The new forward simplification includes both fiberDerivative and Floer.stripMap, so that `stripMap W.features z` and `W.features (stripParameter z.1, chordParameter z.2)` are the same displayed input. This addresses the analogous actual central-lane expression mismatch without changing the represented point.

The direct definition of `JainFirst.Floer.stripMap` lives in StripDomain, where it evaluates the compactified map at that literal pair of parameters. Strip.lean is a reexport file; using import-all on the actual defining owner avoids relying on private-body transitivity.

In the reverse hPre proof, both sides already use the same stripMap expression. Unfolding fiberDerivative and applying the genuine continuous-linear-equivalence cancellation converts the production centre-frame theorem into the required hPre equality. The subsequent original off-centre ordinary readout theorem and frame inverses remain unchanged.

These two conversions were not reached successfully in the failed ordinary run. Their justification is the inspected exact production API and the concrete corresponding central-lane visibility failure; they are recorded as bounded propagated repairs, not as ordinary diagnostic sites.

## Primary source identities

The following immutable input files were fetched in full and rehashed; their relevant declarations and imports were inspected. They are unchanged across the final source delta.

| Primary source | Bytes | SHA-256 | Git blob |
| --- | ---: | --- | --- |
| `JainFirst/Floer/V4/PairExistence/CompactFiberDerivative.lean` | 6001 | `09e11a45ae413acee780d969f027db5c453f8df8c6baac5bd8a7e30f4de0b31b` | `6d8ea24eef4b77515581e48c875278e8e5e57630` |
| `JainFirst/Unconditional/ContinuationPreglueResidual/Norm.lean` | 9823 | `c150b05b269ea0fcccf8d400fa6cfe314691117cf6c85fdbc59a5f00ee4843e9` | `bafc1b632c7de62f26a31bbc4e31422b508d63e8` |
| `JainFirst/Unconditional/ContinuationBreakingFrames/Interfaces.lean` | 38746 | `04f4bdb0a04c9dc6ab9d2c74dd3386af1197c75d10a0d850a31817c57d85aeee` | `211f77a8006aa61664a9e69bfe470d4b260bb789` |
| `JainFirst/Analysis/RegionalReadoutJets.lean` | 14909 | `a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d` | `bb6f6f06a9360c78a9463a12ff5582ef9e4790c3` |
| `JainFirst/Pairwise/CobordismFixedBoundaryAmbientLeftInverse.lean` | 6991 | `92c7bd01571ce259641a077d8a807567717feed6800fdd707c6c726542e55f8b` | `c2ca5b076d94d7df9248a962cf60188c1fe54422` |
| `JainFirst/Floer/StripDomain.lean` | 2554 | `838141116f23eb85b7ba97d6c3c346008fd9a7091818b65c5b822a1e88d22b93` | `62cb92abf9466078052440dff701bfe872ce5452` |
| `JainFirst/Pairwise/NativeContinuationPreglueOrdinaryReadoutUniform.lean` | 12197 | `c7fe8307bd250d161b04c49a017face758eea276e02e064be6d07bc490fc68ed` | `db1bda4a9da9e1eb86a759ac9667b56d3b51f532` |

[Compact fibre derivative](https://github.com/gexahedron/unit-vector-flows-lean/blob/c9e91740ee7d8ba7255d7e2e293b13a9de96ba6c/JainFirst/Floer/V4/PairExistence/CompactFiberDerivative.lean), [actual centre-frame readback](https://github.com/gexahedron/unit-vector-flows-lean/blob/c9e91740ee7d8ba7255d7e2e293b13a9de96ba6c/JainFirst/Unconditional/ContinuationPreglueResidual/Norm.lean), [fixed readout injectivity](https://github.com/gexahedron/unit-vector-flows-lean/blob/c9e91740ee7d8ba7255d7e2e293b13a9de96ba6c/JainFirst/Unconditional/ContinuationBreakingFrames/Interfaces.lean), [Gram left inverse](https://github.com/gexahedron/unit-vector-flows-lean/blob/c9e91740ee7d8ba7255d7e2e293b13a9de96ba6c/JainFirst/Pairwise/CobordismFixedBoundaryAmbientLeftInverse.lean), and [literal stripMap](https://github.com/gexahedron/unit-vector-flows-lean/blob/c9e91740ee7d8ba7255d7e2e293b13a9de96ba6c/JainFirst/Floer/StripDomain.lean).

## Mechanical reversals and audit scope

The disclosed substitutions reproduce the complete intermediate 20b and 449 sources from the original parent. Applying their inverses recovers every original byte. The final c9e OffCentre source differs from 449 by exactly the direct StripDomain import and the one forward Floer.stripMap simplification. The final Spatial source is byte-identical to corrected 449. Combining these forward and reverse checks binds the final two sources to the original 03af inputs without an undisclosed proof edit.

Earlier sibling candidates 20b59c8b and 44902bd1 are preserved as historical preparation. This PASS is bound to the final c9e sources and the hashes above, including all reviewed corrections.

The unchanged audit SHA-256 is `01b5a9df32c2ec3d20db47afc2a19fa12124c1511523e4ba0bf8a320cdc65f30`. I checked its thirteen required public rows for these two owners: Spatial's six theorems and two definitions, and OffCentre's three theorems and two definitions. Both strengthened Spatial auxiliaries are required public theorem contracts. Both reader definitions remain required public definition contracts whose bodies must be printed and reviewed. No required public, private, body or generated-origin check was removed.

The full twelve-root gate, manifest, parser, compiler options, heartbeat limits, comparison base and all other selected roots are unchanged by this source commit. The complete actual-origin and full-contract check must still run on the repaired bytes; none of its future counts or rendered types is inferred from this source review.

## Remaining validation

Root may use the exact final source and this bounded review to prepare the reviewed retry. Actual acceptance still requires the original successful compiler/fresh receipt packet, complete audit records and independent examination of the repaired full public types, reader definition bodies and every actual generated origin. This report supplies no substitute for those records.

No full job, archive, encoded archive, inherited inventory or full verifier output is included in this public review. Original failure provenance is represented by exact identities and the bounded findings above.
