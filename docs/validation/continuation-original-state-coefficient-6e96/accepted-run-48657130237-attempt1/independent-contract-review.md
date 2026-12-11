# Independent fresh acceptance review: original state coefficients

**Verdict: PASS for the exact four-root state-coefficient contribution at `212b991cad55c959696cb951dffb5c2d8814d8dd`, on hosted run `48657130237`, attempt 1.** This verdict combines original receipt consistency, independent terminal/run/source bindings, complete reading of the four actually elaborated public contracts, reading of all three implementation sources, and the exhaustive fresh actual-origin audit. It is scoped to these three implementations and their audit. The action `continuation-maps--breaking-sliced-inverse` remains **Open**.

Reviewer: `/root/evidence_review`. Review date: 2026-12-10. This review performed no Lean/Lake/compiler execution and no compiled-cache mutation. The Python invocation checks original text receipts and copied source bytes; it does not independently replay hosted compiler binaries or rehash the reported binary outputs/imports.

## 1. Exact source, run, and artifact binding

| Item | Exact identity |
|---|---|
| Repository | `gexahedron/unit-vector-flows-lean` |
| Proof source | `212b991cad55c959696cb951dffb5c2d8814d8dd` |
| Proof tree | `bb8457930d827c6494f83ba2f68b065ab8ee0427` |
| Direct proof parent | `58660df2188b0ef69a0ad485ddec3510d3102bff` |
| Contribution comparison base | `eef58a648dac0e91197484fffa725110bcd1be75` |
| Workflow producer | `fccbd3b4e301e024315870a912924b726315eca2` |
| Producer tree | `3fcafa96ebb7c2cafff5d4cb37dd6612ef53f678` |
| Producer direct parent | `9257770868c509cb9eaedd96d6072eaf3bf0e241` |
| Workflow path | `.github/workflows/original-state-coefficient-reviewed-cache-6e96.yml` |
| Workflow blob | `73999a4875297bc6d01b9782bb1d327ca3209bbb` |
| Workflow SHA256 / length | `be06027ab1bd5e5653649655152abac1d0ff55bb44b7020d1629f4459cb97c5b` / 25,578 bytes |
| Actual run / attempt / job | `48657130237` / `1` / `149547887371` |
| Trigger | `push` on `validation/continuation-original-state-coefficient-repair2-6e96` |
| Original readable artifact | `16461567432`, `original-state-coefficient-readable-1` |
| Original readable ZIP | 1,874,450 bytes / `87aa3b66d72ffb04b55d610204d2b9db16f63e4f3a89a3062f95a3d3c53cf228` |
| Original member inventory | 20 members: 19 indexed originals plus `index.json` |
| Actual consumer record | `.lean-ci/runs/1796940230427849977` |
| Original complete job log | 301,018 bytes / `c51efbb6fb3c4910b1cfdbc1059bd3864d71c030b49c4092556a53dad7df680c` |

I fetched the immutable proof and controller commit metadata independently and confirmed both direct parents and trees. I fetched the entire public workflow at the controller commit and compared it byte-for-byte with the packet's workflow. I separately fetched the actual attempt, its jobs, and run artifact list: the same producer, branch, workflow path, attempt, job, readable-artifact length and digest all agree. The terminal run and job both report success. Every step 1–19, including producer authentication, archive authentication, full restore, consumer admission, locked-package restoration, build/fresh checks, readable collection/upload, and checkpoint preservation/packaging/upload, succeeded. Job cleanup also completed.

Primary links: [proof source](https://github.com/gexahedron/unit-vector-flows-lean/commit/212b991cad55c959696cb951dffb5c2d8814d8dd), [immutable controller](https://github.com/gexahedron/unit-vector-flows-lean/commit/fccbd3b4e301e024315870a912924b726315eca2), [actual hosted run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48657130237), [actual job](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48657130237/job/149547887371).

The original job log was rehashed locally. Independently removing only the GitHub timestamp prefixes between each unique printed BEGIN/END pair reconstructs the packet's plan, summary, strict-results, and full fresh module audit exactly, including their original line endings. The original full log remains local. This report does not publish it or an archive.

## 2. Immutable inputs and unchanged review tooling

The four roots and all 13 source/control/parser/manifest pins were checked by the unchanged reviewed wrapper through exact-source `git show` with lazy fetching disabled. The source-object restoration report records eight OID-checked inserted objects; this is explicit reconstruction from authenticated public objects, not an assertion of raw-object transfer. No ref, index, configuration, shallow metadata, or compiled cache was modified by the reviewer.

| Copied source or package input | Bytes | SHA256 |
|---|---:|---|
| `JainFirst/Analysis/SpatialCoefficientFirstJetLp.lean` | 8,049 | `9a8f3532237e384992e33251650b3a9aebe173dbc4516cdb332c890f78044191` |
| `JainFirst/Pairwise/NativeFramedSectionCentreCoefficient.lean` | 3,950 | `1d016ea0cfa1918ccfc1963231cdc807eaad0ed5fa5936f0c7a7c4bcc3fe4066` |
| `JainFirst/Pairwise/NativeRetainedContinuationStateCoefficient.lean` | 6,940 | `9bac3ef3f4cee6ff09f5bfb893503eefbdb9cd8aabf5223cddeaa9bd83998dde` |
| `JainFirst/Pairwise/NativeStateCoefficientAudit.lean` | 22,627 | `1ccd6bb55a12edcc16bc844fc82ce4b35448a16f756e1c27a7d4cf148d3cb6eb` |
| `ci/lean/contributions/continuation-original-state-coefficient-20261210-6e96.json` | 337 | `2402f953730a5406d993f658bb53ad6a1f78b4837535756bfe0dba01266d8ed1` |
| `docs/validation/continuation-original-state-coefficient-6e96/verify_original_state_coefficient_audit_records.py` | 16,020 | `5a0f2c4bb0f49d767f0f2526ff39ab4ea240cb9080d11cb546612b8b57a5e023` |

The remaining seven immutable control/configuration pins are:

| Path | SHA256 |
|---|---|
| `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| `tools/lean/local_ci.py` | `860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28` |
| `tools/lean/lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |
| `lake-manifest.json` | `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d` |
| `.github/workflows/lean-ci.yml` | `1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45` |

The approved actual-run wrapper is `294ab1338f97f1412b73e56a1569c50595aa9ab3d379161cd658733dd26b71af` (15,431 bytes). The exact adjacent audit parser is `5a0f2c4bb0f49d767f0f2526ff39ab4ea240cb9080d11cb546612b8b57a5e023` (16,020 bytes). Root's prior independent specialization review is `b95a774f1ab23037d4ec06f2ad8e283da81835010f5d06c746a2e04fe148fa16`. Neither script was edited for this execution.

I ran this exact invocation independently, with `GIT_NO_LAZY_FETCH=1` and `PYTHONDONTWRITEBYTECODE=1`:

```sh
python3 /tmp/jain-6e96-state-repair2-readable-review-candidate/verify-hosted-original-state-coefficient-readable-212b991c-48657130237.py \
  --packet /tmp/jain-6e96-readable-review/state-coefficient-run-48657130237-attempt1 \
  --git-repo /workspace/library-files/jain-6e96-recovery/repo \
  --audit-parser /tmp/jain-6e96-state-repair2-readable-review-candidate/verify_original_state_coefficient_audit_records.py
```

Exit status was zero, with empty stderr. My exact stdout is 41,778 bytes, SHA256 `43d3a596427a0575d9c0a85ee0a04c2d0d329589ab255b5e99b7685bc86966cf`, byte-identical to `/root/compile_monitor`'s independent invocation. The complete outputs remain local. Their common result authenticates the original small ZIP and every copied member; binds all four fresh roots and 19 indexed originals; and checks consistency of 39,429 inherited namespace mappings and 147 distinct recorded import receipts. Those numbers are derived from the actual records, not assumed from a prospective inventory.

The verifier deliberately returns a receipt-consistency verdict requiring mathematical review. Sections 4–6 below supply that separate review. Neither execution is an independent replay of the opaque hosted binaries.

## 3. Actual fresh compiler evidence

The original summary reports `strict-roots-passed-review-required`, exit 0, after 74.22862482070923 seconds. It retains `acceptance: none`, which is the compiler driver's status before independent review; the driver has not been edited to claim mathematical acceptance. The contribution uses the singular action `continuation-maps--breaking-sliced-inverse`, comparison base `eef58a6`, exactly four roots, and exactly `NativeStateCoefficientAudit` as its audit. `whole_project` is false.

The compiler receipt is Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Linux x86_64, SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`. All four fresh commands retain `-DwarningAsError=true`, `-j1`, and `-M10000`. Each records exit 0, `status: passed`, stable inputs, the exact source hash, and fresh output/import hashes. The three implementation fresh logs are empty; the fresh audit log is the full 26,680-byte record reviewed here.

| Fresh root | Result | Stable inputs | Seconds | Recorded imports | Fresh `.olean` SHA256 |
|---|---|---|---:|---:|---|
| `JainFirst.Analysis.SpatialCoefficientFirstJetLp` | passed, exit 0 | true | 5.357962 | 58 | `1b6ccc163cebf1362e075d3407d811ec36f577cae5cb270d1beda62b5247a12d` |
| `JainFirst.Pairwise.NativeFramedSectionCentreCoefficient` | passed, exit 0 | true | 4.401085 | 38 | `496b8ef1c49454698f56b84ebbc1b88f0ae191af275982232aa4e7fff238dc56` |
| `JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient` | passed, exit 0 | true | 5.840168 | 77 | `76f29d0d225ec381e85f2710825c6161837cab1fc45579e7efc188e616805af0` |
| `JainFirst.Pairwise.NativeStateCoefficientAudit` | passed, exit 0 | true | 5.560350 | 30 | `5b1c737cca30ed67756cdbbdbeb814f5c47adbced9e28957b3533ca6a7cbc238` |

Original text-record identities:

| Record | Bytes | SHA256 |
|---|---:|---|
| `index.json` | 3,997 | `052f112325eaa38473197d85afc6f025d8c5cec249f2196bde9193392c4795b1` |
| `run/plan.json` | 2,197 | `46d2403e6606e717f047ee6c5c6cf3e6b4f78e81f4ea5cf6129b7911a96dd32e` |
| `run/summary.json` | 3,254 | `4e5a8dea3192a81d6edeabffc8e15481e606ecdea96816677e3473378fe5412a` |
| `run/strict-results.json` | 58,858 | `48a0a69546d8aa721f2b2636fdeee7dc05529f5d8da4a1498505a28740394f12` |
| `run/logs/fresh-driver.log` | 29,155 | `6d307a872c2025e7ac8171a9a942330cd057ebde6110458a1e6a6b308033ffda` |
| `run/logs/JainFirst.Pairwise.NativeStateCoefficientAudit.log` | 26,680 | `f51b3f7e2e776403b84d87447721a441af63337dee391a9452b1f98d735efead` |

The strict inherited inventory was read and checked locally by the unchanged verifier; its SHA256 is `1869dc96e281f02a752e6cd868a83ef237bdd449fd3709dded6ceb8e9a53f21e`. It is not included in this report or a proposed public evidence export. The original complete successful job log agrees with the selected printed originals. Incremental build output is not being substituted for any fresh root or fresh audit.

## 4. Full mathematical contract and source-body review

### 4.1 Generic four-term essentially bounded symbol

`JainFirst.Analysis.exists_spatialCoefficientFirstJet_lp` retains normed real spaces `Z` and `E` with their actual `ProperSpace` hypotheses; the original bounded background; its original open domain and closure-of-range inclusion; the original radius; the supplied principal and zeroth coefficient functions smooth on that domain times the radius ball; and the actual bounded coordinate state. The state is smooth on **`JainFirst.Floer.closedStrip`**, has the strict margin `‖ξ‖ < radius`, and comes with a bound on its actual whole-closed-strip derivative. These are explicit input hypotheses. No pre-existing bounded-symbol or desired completed-operator premise is used.

The body forms the compact set `closure (range background) × closedBall 0 ‖ξ‖`. The strict margin places this compact set inside the original coefficient domain. It bounds the principal coefficient and both derivatives there, while keeping the actual transverse state derivative `tx(z) = fderivWithin ξ closedStrip z (0,1)`. The zeroth linear field is the sum of the derivative of the principal coefficient applied to the value direction and then to `tx`, and the fibre derivative of the zeroth coefficient. `exists_stripCRJetCoefficient_lp` packages these into an L∞ full-jet coefficient.

Thus the raw value and two derivative slots retain all four terms: longitudinal derivative; principal coefficient on transverse variation; derivative of the principal coefficient on value variation acting on the actual transverse state derivative; and derivative of the zeroth coefficient on value variation. The proof does not replace the actual `tx` by zero. Its fibre chain rule is at the explicit point `ξ z`, with the actual inner fibre map `y ↦ (background z, y)`. The function whose derivative is taken is the supplied coefficient function, not a replacement coordinate model.

### 4.2 The original retained state's coordinate derivative bound

`RetainedReadoutAt.coordinate_firstJet_bound` has declaration-local original `C` and dependent `x : StripW1p δ C.planes 4`, and the full originally indexed `g : RetainedReadoutAt incl C x`. The fresh type retains the original manifold/model, embedding, family, weight, endpoint data and both branes. The conclusion is a bound on the actual derivative of **`C.tube.fullBoundedValue x`** throughout the original closed strip.

The source derives this from `g.exists_compact_domain`, the same chart's feature derivative bound, the same state's physical readout derivative bound, and the genuine vertical left inverse in `RegionalReadoutJets.exists_readout_coordinate_deriv_bound`. It does not posit the desired coordinate derivative estimate, choose a new chart or state, shrink the original tube radius, or change the strip weight or plane field.

### 4.3 The full actual state derivative at every retained parameter

`RetainedReadoutAt.exists_stateCoefficient` keeps the same `C`, `x`, and `g`, explicitly assumes `0 ≤ δ`, and then quantifies **over every actual `a : HilbertParameters` before choosing `N`**. It obtains an L∞ symbol from the preceding generic theorem with `C.coefficients.background`, the original coefficient domain and tube radius, the two literal families `p ↦ C.coefficients.principal (a,p)` and `p ↦ C.coefficients.zeroth (a,p)`, the actual full bounded value of `x`, `g.coordinate_smooth`, and `g.strictMargin`.

Its first conclusion is the complete raw four-term coefficient AE, including `fderivWithin` of the actual state. Its second conclusion is the literal partial state derivative

```lean
fderiv ℝ (fun q : StripW1p δ C.planes 4 ↦ C.sectionMap (q, a)) x
  = stripJetOperator δ C.planes 4 N
```

The derivative equality uses the existing `retainedContinuation_state_fderiv_ae` on the core belonging to this same `g`, the actual coordinate weak derivative theorem, and the completed `stripJetOperator` representation. The declared hypothesis `0 ≤ δ` is used for that actual coordinate-weak-derivative identification. Neither `a` nor `x` is specialized to zero, and no native solution premise is added.

The third conclusion is the pure longitudinal-slot identity `N z (0,v,0)=v` AE for every `v`. At this raw jet, the value input into the coefficient derivatives is the zero pair, so the resulting continuous linear map is zero even though the actual transverse state derivative remains arbitrary. The explicit pair-zero simplification in the accepted repair establishes exactly this fact; it introduces no assertion that the actual state derivative vanishes.

### 4.4 The actual framed section's centre derivative

`FramedSectionAt.exists_centreCoefficient` is generic over the original framed section `W`, its original continuation datum, weight, plane fields, branes, endpoints, coefficient family and physical centre. The original properness assumptions remain present. It produces an L∞ coefficient AE equal to the literal full centre jet `spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0`, proves

```lean
fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L
```

and gives the pure longitudinal-slot identity. The proof uses the actual `W.hasFDerivAt_sectionMap_zero` and the same tube's spatial linearization. The preglue offset in the original section is differentiated as a constant; it is never assumed to vanish. In particular, the conclusion does not assume that the preglue solves the nonlinear equation. The zeroth derivative remains the derivative of the actual frozen coefficient expression, including its moving-frame contribution.

### 4.5 Repair history and original objects

The first observed compiler repair made the fibre composition's point and inner map explicit. The second imported the original private interior-neighborhood helper through `import all JainFirst.Native.BlockF2ClosedCore` and supplied the explicit zero-pair equality for the pure longitudinal slot. The previously reviewed declaration-local retained-state binders and explicit original indices remain intact. The accepted source hashes are exactly these reviewed versions. No theorem premise was replaced by a desired symbol, inverse, coefficient equality, or vanishing-residual certificate. The historical “UNCOMPILED RESEARCH CANDIDATE” comments remain in these frozen source bytes; the successful receipts bound here establish their present scoped compiler status without silently changing those bytes.

## 5. Exhaustive fresh actual-origin audit

The fresh audit is the exact reviewed `1ccd6bb5…` source with parser `5a0f2c4b…`. Its direct owner imports, actual compiler module-origin lookup, exact four public declaration names/kinds, closed full types, stored-body checks, private visibility and recursive allowed-axiom checks remain active. It scans the actual imported environment rather than treating declaration names or namespace prefixes as ownership. It rejects unresolved/free variables, unsafe or partial declarations, new axioms, missing stored bodies, and recursive axioms outside `{propext, Classical.choice, Quot.sound}`.

| Actual owner | Declarations | Private | Exported | Required public theorems | Stored bodies checked |
|---|---:|---:|---:|---:|---:|
| `JainFirst.Analysis.SpatialCoefficientFirstJetLp` | 6 | 5 | 1 | 1 | 6 |
| `JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient` | 15 | 9 | 6 | 2 | 15 |
| `JainFirst.Pairwise.NativeFramedSectionCentreCoefficient` | 8 | 6 | 2 | 1 | 8 |
| **Total** | **29** | **20** | **9** | **4** | **29** |

The actual kinds are 10 theorems and 19 definitions. There are zero explicit private theorem contracts, zero public definition-body contracts, and zero structure/field/constructor/recursor contracts in this package. This is not an exemption for generated declarations: all 29 stored bodies and all 29 types are checked. The extra exported origins include the two local `Fact` proofs, the retained properness proofs, and `JainFirst.Analysis.spatialCoefficientFirstJet.eq_1`. The latter is deliberately counted at its actual compiler origin in the retained-state owner, even though its namespace differs. Notation and macro declarations are included in the private-origin buckets. Every row has `type_closed=true`, `stored_body_checked=true`, `unsafe=false`, `partial=false`, and either no axioms or exactly the allowed standard set.

The following table binds every actual-origin row. `T/B` are the actual type/body fingerprints, not substitute source hashes. Every listed row was read and checked against the exhaustive totals.

| Actual owner | Full actual declaration name | Kind / visibility | T / B |
|---|---|---|---|
| `SpatialCoefficientFirstJetLp` | `_private.JainFirst.Analysis.SpatialCoefficientFirstJetLp.0.JainFirst.Analysis.exists_spatialCoefficientFirstJet_lp._abel_1_1` | theorem, private | 2158895309 / 1246065102 |
| `SpatialCoefficientFirstJetLp` | `JainFirst.Analysis.exists_spatialCoefficientFirstJet_lp` | theorem, exported; required public | 4186377874 / 3376028646 |
| `SpatialCoefficientFirstJetLp` | `_private.JainFirst.Analysis.SpatialCoefficientFirstJetLp.0.JainFirst.Analysis._aux_JainFirst_Analysis_SpatialCoefficientFirstJetLp___macroRules__private_JainFirst_Analysis_SpatialCoefficientFirstJetLp_0_JainFirst_Analysis_termPoint_1` | definition, private | 407006920 / 1512544479 |
| `SpatialCoefficientFirstJetLp` | `_private.JainFirst.Analysis.SpatialCoefficientFirstJetLp.0.JainFirst.Analysis.termPoint` | definition, private | 1560175301 / 522480530 |
| `SpatialCoefficientFirstJetLp` | `_private.JainFirst.Analysis.SpatialCoefficientFirstJetLp.0.JainFirst.Analysis.termν` | definition, private | 1560175301 / 1294942265 |
| `SpatialCoefficientFirstJetLp` | `_private.JainFirst.Analysis.SpatialCoefficientFirstJetLp.0.JainFirst.Analysis._aux_JainFirst_Analysis_SpatialCoefficientFirstJetLp___macroRules__private_JainFirst_Analysis_SpatialCoefficientFirstJetLp_0_JainFirst_Analysis_termν_1` | definition, private | 407006920 / 3449599377 |
| `NativeRetainedContinuationStateCoefficient` | `_private.JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient.0.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.termChart` | definition, private | 1560175301 / 399583717 |
| `NativeRetainedContinuationStateCoefficient` | `_private.JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient.0.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.termν` | definition, private | 1560175301 / 3068314611 |
| `NativeRetainedContinuationStateCoefficient` | `_private.JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient.0.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft._aux_JainFirst_Pairwise_NativeRetainedContinuationStateCoefficient___unexpand_JainFirst_Pairwise_NativeSelectedContinuationRegularity_RetainedNativeChart_1` | definition, private | 4242366553 / 218021982 |
| `NativeRetainedContinuationStateCoefficient` | `_private.JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient.0.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft._aux_JainFirst_Pairwise_NativeRetainedContinuationStateCoefficient___macroRules__private_JainFirst_Pairwise_NativeRetainedContinuationStateCoefficient_0_JainFirst_Pairwise_NativeSelectedContinuationReadoutDraft_termPoint_1` | definition, private | 407006920 / 810658468 |
| `NativeRetainedContinuationStateCoefficient` | `_private.JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient.0.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.termPoint` | definition, private | 1560175301 / 113329927 |
| `NativeRetainedContinuationStateCoefficient` | `_private.JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient.0.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft._aux_JainFirst_Pairwise_NativeRetainedContinuationStateCoefficient___macroRules__private_JainFirst_Pairwise_NativeRetainedContinuationStateCoefficient_0_JainFirst_Pairwise_NativeSelectedContinuationReadoutDraft_termν_1` | definition, private | 407006920 / 1555144228 |
| `NativeRetainedContinuationStateCoefficient` | `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.instFactLeENNRealOfNat_jainFirst_1` | theorem, exported | 3394113334 / 271671381 |
| `NativeRetainedContinuationStateCoefficient` | `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.coordinate_firstJet_bound` | theorem, exported; required public | 4191623797 / 2779128639 |
| `NativeRetainedContinuationStateCoefficient` | `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.stateCoefficientJetProper` | theorem, exported | 2782372749 / 128140706 |
| `NativeRetainedContinuationStateCoefficient` | `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.stateCoefficientFibreProper` | theorem, exported | 2490063227 / 523351707 |
| `NativeRetainedContinuationStateCoefficient` | `_private.JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient.0.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft._aux_JainFirst_Pairwise_NativeRetainedContinuationStateCoefficient___macroRules__private_JainFirst_Pairwise_NativeRetainedContinuationStateCoefficient_0_JainFirst_Pairwise_NativeSelectedContinuationReadoutDraft_termJet_1` | definition, private | 407006920 / 1907172801 |
| `NativeRetainedContinuationStateCoefficient` | `_private.JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient.0.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft._aux_JainFirst_Pairwise_NativeRetainedContinuationStateCoefficient___macroRules__private_JainFirst_Pairwise_NativeRetainedContinuationStateCoefficient_0_JainFirst_Pairwise_NativeSelectedContinuationReadoutDraft_termChart_1` | definition, private | 407006920 / 1310061371 |
| `NativeRetainedContinuationStateCoefficient` | `JainFirst.Analysis.spatialCoefficientFirstJet.eq_1` | theorem, exported | 2939555087 / 178821504 |
| `NativeRetainedContinuationStateCoefficient` | `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.exists_stateCoefficient` | theorem, exported; required public | 3982957918 / 1763680312 |
| `NativeRetainedContinuationStateCoefficient` | `_private.JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient.0.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.termJet` | definition, private | 1560175301 / 1476917010 |
| `NativeFramedSectionCentreCoefficient` | `_private.JainFirst.Pairwise.NativeFramedSectionCentreCoefficient.0.JainFirst.Unconditional.ContinuationBreakingFrames._aux_JainFirst_Pairwise_NativeFramedSectionCentreCoefficient___macroRules__private_JainFirst_Pairwise_NativeFramedSectionCentreCoefficient_0_JainFirst_Unconditional_ContinuationBreakingFrames_termν_1` | definition, private | 407006920 / 1894317361 |
| `NativeFramedSectionCentreCoefficient` | `_private.JainFirst.Pairwise.NativeFramedSectionCentreCoefficient.0.JainFirst.Unconditional.ContinuationBreakingFrames._aux_JainFirst_Pairwise_NativeFramedSectionCentreCoefficient___macroRules__private_JainFirst_Pairwise_NativeFramedSectionCentreCoefficient_0_JainFirst_Unconditional_ContinuationBreakingFrames_termPoint_1` | definition, private | 407006920 / 1661031745 |
| `NativeFramedSectionCentreCoefficient` | `JainFirst.Unconditional.ContinuationBreakingFrames.instFactLeENNRealOfNat_jainFirst_2` | theorem, exported | 3394113334 / 271671381 |
| `NativeFramedSectionCentreCoefficient` | `_private.JainFirst.Pairwise.NativeFramedSectionCentreCoefficient.0.JainFirst.Unconditional.ContinuationBreakingFrames.termν` | definition, private | 1560175301 / 2637938973 |
| `NativeFramedSectionCentreCoefficient` | `_private.JainFirst.Pairwise.NativeFramedSectionCentreCoefficient.0.JainFirst.Unconditional.ContinuationBreakingFrames.termSquare` | definition, private | 1560175301 / 990957335 |
| `NativeFramedSectionCentreCoefficient` | `JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.exists_centreCoefficient` | theorem, exported; required public | 643749045 / 348058995 |
| `NativeFramedSectionCentreCoefficient` | `_private.JainFirst.Pairwise.NativeFramedSectionCentreCoefficient.0.JainFirst.Unconditional.ContinuationBreakingFrames.termPoint` | definition, private | 1560175301 / 914844707 |
| `NativeFramedSectionCentreCoefficient` | `_private.JainFirst.Pairwise.NativeFramedSectionCentreCoefficient.0.JainFirst.Unconditional.ContinuationBreakingFrames._aux_JainFirst_Pairwise_NativeFramedSectionCentreCoefficient___macroRules__private_JainFirst_Pairwise_NativeFramedSectionCentreCoefficient_0_JainFirst_Unconditional_ContinuationBreakingFrames_termSquare_1` | definition, private | 407006920 / 3519166612 |

## 6. Complete actual public types

These are the complete rendered PUBLIC records read from the original fresh module audit, copied without ellipses or replacement parameters. All four are theorem declarations with no universe-level parameters; the source/API assessment above refers to these actual types.

### `JainFirst.Analysis.exists_spatialCoefficientFirstJet_lp`

Actual owner: `JainFirst.Analysis.SpatialCoefficientFirstJetLp`. Type fingerprint: `4186377874`.

```lean
∀ {Z E : Type} [inst : NormedAddCommGroup Z] [inst_1 : NormedSpace ℝ Z] [ProperSpace Z] [inst_3 : NormedAddCommGroup E] [inst_4 : NormedSpace ℝ E] [ProperSpace E] (background : BoundedContinuousFunction (ℝ × ℝ) Z) (U : Set Z), IsOpen U → ∀ (radius : ℝ), closure (Set.range ⇑background) ⊆ U → ∀ (G : Z × E → E →L[ℝ] E) (F : Z × E → E), ContDiffOn ℝ (↑⊤) G (U ×ˢ Metric.ball 0 radius) → ContDiffOn ℝ (↑⊤) F (U ×ˢ Metric.ball 0 radius) → ∀ (ξ : BoundedContinuousFunction (ℝ × ℝ) E), ContDiffOn ℝ (↑⊤) (fun (z : ℝ × ℝ) => ξ z) JainFirst.Floer.closedStrip → ‖ξ‖ < radius → ∀ (B : ℝ), 0 ≤ B → (∀ z ∈ JainFirst.Floer.closedStrip, ‖fderivWithin ℝ (fun (q : ℝ × ℝ) => ξ q) JainFirst.Floer.closedStrip z‖ ≤ B) → ∃ (A : ↥(MeasureTheory.Lp (E × E × E →L[ℝ] E) ⊤ (MeasureTheory.volume.restrict JainFirst.Floer.openStrip))), ∀ᵐ (z : ℝ × ℝ) ∂MeasureTheory.volume.restrict JainFirst.Floer.openStrip, ∀ (j : E × E × E), (↑↑A z) j = JainFirst.Analysis.spatialCoefficientFirstJet G F (background z) (ξ z) ((fderivWithin ℝ (fun (q : ℝ × ℝ) => ξ q) JainFirst.Floer.closedStrip z) (0, 1)) j
```

### `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.coordinate_firstJet_bound`

Actual owner: `JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient`. Type fingerprint: `4191623797`.

```lean
∀ {E A X H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : NormedAddCommGroup A] [inst_4 : NormedSpace ℝ A] [FiniteDimensional ℝ A] [inst_6 : NormedAddCommGroup X] [inst_7 : NormedSpace ℝ X] [inst_8 : FiniteDimensional ℝ X] [inst_9 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_10 : MetricSpace M] [inst_11 : ChartedSpace H M] [inst_12 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D₀ : JainFirst.Floer.ContinuationData form} {Pminus Pplus : JainFirst.Floer.StripData form} {O K : Set M} {family : JainFirst.Unconditional.ContinuationData.AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ A) (↑⊤) M A} {C : JainFirst.Pairwise.NativeSelectedContinuationRegularity.RetainedNativeChart family δ lower upper lowerBrane upperBrane input output} {x : ↥(JainFirst.NativeInterface.V2.StripW1p δ C.planes 4)} (g : JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt incl C x), ∃ B ≥ 0, ∀ z ∈ JainFirst.Floer.closedStrip, ‖fderivWithin ℝ (fun (q : ℝ × ℝ) => (C.tube.fullBoundedValue x) q) JainFirst.Floer.closedStrip z‖ ≤ B
```

### `JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt.exists_stateCoefficient`

Actual owner: `JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient`. Type fingerprint: `3982957918`.

```lean
∀ {E A X H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : FiniteDimensional ℝ E] [inst_3 : NormedAddCommGroup A] [inst_4 : NormedSpace ℝ A] [FiniteDimensional ℝ A] [inst_6 : NormedAddCommGroup X] [inst_7 : NormedSpace ℝ X] [inst_8 : FiniteDimensional ℝ X] [inst_9 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_10 : MetricSpace M] [inst_11 : ChartedSpace H M] [inst_12 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D₀ : JainFirst.Floer.ContinuationData form} {Pminus Pplus : JainFirst.Floer.StripData form} {O K : Set M} {family : JainFirst.Unconditional.ContinuationData.AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ A) (↑⊤) M A} {C : JainFirst.Pairwise.NativeSelectedContinuationRegularity.RetainedNativeChart family δ lower upper lowerBrane upperBrane input output} {x : ↥(JainFirst.NativeInterface.V2.StripW1p δ C.planes 4)} (g : JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.RetainedReadoutAt incl C x), 0 ≤ δ → ∀ (a : ↥JainFirst.Analysis.HilbertParameters), ∃ (N : ↥(MeasureTheory.Lp (E × E × E →L[ℝ] E) ⊤ (MeasureTheory.volume.restrict JainFirst.Floer.openStrip))), (∀ᵐ (z : ℝ × ℝ) ∂MeasureTheory.volume.restrict JainFirst.Floer.openStrip, ∀ (j : E × E × E), (↑↑N z) j = JainFirst.Analysis.spatialCoefficientFirstJet (fun (p : (X × (ℝ × ℝ →L[ℝ] X)) × E) => C.coefficients.principal (a, p)) (fun (p : (X × (ℝ × ℝ →L[ℝ] X)) × E) => C.coefficients.zeroth (a, p)) (C.coefficients.background z) ((C.tube.fullBoundedValue x) z) ((fderivWithin ℝ (fun (q : ℝ × ℝ) => (C.tube.fullBoundedValue x) q) JainFirst.Floer.closedStrip z) (0, 1)) j) ∧ fderiv ℝ (fun (q : ↥(JainFirst.NativeInterface.V2.StripW1p δ C.planes 4)) => C.sectionMap (q, a)) x = JainFirst.Native.StripAnalysis.stripJetOperator δ C.planes 4 N ∧ ∀ᵐ (z : ℝ × ℝ) ∂MeasureTheory.volume.restrict JainFirst.Floer.openStrip, ∀ (v : E), (↑↑N z) (0, v, 0) = v
```

### `JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt.exists_centreCoefficient`

Actual owner: `JainFirst.Pairwise.NativeFramedSectionCentreCoefficient`. Type fingerprint: `643749045`.

```lean
∀ {E H M Amb F : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : ProperSpace E] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {A : JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients incl F} {centre : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} (W : JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre), ∃ (L : ↥(MeasureTheory.Lp (E × E × E →L[ℝ] E) ⊤ (MeasureTheory.volume.restrict JainFirst.Floer.openStrip))), (∀ᵐ (z : ℝ × ℝ) ∂MeasureTheory.volume.restrict JainFirst.Floer.openStrip, ∀ (j : E × E × E), (↑↑L z) j = JainFirst.Analysis.spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0 j) ∧ fderiv ℝ W.sectionMap 0 = JainFirst.Native.StripAnalysis.stripJetOperator δ W.planes 4 L ∧ ∀ᵐ (z : ℝ × ℝ) ∂MeasureTheory.volume.restrict JainFirst.Floer.openStrip, ∀ (v : E), (↑↑L z) (0, v, 0) = v
```

## 7. Scope of acceptance and retained evidence

The three exact implementation roots and their exact exhaustive audit pass this independent scoped review. The supplied chart/state/weight/parameter/branes, actual derivative and complete jet remain in the accepted contracts. This permits subsequent source-level callers to use these four lemmas with their stated hypotheses. It does not establish the remaining full sliced-inverse construction, a new canonical-Q attachment, all ordinary/central cutoff commutators, phase-column estimates, or any uncompiled follow-on research owner. The original action remains **Open**.

The original 20-member ZIP, all copied records, terminal metadata and full job log remain in the local evidence stores and the original Actions artifact. The independent output remains at `/tmp/jain-6e96-state-acceptance-evidence-review/evidence-review-independent-readable-verification.json`; the complete packet is `/tmp/jain-6e96-readable-review/state-coefficient-run-48657130237-attempt1`. Reproduction of this report's Python check needs that original packet and the exact source objects; selected public text alone does not replace the inherited receipt inventory.

Public publication is restricted to the already authorized selected-plaintext scope: exact original plan, summary, strict-results, fresh-driver and module audit, plus public checkers/pins and this independent review with derived hash/count summaries. This report does not contain the ZIP, any archive encoding, the inherited inventory, the full job log, or complete verifier stdout. There is no claim of an independent compiler binary replay, whole-project build, or completion of `continuation-maps--breaking-sliced-inverse`.
