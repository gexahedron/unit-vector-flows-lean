# Selected cylindrical comparisons: source, contract, and manuscript referee

**Source-review verdict: ACCEPTED for the exact selected-member Lean construction and the corrected manuscript.** The manuscript uses its declared plus-curvature convention; the regenerated PDF and its exact-source build receipt have been checked as described below.

**Strict kernel validation: PASSED for all six exact final sources.** Each has a fresh successful warning-as-error compilation with a stable-input producer receipt, reconciled against its current source, configuration, compiler, direct imports, outputs and preserved log. The exhaustive audit and the final independent dependency-provenance checks below passed. This permits the scoped action-status update; it does not certify the full proof of Jain's conjecture or a clean compilation of every dependency.

## Review scope and independence

The reviewer independently read the complete generic `Interfaces` and `Construction` sources, the complete actual-member `Retained` source (including both curvature consumers), the transplanted geometric definitions and their applications, the existing perturbation/confinement/energy APIs used below, and the manuscript change near `eq:planar-collar-area`. The reviewer did not author the generic family construction, retained-member attachment, curvature consumers, or manuscript change. The reviewer did author the additive generic `Boundary` helper and exhaustive `Audit`; review of those two files is therefore a source-contract check, not an independent authorship review. This limitation is explicit and must not be represented as an independent review of every authored line.

The root agent supplied a complementary independent source review of `Boundary` and `Audit`. It checked that the boundary proof uses constancy of the full zero-Hamiltonian chord paths, both original endpoint supports and original test-window crossing/tail bounds, with no hidden equality to the baseline complex structure. It also checked the five-origin/public-head/full-inventory audit and the implementation of the pinned Lean `collectAxioms`: that function internally uses the nonexporting environment, so private declaration bodies are inspected. No helper-source change was requested. This complementary review is distinct from this reviewer's own authorship check and from subsequent kernel execution.

The scoped action is `cylindrical-test-curves--selected-comparison-endpoints`. No construction of regular continuation sections, regular continuation parameters, continuation compactifications, comparison homotopies, or their counts is included.

## Exact datum and order of choices

The application quantifies over the supplied graph and incidence data, fixed edge and radius, original height `a`, collar `U`, end family `Q`, its original `EndMembers` proof `hQ`, raw window `W`, stage `s`, and both existing Hilbert parameters `p` and `b`. Its endpoint datum is literally

```lean
retainedData hQ W p s b
```

The two comparison directions retain this same datum. They do not select a second height, end tuple, regular cylindrical member, positive weight, reference frame, or endpoint. The theorem is valid for every supplied pair `(p,b)`, so it can be applied to the already selected regular parameters without strengthening their selection or identifying independent choices. No hypothesis that those parameters vanish occurs.

The retained family has already fixed `WB := bufferedWindow W` before either parameter. `bufferedWindow` changes the raw fields to `C + 1` and `B + 1`; the definition of the test height gives `WB.H = W.H + 1`. Consequently the new continuation support/confinement rectangle is

```lean
window (WB.C + 3) (WB.H + 1)
```

which is `window (W.C + 4) (W.H + 2)` in terms of the raw input window. The actual lower test curves are still those of `WB`. Enlarging the confinement/support rectangle does not rechoose or deform those curves, their crossings, or the end data.

## The corrected full contract

`Family` contains the existing `AdmissibleContinuationFamily` over `ContinuationData.ofStripData A`, with both endpoint collars equal to the supplied `A`. That nested record supplies joint smoothness, the supported Hamiltonian parameter family, exact collars, the original entire complex structure, curvature control, and dense localized Hamiltonian directions. These are construction outputs, not new assumptions on a desired continuation family.

The generic construction assumes only the literal zero-Hamiltonian condition of `A` and its `ExteriorSplit` condition, in addition to the existing actual graph/window geometry. `Retained` supplies these hypotheses using the already proved zero-Hamiltonian and exterior-projection statements for the original retained member.

The old action wording "unchanged planar split" cannot be read as a global splitting assertion for a perturbed member. The corrected action must retain the entire supplied selected complex structure, and require its planar splitting only outside the tight common rectangle, together with the original lower and end-fibre readbacks. The central nonsplit perturbation remains present. This correction narrows an unsupported description of the geometry; it does not change the required endpoint equations or the construction needed downstream.

Both exact lower collars agree with the original outgoing/incoming lower branes in the requested direction, at the same original height. Each interpolating lower graph is smooth, its support is the actual lower-brane support, and the fixed upper support is unchanged. The new clock and graph formulas are the literal old formulas in an additive narrow namespace. `contDiff_movingProfile_stripParameter` and `movingProfile_eq_shear` provide the joint smooth moving profile and its specified shear.

## Confinement and free-region visit

The complete original Hamiltonian chord paths of a zero-Hamiltonian datum are constant. The boundary helper therefore obtains the end-window bounds from their actual lower/upper intersections, with no restriction to a selected finite subset. The lower-track and upper-track bounds are those of the original graphs and cobordism, including the finite set of horizontal tail heights.

The generic family keeps the entire complex structure of `A`. Its auxiliary Hamiltonian vector field vanishes outside the enlarged compact target region. `NativeContinuationConfinement.native_continuation_mem_window` requires the projection identity and the vanishing projected Hamiltonian only outside the chosen rectangle. Exterior splitting outside the smaller tight rectangle is sufficient for this larger-window application. There is no global splitting hypothesis hidden in this invocation.

For the free-region visit, suppose the solution avoids the open target region throughout `sourceCore`. On that core, avoidance places the image in the closure of the complement of the compact target region. Off the core, source support gives vanishing of the auxiliary Hamiltonian vector field. The projection is then holomorphic on the open preimage of the complement of the tight rectangle. This is exactly the exterior analyticity premise of `NativeFloerConfinement.compactified_mem_window`; analyticity in the central region is unnecessary. The tighter barrier confines the whole compactified map to the tight rectangle, which lies inside the open target region. Its midpoint lies in `sourceCore`, giving the required contradiction.

Thus the resulting open visit is nonempty for every full native moving-boundary solution, and the existing dense-direction statement can use it. No finite-energy conclusion is inferred from this argument: the quantified native `ContinuationStrip` already contains its defining finite-energy condition, and the construction covers that full carrier.

## Lower/end readbacks and exact collars

`retained_family_lower_structure` reads the entire moving lower track back to the original lower structure, independently of the original end and cylindrical parameters and the auxiliary continuation parameter. `retained_family_end_neighborhood_structure` preserves the full-dart complex structure of the original member `Q.data p` on each original open end neighbourhood, and `retained_family_end_fibre_structure` specializes it to the complete end fibre.

These are equalities for the complex structure. The interior source Hamiltonian perturbation may be nonzero at points of an end fibre. This does not change either endpoint collar: the nested family supplies exact negative/positive collar equality for both Hamiltonian and complex structure, with Hamiltonian zero there. Neither the implementation nor the accepted action wording may claim that the full interior equation remains unperturbed on every end fibre.

## Actual-solution curvature bounds

`retained_family_curvature_bound` applies the nested family's compact-target curvature estimate to the actual compact confinement set. It obtains that every full native solution stays in this set from `K.uniform_confinement` itself. Therefore its estimate does not introduce a new confined-carrier or energy assumption.

For a fixed original selected datum and its constructed family `K`, it produces nonnegative `B₀,B₁` before the auxiliary parameter and all native solutions, bounding the absolute curvature integral by `B₀ + B₁ * ‖c‖`. The on-ball corollary gives `B₀ + B₁*r` for every `‖c‖ ≤ r`. The original parameters `(p,b)` remain fixed in this statement; a uniform bound over all original endpoint families is not asserted. The target rectangle itself was fixed before them.

These are curvature bounds, not fixed-index geometric area bounds. Their quantifiers cover each constructed comparison family. They do not supply one bound uniform in an additional long-neck homotopy parameter.

## Manuscript correction near `eq:planar-collar-area`

The reviewed edit adds 25 lines and removes four. It correctly distinguishes the geometric collar/area calculation from analytic continuation energy. The old paragraph equated energy and area for the entire comparison procedure despite the permitted auxiliary Hamiltonian perturbations. That equality remains valid only for the zero-Hamiltonian baseline.

The final convention review corrects an error in this review's earlier draft: it checked the native minus-curvature identity without comparing the manuscript's declared Hamiltonian convention. The manuscript explicitly uses `ι_XH ω = -dH` and `u_s + J(u_t-X_H) = 0`, and its existing `eq:continuation-energy` already has a plus-curvature term. The inserted comparison identity must use that same plus sign.

In contrast, TauCeti's `SmoothTwoForm.hamiltonianVectorField` is inverse contraction applied to `dK`, so its literal convention is `ι_XK ω = +dK`. The definition and `SmoothTwoForm.IsNondegenerate.eval₂_hamiltonianVectorField` in `TauCeti/Geometry/Symplectic/Hamiltonian/Manifold.lean` establish this sign. The native continuation equation has the same displayed shape. Therefore the exact scalar translation is `H_paper = -K_native`: the Hamiltonian vector field, solutions, compact support, endpoint equations and selected witnesses remain the same.

The corresponding identities are

```text
native:      energy = area + K(end+) - K(end-) - integral(partial_s K),
manuscript:  energy = area - H(end+) + H(end-) + integral(partial_s H).
```

Here each endpoint Hamiltonian term is integrated over the time variable. In the native code, `ContinuationData.curvature` is the Fréchet derivative in direction `(1,0)`, and `ContinuationStrip.integral_density_eq_area_add_boundary_sub_curvature` proves the first identity on finite interior rectangles. With compact source support and zero endpoint Hamiltonians, both endpoint terms vanish. Thus the manuscript's zero-end identity is `energy = area + integral(curvature)`, where its curvature is `partial_s H`. Passing from finite cuts to the full native strip is mathematically justified by the finite-energy condition and compactly supported curvature/total-derivative correction. The new package does not claim a new compiled whole-strip energy theorem or a new compiled convention-translation theorem.

The statement that the auxiliary Hamiltonians vanish near both time boundaries is justified by `closure sourceCore = [1/4,3/4] × [1/4,3/4]`, strictly inside the open transition strip. The statement that the selected complex structure is retained agrees with `sameComplexStructure`. The enlarged target set is compact because the planar rectangle is compact and the remaining product of spheres is compact; compactness of the entire noncompact cylindrical target is not assumed.

For a fixed bounded auxiliary parameter ball, the new curvature consumers supply the additional allowance needed to turn any separately established geometric area upper bound into an energy upper bound. Since `|partial_s H| = |partial_s K|`, the actual-solution absolute-curvature bound is invariant under the convention translation. This is the correct inequality for either sign of the curvature term; the Lean statements and proofs require no modification.

The paragraph explicitly keeps a uniform total curvature allowance for the comparison homotopy, including separation of the two transition regions, as a further requirement. A bound for each fixed neck does not establish that requirement. The sentence beginning "With this allowance retained" is conditional on that additional construction. This contribution does not prove it and gives no status credit to `cylindrical-continuation-energy`, the parameter-family actions, homotopy compactification, or the final comparison theorem. The following manuscript count/compactness discussion likewise receives no new proof credit from this edit alone.

## Audit and validation boundary

The audit design explicitly requires all five implementation origins and 41 public heads: 30 theorems, 10 definitions, and the `Family` inductive structure. Each origin must be a direct public import and a direct import-all. The audit checks public visibility, actual origin, exact declaration kind, duplicate/nonempty inventories, and every originating declaration including private and generated declarations. It recursively rejects axioms outside `propext`, `Classical.choice`, and `Quot.sound`.

Strict execution of this audit passed and produced the following actual-origin inventory. The 41 required public heads have their required owners, visibility and declaration kinds, and every listed declaration's recursive axioms are contained in the standard three.

| Implementation origin | All declarations | Private declarations | Required public heads |
| --- | ---: | ---: | ---: |
| `Geometry` | 53 | 18 | 28 |
| `Boundary` | 13 | 9 | 2 |
| `Interfaces` | 36 | 6 | 2 |
| `Construction` | 20 | 15 | 1 |
| `Retained` | 26 | 18 | 8 |
| **Total** | **148** | **66** | **41** |

The compiler evidence is `selected-cylindrical-comparisons.json`, SHA256 `e53300f5b11baddda29b2d321706d887ef5e9c433509e2ea94d006a57180010a`. This reviewer verified every referenced evidence-file fingerprint and reconciled all six compressed producer receipts and logs byte-for-byte against the current successful receipt/log files. All six final source hashes match the table below. The successful strict compilations occurred individually; unchanged successful roots were not recompiled merely to place them in one batch.

## Source pins and blueprint integration

The initial source review used public commit `b3c60167eaeb2ae53b0661d0cff2b31d6f66de00`. The subsequent strict-elaboration repairs were also reviewed: one namespace open in `Interfaces`, use of the established tight-window inclusion in `Construction`, and the same bounded-ball inequality proved by `add_le_add le_rfl` in `Retained`. These changes do not alter any mathematical statement, witness, hypothesis or parameter order. The following SHA256 values identify the final reviewed source bytes; later changes require a scoped review of the changed bytes.

| Source suffix | SHA256 |
| --- | --- |
| `Geometry` | `ca802d8db98f18cd6d9ec50fa2b15f64a66bb734b6e761cc65ca019fb65f80d9` |
| `Boundary` | `be9ef516a56a8d2bb98573277c4463b5fa1a7a445d643cbb83919e4e16a8b0d9` |
| `Interfaces` | `6df641c2353325d739861307e74fe43942ee0f5fde4265eba38e0a28381c3aeb` |
| `Construction` | `d7ae6c3fb97955b3cff60e2a8a07a18697ceb666b2333d1842b89b381ad0c8dd` |
| `Retained` | `7eed2f27f1733fca73bd6f406ac403fdb69a6d0be820817672b06fb1c9739242` |
| `Audit` | `26534feda7efb41103cd0dc1fbb903d8cbdb18f7cfbaa75d18a1d6fb41ae759a` |

The final corrected TeX SHA256 is `9e1d137e40788577cf94349de9b970f2993d8bb96be147d10f05afaa45709453`; the pre-edit tracked TeX hash is `c98555c82b9cb6a8b7f6b59d8440eb163c6be901d2e978c2f810b63a9fb1c74d`. The corrected 52-page PDF SHA256 is `28f261d9140a6423e9d7c4e8dc761cad17a16a0e8ba769239fe9fa10a16f52e6`.

At this review, `blueprint/evidence/complete-source-audit.json` has no paper path in `sourceSha256` and no paper path in the active contracts' `sourceChecks`. The actual manuscript build pin is `blueprint/math-references.json` → `sources.manuscript.texSha256`. `blueprint/build.py` checks it and computes the resulting `math_reference_digest`; it must be updated after the reviewed manuscript edit. The reviewed label `eq:planar-collar-area` and its neighbouring reference search anchors are retained.

The paper agent rebuilt the corrected source with the original fonts and layout, rechecked the affected page, and retained its build/reference evidence in `selected-cylindrical-comparisons/manuscript-validation.json` (SHA256 `7247dc8f43089d862e98e205802866b1121933a71f93ca7a906a2c3a4917fcc9`). This reviewer independently reconciled the receipt's source, PDF, build script, dependency-manifest archive, readable build log, reference audit, label inventory, and Hamiltonian/energy source hashes against the actual files. Text extraction of page 18 confirms the corrected plus-curvature display and the explicit remaining long-neck allowance. The receipt reports all 88 manuscript reading-search ranges still valid and the semilinear-swap reading range moved to pages 42–44 after a semantic check. Its scope is a manuscript build and source-reference check; it does not certify the full proof or Lean compilation.

The action's revised statement/evidence/source list requires the corresponding `activeContracts` node digest, source-check entries, and all newly cited source hashes to be updated under the usual source-audit validation. The strict acceptance requirement has now been met. The correction does not justify changing another action, an incoming dependency, any selected witness, or a frozen position. The metadata integration is reviewed against public main commit `719ab2002d87a961ba30b6ecb1edefffee3add95`, preserving the other agents' newly formalized actions. This reviewer has not changed the blueprint action metadata.


## Historical provenance review of the temporary validator

This additional review is read-only with respect to the running validator, its compiler outputs, and the shared producer checkout. No compiler worker was launched by this reviewer. The temporary `validate_lean.py` snapshot reviewed here has SHA256 `339f9b7401cc3a34478e47f416cfb0f73d2457f28e4b442e0b7e2b366f6e2274`.

The original temporary reuse test was insufficient by itself for a final exact-input receipt: local reuse compared its source/import fingerprint without rechecking the recorded artifact hashes; shared reuse used source equality and modification times without checking the producer receipt; the child fingerprint did not bind actual imported artifact bytes. The compiler/configuration/package states and direct imports were not all compared before and after each new-root invocation. These are provenance limitations of that wrapper, not observed corruptions or counterexamples to the mathematics.

The actual shared cache offers stronger evidence than that original test consumed. The producer's `strict_lean.py` records before/after source and three configuration hashes, exact direct-import source and six-part artifact hashes, the real compiler binary hash, successful exit and unchanged-input flags, and six output artifact hashes. Its receipts and logs are under `/workspace/scratch/9171561f449d/strict-receipts`.

At the recorded snapshot, **all 651 linked project modules** had producer receipts that matched their current source bytes, the three configurations, the real compiler binary, all six current output parts, and the current source/artifact bindings of every recorded direct import. This covered **1,324 distinct direct-import modules** and found zero mismatches. The 19 available local validation receipts also matched all of their recorded output hashes. All 3,255 then-present artifact links resolved inside the intended shared project artifact tree, with no broken or outside-target links. These are observed snapshot checks, not a clean dependency replay or a guarantee about subsequent mutation.

The observed executable reports Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`; its binary SHA256 is `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`. A final receipt must also bind the actual relevant bundled/compiler and imported library artifacts and repeat the source/configuration checks. The version string alone is not a binary or library fingerprint.

The snapshot and exact producer receipt/log bytes are retained under `selected-cylindrical-comparisons/`:

| File | SHA256 |
| --- | --- |
| `producer-provenance-snapshot.json.gz` | `a2b8ceb2956a97d34838fe8a6a196a1ead05531e7ec0f6357561f56af52ae16f` |
| `producer-receipts-snapshot.jsonl.gz` | `5938fe38a307804db47a67b05aa32d71846efda69b46ffcadf290de2c6bdb123` |
| `direct-root-inputs-snapshot.json` | `9fe188d20ec98c743122d987a1c7ae321164a478857b8c01ad00eefb5f3b204f` |

The uncompressed provenance snapshot SHA256 is `0a9d87d2307897f0463563a3ff6fc9b9bae240feac031b41b5c972f1fa8f3ae2`. The archived producer receipt bytes were checked against this snapshot again while archiving, and their paths and individual hashes are recorded. The direct-root snapshot intentionally records the then-missing cold dependencies and new modules; it is evidence that complete six-root acceptance had not yet occurred.

Temporary output compilation followed by `os.replace` avoids overwriting the targets of existing file symlinks. The six-root final acceptance must nevertheless check the exact resolved input paths and every relevant artifact part before and after compilation, verify reused local output hashes, and replace or reject stale/missing artifact siblings as needed. Its output parent directories must remain inside this session's own build tree. Existing symlink destinations must be checked, rather than accepted merely because a path exists.

The final gate required fresh strict passes of **all six new roots at their final sources**, stable source/configuration/compiler/direct-import producer snapshots, matching output hashes, preserved actual stdout, and the exhaustive actual-origin audit. Those requirements have now been met. The earlier 651-module snapshot remains historical evidence and is not used as a claim about the final, larger dependency closure.

## Final independent provenance reconciliation

After the final strict audit completed and the local compiler stopped, this reviewer rescanned the actual current build tree. **All 982 linked project modules** had genuine successful producer receipts matching the current source, all three configurations, the compiler binary, stable before/after inputs, all six current output-artifact parts, and every recorded current direct-import source/artifact binding. This adds 331 project modules to the earlier snapshot's coverage. All **54,420 artifact symlinks**, including package links, resolved inside the expected shared artifact trees; none were broken or outside those trees.

All 120 local receipt records matched their current source and output bytes. Of these, 101 have full guarded input receipts: the six new strict roots and 95 inherited local compilations. The remaining 19 inherited records predate the stronger before/after import guards and are explicitly classified as legacy source/output snapshots. They are not represented as possessing guards their producers did not record. Together, the two inherited groups account for the collector's 114 local dependency records. These inherited compilations are not presented as additional new mathematical results.

The independent final scan found **zero producer, local-record, strict-target or symlink mismatches**. Its exact producer receipt/log bytes and current snapshot are retained separately from the earlier archives:

| File | SHA256 |
| --- | --- |
| `review-provenance-final.json.gz` | `f9e91f796b883e92e7c7d872d0bf2899b8cecf156db47322a00f960e803e3e86` |
| `review-producer-receipts-final.jsonl.gz` | `0aea1253044e3d9ab487c63d936f5fd9ff5589eec71cc98547aa6ba1a18fcd85` |
| `review-provenance.py` | `ffde2241a546c620d3fa0c5c77171a57647c5fb8a77c5b33320602a19233bbd9` |

The collector additionally records stable current before/after snapshots of the runtime shared libraries and implicit `Init` artifacts. These were taken around final reconciliation; the earlier per-root producer receipts did not cryptographically bind those runtime inputs. That timing distinction is retained explicitly. The evidence supports fresh strict verification of the six exact new roots against the reconciled dependency artifacts, with the disclosed inherited-record and runtime-snapshot boundaries. It does not claim a fresh clean replay of every project, package or bundled-library module.
