# Independent review: regional local-trine zeros and their supplied families

## Verdict and verification boundary

**Mathematical/source review and strict Lean acceptance: PASS for the eleven corrected implementations and their exhaustive audit at source `e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec`.** All twelve owned targets completed fresh strict compilation in [run 47652669708](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47652669708). The independent review authenticated the provider and checked the actual archive, complete source/dependency evidence, all 72 owned compiled output parts, and the executed 314-declaration audit. The first attempt failed after eight partial successes; its diagnostic history and the minimal import repair remain recorded below. The exact accepted scope and inherited dependency basis are detailed in this report and the [compiler receipt](native-trine-regional.json). This supporting-result acceptance does not authorize a blueprint status promotion by itself.

The reviewer did not author the eleven implementations. The review covers the original-object contracts, retained witnesses, removal of the old inverse-bound restriction, pointwise and finite-family quantifiers, energy signs, and correspondence with the manuscript and current coherent-gluing actions. The reviewer independently prepared `NativeTrineRegionalFamilyAudit.lean` after inspecting all required public declarations.

## Problem addressed

The existing `TrineHeightGluingCorrectionData` records a particular Newton construction. Its fields require the chosen right inverse to have norm at most `I.inverse_bound`. The proposed coherent two-phase slice inverse may instead have a larger bound `M`. It is therefore invalid to insert that new correction into the old correction record without proving the old bound.

The new `TrineRegionalZeroData` retains the physical nonlinear packet, the original completed offset, the actual state, membership in the complete original tube region, and the zero equation. It does not record an inverse, inverse range, inverse norm, Newton estimate, weak equation, smoothness, native strip, or finite energy as a field. Those analytic conclusions are derived from the regional zero.

The original `TrineHeightGluingInverseFamily I` remains a parameter that fixes the retained geometry, alignments, coefficient data, moving planes and radius. This contribution removes the old inverse-bound requirement **on the new zero or inverse**; it does not claim to remove that original background geometric family from the overall proof. No source compares the new bound with `I.inverse_bound`.

## Pointwise verification

1. **The zero is an original zero.** `offset_eq` is the almost-everywhere identity with the weighted, generally nonzero physical centre residual. `equation_zero` is the exact original restored-offset section. Replacing the offset by zero or switching to the homogeneous equation would not satisfy this interface.
2. **The physical weak equation is derived.** `TrineRegionalZeroData.weak_equation` applies the actual completed-section-to-weak-equation theorem with the original whole principal and lower coefficients. The sign of the lower term is retained. The weak equation is not assumed in the new record.
3. **Full endpoints and both branes are retained.** The output and input equalities hold for all transverse chord parameters. The boundary theorem includes the corners of the compactified square. The weight, packet, tube, state and neck are not reselected.
4. **Closed-strip physical smoothness is proved.** The whole background is smooth; the actual traces are the physical Lagrangian traces. The weak bootstrap gives the literal map smoothness on the real closed strip, including its two boundary edges. Smoothness at the compactified infinite endpoints is not asserted.
5. **Finite original energy is derived.** Positive `δ` turns the weighted completed value and longitudinal derivative into unweighted L² data. The fixed alignment maps preserve these estimates. On the two outer regions the literal splice equals the corresponding shifted component tube; reference subtraction controls the original ambient longitudinal derivative. Smoothness controls the compact neck. The original equation then converts this into integrability of the original physical density. There is no supplied energy premise.
6. **Recovery is literal.** `nativeStrip` uses the already supplied compactified physical map as its `map` field. The `Strip` fields are filled by the endpoint, boundary, equation, smoothness and finite-energy results. Any other native strip with this same literal map equals that recovery. No smaller region or later neck is imposed on the pointwise construction.

The strict positivity of the original weight is essential in the energy step. The current `smooth` and `physicalMap_equation` declarations also require `0 < δ`, as does their regional-support lemma. The weaker nonnegative-weight assumptions used for the weak equation, traces and physical value estimates do not silently substitute for those hypotheses.

## Newton construction with a separate inverse bound

`exists_regionalZero_newton_radius` chooses one positive radius before the neck, packet, inverse and offset. For any supplied exact right inverse `Q` bounded by any `M ≥ 0`, and any original offset `e` satisfying the true smallness condition `M * ‖e‖ ≤ ρ / 2`, the original uniform Newton theorem produces a regional zero.

The output explicitly preserves the supplied tube packet and offset. It gives the actual closed-ball membership, membership in `Q.range`, estimate `‖x‖ ≤ 2 * M * ‖e‖`, and uniqueness in that same ball and inverse range. The new `M` is not bounded by the stored old inverse constant. This is a genuine pointwise construction conditional on the supplied exact inverse and smallness; it does not construct the required two-phase inverse or a neck-continuous choice.

## Family quantifiers and convergence

The value estimate uses one weighted Sobolev reader bound independent of the moving trace planes and neck. Thus the convergence hypothesis can be any common real-valued norm envelope tending to zero. The exponential envelope from a coherent correction estimate, `2 * M * K * exp (-rate * ℓ)` with positive rate, is a particular instance. An exponential rate for higher spatial derivatives is neither assumed nor concluded.

The outer-region displacement estimate is uniform over **all** regional zeros at the given neck that satisfy this envelope. It yields the two prescribed translated component limits on every compact closed-strip window. The directions are correct: the left component is read at `s - ℓ`, and the right at `s + ℓ`.

For every such sequence, the constructed strips solve the same fixed original equation and retain the same compact boundary Lagrangians. The existing closed-strip elliptic theorem upgrades locally uniform values to every physical chart derivative on the original sequence. The proof does not extract a new subsequence or choose new native recoveries. A cofinal-sequence contradiction then produces a threshold uniform over all regional zeros under the envelope. This estimate yields convergence along every cofinal filter.

Nonstationarity is derived from two separated values of the original left representative and the physical value estimate. It is not inferred from a desired index, quotient isolation, or an assumed native nonstationarity field.

`TrineRegionalFamilyData` is indexed by the **complete original** `TrineHeightBrokenConfigurations D`, not a reduced set of boundary pairs. Its branch data and zeros are selected once as supplied inputs. The recovery map is fixed at the original neck. Under finiteness of this complete carrier, finite conjunction and a maximum with the original threshold give:

- One common later neck at which all the same recoveries are nonstationary.
- One common later neck for any prescribed left and right chart-window jet estimates. The charts, windows, derivative orders and tolerances may vary with the branch and with the side.
- Exact physical jet convergence on each branch along every cofinal filter on its retained ray.

This wrapper does not assert existence of a coherent family. It accepts the regional-zero and norm consequences that an eventual coherent-family construction must supply. The original zeros are restricted to a later ray; they are not replaced by a separately selected family.

## Original energy and the class boundary

`energy_eq_add_of_class` assumes the exact signed integral class equality for the recovered regional zero and the two retained components. The datum has the literal first-height Hamiltonian with `0 < ε < π`. The three full outer/middle chord classifications identify the original Hamiltonian end integrals. Applying the genuine class-area identities to the recovered strip and the two components cancels the middle end contribution with the correct order and yields the sum of the **original quotient energies**.

The eventual-class consumer keeps the same supplied zeros and proves their energy convergence on the given filter. The complete finite-family consumer takes the eventual class statement for every original branch and obtains one common later neck for exact energy equality.

The class identity remains an explicit input. No class-conservation, radial-homotopy or weight construction owned by the separate boundary-coefficient lane is duplicated or credited here. Local value or jet convergence alone is not used to infer exact energy addition.

## Blueprint and manuscript correspondence

The new implications address the application boundary recorded in:

- `strip-gluing--trine-coherent-physical-equation`;
- `strip-gluing--trine-coherent-smooth-recovery`;
- `strip-gluing--trine-coherent-finite-energy`;
- `strip-gluing--trine-coherent-nonstationarity`;
- `gluing-convergence--trine-coherent-physical-jets`;
- `gluing-convergence--trine-coherent-total-energy`, with its existing class-addition input explicit.

Their action records specifically identify the missing generalization beyond the old inverse bound. The new regional interface and supplied-family consumers remove that restriction without changing the original analytic objects. They do not prove `strip-gluing--trine-coherent-corrections`, the two-phase inverse/transversality or continuity constructions, uniqueness in neck length, local fullness, compact quotient escape, collar coverage, compactified moduli, geometric boundary identities, or Jain's conjecture.

### Recommended current blueprint treatment

For this integration, update supporting evidence only. Keep the six coherent application nodes and `strip-gluing--trine-coherent-corrections` **Open**, with their existing full statements, assumptions, prerequisite arrows and frozen positions unchanged. The new proofs eliminate the old inverse-bound restriction in universal regional-zero and supplied-family implications. They do not construct the required coherent family, its actual two-phase slice inverses or its neck-continuity data, and the supplied regional family is not asserted to be that constructed family.

The blueprint README defines a Conditional node as an executed, checked deduction with the remaining geometric inputs linked by `conditionalOn` arrows. Any later migration to Conditional should receive a separate exact same-family contract and `conditionalOn` review after strict acceptance. It is not an automatic consequence of this source packet. Formalized is unavailable while the linked required geometric construction is unfinished.

| Existing action | New supporting conclusion | Remaining boundary |
| --- | --- | --- |
| Coherent physical equation | Original weak equation from the literal regional zero | Produce and attach the required coherent family |
| Coherent smooth recovery | Literal smooth native recovery at every supplied regional zero | Same coherent-family production and attachment |
| Coherent finite energy | Original physical density is integrable at positive original weight | Same coherent-family production and attachment |
| Coherent nonstationarity | One common later neck on the complete supplied finite carrier | Produce the coherent family with its original decaying bound |
| Coherent physical jets | All spatial chart jets along every cofinal filter, with branch-specific common thresholds | Produce and attach that same coherent family |
| Coherent total energy | Exact energy addition after the same family's eventual signed-class identity | Coherent-family construction and actual class-addition input |

### Exact manuscript anchors and convention translation

The reviewed manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA-256 `9e1d137e40788577cf94349de9b970f2993d8bb96be147d10f05afaa45709453`. Its bytes at the corrected proof commit `e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec` are identical to both the initially reviewed source `a4adcfec94032b03cd0cd2e8845700db9a2360d8` and the reviewed metadata base `b973f8f2a501b7cb88a6c1b61d5e3e28ec6eb7e1`. These are the relevant stable LaTeX labels:

| Manuscript anchor | Correspondence reviewed here |
| --- | --- |
| `sec:intersection`, the Hamiltonian-convention display before `eq:pair-square` | The physical equation is `u_s + J(u_t − X_H) = 0`, with the original Lagrangian edges and full asymptotic chords. |
| `lem:local-clean-circle` | The same first-factor height flow, rotation through angle `−εt`, and the four constant nondegenerate chords for `0 < ε < π`. |
| `eq:continuation-energy`, specialized to longitudinally independent data | The original energy/area/end-Hamiltonian identity used in exact energy addition. The middle chord contribution cancels when the original signed classes add. |
| `sec:antipodal-vertex`, proof of `lem:vertex` | The original positive weighted strip charts and the passage from nearby equation zeros to physical finite-energy strips. The new regional-zero implications supply this kind of original-object analytic recovery. |
| `eq:pair-square` and the finite-boundary discussion following `eq:finite-strip-count` | The eventual destination of coherent gluing. The regional package supplies supporting analytic implications, while the coherent family, collars and full boundary calculation remain separate construction work. |

There is a convention translation, rather than a sign discrepancy. The paper uses `ι_X ω = −dH` and `H_paper = ε(u₁)_x`. The native library uses `ω(X_H,v) = dH(v)`; the latter sign is explicit in `JainFirst/Native/CompactnessEnergy.lean`, immediately before `curvature`, and used in `energyDensity_eq_area_add_exterior_sub_curvature`. Correspondingly, `firstSphereHeightHamiltonian` in `JainFirst/Pairwise/TrineEndpointHessian.lean` is `−ε * sphereCoordinate 0`, so `H_native = −H_paper`.

The equality of the physical vector fields is supported by existing Lean declarations, not just by this sign calculation. `firstSphereHeight_vectorField` in `JainFirst/Pairwise/TrineHeightChords.lean` identifies the actual native field with `(sphereRotationAction (soThreeEquiv ℝ ![−ε,0,0]) p.1, (0,0))`. In the same file, `heightGenerator_apply` gives the ambient first-factor velocity `(0, εz, −εy)`. The explicitly defined `firstAxisRotation` is `(x, y cos(εt) + z sin(εt), z cos(εt) − y sin(εt))`, and the private theorem `piHeightFlow_coordinates` proves that the actual chord flow has these coordinates; the other two factors are fixed. This is precisely the rotation through `−εt` appearing in the proof of `lem:local-clean-circle`. The native `Strip.equation` in `JainFirst/Floer/StripCore.lean` is the same physical equation `u_s + J(u_t − X_H) = 0` with that field.

The native type also names its ends differently: `Strip D input output` has `input` at positive infinity and `output` at negative infinity, as stated and enforced by `Strip.atInput` and `Strip.atOutput` in `StripCore.lean`. Thus the manuscript's `x₊` corresponds to native `input`, and `x₋` to native `output`. The existing theorem `trineNativeClassArea_eq_energy_sub_hamiltonian` in `JainFirst/Pairwise/TrineNativeClassArea.lean` gives

\[
\operatorname{Area}=E-\bigl(H_{\mathrm{native}}(\mathrm{input})-H_{\mathrm{native}}(\mathrm{output})\bigr).
\]

After the stated substitution this becomes

\[
E=\operatorname{Area}-H_{\mathrm{paper}}(x_+)+H_{\mathrm{paper}}(x_-),
\]

the stationary-in-`s` specialization of `eq:continuation-energy`. Therefore the signs and end labels used by the new energy proof agree with the manuscript under the existing native convention. The review concerns this contribution's local physical equation, endpoint maps and energy identity; it is not a full-paper certification.

The following existing native sources were read at the same proof commit and independently checked unchanged at the metadata base above:

| Existing native source | SHA-256 |
| --- | --- |
| `JainFirst/Pairwise/TrineEndpointHessian.lean` | `42bf58675cb25e1569351634a6271063cb640ae7db646a8ca049ddc14c82ff54` |
| `JainFirst/Pairwise/TrineHeightChords.lean` | `c83bd4a30d75a233d5389ca1965133866472948e739594ede6c0bad1dffe9d4f` |
| `JainFirst/Floer/StripCore.lean` | `02334ef0142cf7d7355080aa10bc31cb69a382b2f0ba86961f65f84803debc56` |
| `JainFirst/Pairwise/TrineNativeClassArea.lean` | `9f8aa07d756afa844e296d83179c09b9d34fd011ecd1909c7852cdda414dce6e` |
| `JainFirst/Native/CompactnessEnergy.lean` | `cc2006327dd08d99706554ab414c07fc12e9eae16ecf2883fa70a822630209dc` |

The new Newton and regional-zero records are analytic support for the paper's gluing applications; the manuscript does not state these implementation interfaces as separate theorems. No mathematical discrepancy requiring a manuscript amendment was found for this contribution. Exact energy still requires the separate signed-class argument, as recorded above.

An earlier scouting candidate was rejected as duplicate: the proper-stage isolated-orbit-to-index-one theorem already exists in `NativeSelectedStageIsolatedIndex.lean`. This package does not claim or reimplement that action, and it does not interfere with Quadradot's base-stage bridge.

## Audit contract

`NativeTrineRegionalFamilyAudit.lean` directly publicly imports and imports-all each of the eleven implementation modules. It requires exactly **42 public source heads: 34 theorems, five definitions and three structures**. Each head must be exported, nonprivate, of its specified declaration kind and attributed by Lean's actual module metadata to its required origin.

For every implementation origin, the audit enumerates all declarations, including private and generated declarations. It recursively checks their axioms against `propext`, `Classical.choice` and `Quot.sound` only. It rejects missing or empty origins, duplicate owners or heads, wrong kinds, wrong originating modules and any additional axiom. It emits per-declaration JSON and per-origin summaries for independent counting.

The audit executed successfully in the corrected hosted run. Its actual log contains 314 distinct declarations from the eleven implementation origins, including 195 private declarations, and all 42 required public heads with their specified kinds and actual owners. The independent archive review checked every emitted row and all per-origin totals, as detailed below; these counts come from the executed audit, not a source-level estimate.

## First hosted attempt and import visibility repair

The reviewer independently authenticated GitHub run `47646986731`, job `146074066575`, as **completed with failure**. The first artifact is `15987809311`, with size `15051398` bytes and SHA-256 `48117d5d8a45b6ce343c07f720f4d88b32b9aa29ae7432b80b10a27c0ed49d45`; the provider digest and the locally downloaded ZIP agree. Its manifest records `candidate_complete: false`. All 4,320 archived file identities were checked against the manifest.

At the initial source `a4adcfec94032b03cd0cd2e8845700db9a2360d8`, the eight successful owned modules were `NativeTrineRegionalZeroData`, `NativeTrineRegionalZeroSmooth`, `NativeTrineRegionalZeroEnergy`, `NativeTrineRegionalZeroRecovery`, `NativeTrineRegionalZeroNewton`, `NativeTrineRegionalFamilyValues`, `NativeTrineRegionalFamilyNonstationary` and `NativeTrineRegionalFamilyEnergy`. For each, the direct receipt, exact source hash, current-run identity, strict `-j1 -M10000 -DwarningAsError=true` command, stable input/source-replay snapshots, log hash and all six output hashes were checked. These are partial diagnostic results, not full package or dependency-closure acceptance. The audit, uniform-jet consumer and finite-family consumer had not compiled.

The jet module failed at its `MapsTo` conversion: a hypothesis `x ∈ complexStrip` could not be used as `e x ∈ Floer.closedStrip`, because Lean reported that the definition of `complexStrip` was not exposed. The existing declaration is in `JainFirst/StripCompactnessRescaling.lean`: `complexStrip = {z | z.im ∈ Icc 0 1}`. Under `Complex.equivRealProdCLM` this is the same predicate as the real closed strip. The existing analogue `TrineGluingCompactNativeValues.lean` explicitly imports-all that origin and uses the identical `fun _ hz ↦ hz` conversion.

The corrected source adds exactly `import all JainFirst.StripCompactnessRescaling` to the header of `NativeTrineRegionalFamilyJets.lean`. The reviewer checked the immutable old/new source bytes: every theorem statement, hypothesis and proof body is unchanged, and the other eleven owned sources are unchanged. This exposes an existing definition needed by the proof; it adds no mathematical premise or axiom. The module was already in the transitive dependency closure, but the jet source bytes and direct import list changed. Therefore the corrected source receives new recursive source certificates and a fresh strict run of all twelve owned targets. No successful-candidate preservation or blueprint status promotion is justified by the first attempt.

## Corrected hosted run and independent acceptance

The reviewer independently read the completed GitHub run, job, artifact list and synthetic merge through the GitHub connector, then verified the downloaded artifact without executing the producer's packaging script. The separately maintained [full archive verifier](native-trine-regional/review/verify_regional_candidate.py) returned `packet-pass-provider-success-authenticated`; its exact result is retained in [independent-acceptance.json](native-trine-regional/review/independent-acceptance.json).

| Binding | Accepted identity |
| --- | --- |
| Immutable proof source | `e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec` |
| Published validation helper head | `93a2d269e8bb55239977b7371119dc4915fc6327` |
| Actual synthetic workflow commit | `5d1912c5f8583a1c9c3ec951473f87306e153aff` |
| Workflow / run / attempt / job | `442953340` / `47652669708` / `1` / `146092007168` |
| Artifact | `15991225710`, `trine-regional-zero-evidence-47652669708-1` |
| Artifact ZIP bytes | `16995603` |
| Artifact ZIP SHA-256 | `8f6b675b15f68b333e93b75153de25c9b09a48fe246c8a48f63e943d8d5cf6db` |
| Independent full archive verifier SHA-256 | `c24351c560242815982f62653475c8e16cb89a91dd8a800f00e3b6d2afc79c67` |

The provider records show successful completion of the job and every listed step, including strict validation, packaging, upload and checkpoint save. The provider artifact size and digest match the actual downloaded ZIP. All 4,743 archived file entries match the exhaustive manifest. Each of the twelve owned receipts belongs to this run, records exit code zero with `-j1 -M10000 -DwarningAsError=true`, retains equal before/after source and import snapshots, and records fresh strict source replay. The actual bytes of all 72 owned output parts were checked: `.olean`, `.olean.private`, `.olean.server`, `.ir`, `.ilean` and `.ir.sig` for each target.

The accepted source graph has 10,151 modules: 1,905 project modules and 8,246 pinned external modules. Every project source/import record was compared with the immutable Git source, every successful project receipt/log and its direct dependency input/output fingerprints were verified, and the recursive source certificates were independently reconstructed. The changed-source replay set is exactly the twelve owned targets. Among the final project receipts, 157 record invocations in this run and 1,748 are inherited exact receipts with verified dependency bindings. The 8,246 external modules use the recorded official pinned caches. These inherited artifacts are an explicit acceptance basis, not a claim that every dependency was freshly compiled in this run.

The compiler is the recorded official Lean 4.36.0 binary, SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`, from the archive with SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`. Preparation, compiler/configuration identity, exact package revisions, bootstrap source/configuration stability, external output inventories and replay policy/results are retained with the original evidence.

### Executed audit totals

Every emitted declaration row has recursive axioms contained in `propext`, `Classical.choice` and `Quot.sound`. The required public inventory is exactly 34 theorems, five definitions and three structures; generated declarations are also included in the exhaustive origin enumeration.

| Actual implementation origin | All declarations | Private declarations | Required public heads |
| --- | ---: | ---: | ---: |
| `NativeTrineRegionalZeroData` | 74 | 37 | 9 |
| `NativeTrineRegionalZeroSmooth` | 16 | 13 | 2 |
| `NativeTrineRegionalZeroEnergy` | 22 | 20 | 1 |
| `NativeTrineRegionalZeroRecovery` | 17 | 9 | 4 |
| `NativeTrineRegionalZeroNewton` | 34 | 33 | 1 |
| `NativeTrineRegionalFamilyValues` | 23 | 17 | 6 |
| `NativeTrineRegionalFamilyJets` | 22 | 18 | 2 |
| `NativeTrineRegionalFamilyUniform` | 20 | 17 | 2 |
| `NativeTrineRegionalFamilyNonstationary` | 21 | 17 | 4 |
| `NativeTrineRegionalFamilyEnergy` | 11 | 9 | 2 |
| `NativeTrineRegionalFamilyFinite` | 54 | 5 | 9 |
| **Total** | **314** | **195** | **42** |

The actual declaration rows and origin summaries are retained as [declarations.jsonl](native-trine-regional/audit/declarations.jsonl) and [origins.json](native-trine-regional/audit/origins.json). All twelve direct receipts and raw logs are retained plainly under `native-trine-regional/owned/`.

### Durable evidence and integration boundary

The [durable evidence index](native-trine-regional/index.json) preserves every one of the original ZIP's 4,671 nonbinary entries, totaling 72,453,064 original bytes. This includes all project receipts/logs/history, complete source/configuration/import and external-output inventories, replay certificates, bootstrap provenance and the original manifest. The deterministic compressed metadata is 18,345,451 bytes, split into eighteen ordered parts of at most 1 MiB. Its combined SHA-256 is `0feaa288fd51b4d172720d9f01a9d47dde29bb478adcecdbe41ca775c846a146`; the part manifest records every part's size and digest.

The standalone retained verifier passed after authenticating the individual parts, the reassembled gzip and the exact complete metadata inventory. A separate read-only review also compared all 4,671 decoded metadata entries byte-for-byte with the original accepted ZIP. The 72 compiled binaries, totaling 12,144,744 bytes, are omitted from this durable metadata packet; their complete digests and sizes remain recorded, and their actual bytes were checked during full archive acceptance. A later retained-metadata check does not rehash omitted binaries or rerun Lean. The preserved provider records and complete evidence bytes keep the acceptance review inspectable after the hosted artifact expires.

The independent [integration closure report](native-trine-regional/review/integration-closure.json) compares the accepted source with public integration `b1b603c41d58ba75fa5b45b5b4edaea5c7b485dc`, tree `e1224b7d4db2f2373e81cf2961aa3ec08cf83670`. All 10,151 reachable source modules, root configurations and package/compiler identities are unchanged. The full source-graph SHA-256 is `123355d8e573f62fe587a067f39af7b403b469c0201fe59cbe54b6de6668298f`. The seventeen additive upstream Lean files are outside this closure, and no preexisting Lean source changed or disappeared. This carries the accepted source basis through the parallel integration without claiming new compilation of those unrelated additions.

## Reviewed source snapshot

The following SHA-256 digests bind this source review to corrected published proof commit `e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec` ([draft PR #20](https://github.com/gexahedron/unit-vector-flows-lean/pull/20)). The reviewer independently checked that all twelve current source files are byte-for-byte identical to that commit and that all twelve report hashes match. The only owned-source difference from the initial source is the one-line import visibility repair described above. The published `exists_uniformJetNeck` proof retains its previously reviewed explicitly parenthesized `Eventually.and` application, with the same two eventual propositions and conjunction. Any later change to a listed source requires a corresponding review update. The successful compiler receipt is separately bound to these exact bytes and to the actual compiled artifacts; the source hash table alone is not the acceptance evidence.

| Source in `JainFirst/Pairwise/` | SHA-256 |
| --- | --- |
| `NativeTrineRegionalZeroData.lean` | `6ba4458332a5d96970d1ceb6b0ba7545915a4bac7ce65e5bc9845bcf6454dd7e` |
| `NativeTrineRegionalZeroSmooth.lean` | `e376b20383e849f51be09bf769764e8ea7570ca91982e0985bb838117f251104` |
| `NativeTrineRegionalZeroEnergy.lean` | `54829f84314e295509f83f5bb5ddc8cd2f498ca4de0fb0c187f2e21f2cf68649` |
| `NativeTrineRegionalZeroRecovery.lean` | `0bf8a7fb2fb4d30d59863573c6388c46c6bf4fc85ae840d5eaf7b4ffad5ab23c` |
| `NativeTrineRegionalZeroNewton.lean` | `69ef4cef75c934683fdfc43ab4fd626dbf3a5364428d1ea0f68d752a6852d3e9` |
| `NativeTrineRegionalFamilyValues.lean` | `038121c90b5522238fd27edf12876f8d87bf9b1bd3f641ec1c88ac061ed245ba` |
| `NativeTrineRegionalFamilyJets.lean` | `f97759ab0c67570bba8d84b00f4bc319378aafd7f582c0c6d24c9b36bcf41d40` |
| `NativeTrineRegionalFamilyUniform.lean` | `23a446091d7f32584b1b4c82d75b6f2f5fdb2ca0f021673766aeabcd8a14c07a` |
| `NativeTrineRegionalFamilyNonstationary.lean` | `a3ee30480b929b95912f130ab204c8d426edddd4459e939bec6604593dd7996b` |
| `NativeTrineRegionalFamilyEnergy.lean` | `c6bd91ba5cdfebf365f902e5d5928103a098f31bcd2e8eb010bbbf680bb857bb` |
| `NativeTrineRegionalFamilyFinite.lean` | `bb01e4bcd4c6d27c72607183e40007b90dd216d254f0d614b672642f822e85fd` |
| `NativeTrineRegionalFamilyAudit.lean` | `d05fc2f879a14b9a5270068e2c0814428ed466b7ffa4359072c07fdc6a25323d` |
