# Current source review: corrected local instance and coherent-family attachments

Date: 6 December 2026. Consolidating reviewer: `frontier_review`, who did not author the Tube implementation, either coherent-family bridge, or the expanded audit. This is a source review, not compiler or hosted-artifact acceptance. I authored the regional continuity consumer, its three-reference domain qualification repair and its one-name alias repair; `trine_class_design` independently reviewed the implementation and both exact repairs. Both independent consumer repair reports are bound explicitly below. I independently reviewed the coherent-escape author's subsequent one-token local-instance repair, also bound below. This report does not present self-review as independent review.

## Verdict

**PASS at the source-review stage for the current seven-file package, including the exact Tube repair, independently reviewed consumer-domain and alias repairs, and the independently reviewed coherent-escape local-instance repair, pending strict compilation.** These fixes address the identified missing feature-norm scope, wrong closed-strip namespace, deprecated alias and proposition-local instance style without changing any mathematical hypothesis or geometric object. The bridge hypotheses and outputs match the two existing application contracts for the **same supplied coherent family C**. The producer's remaining slice-inverse assumption is an explicit hypothesis, not a custom axiom. Neither this review nor the bridges discharge it.

After strict acceptance, the appropriate application status is **Conditional**, with the direct `strip-gluing--trine-coherent-corrections` premise stated below. Do not mark either application Formalized while that producer remains Conditional. Do not change any existing `needs` arrows, selected witnesses, or adjacent action statuses in this update.

Reviewed immutable current source: `3ef4622c4de235583424cc1261a04d03568de9b0`, tree `da5880bcdf8b50e32a59ebdec9b9808d7d4bf7b1`, parent `d010a74756087defeed24f3642741535cae8a0d6`. I independently rehashed its seven owned source blobs and the corrected imported Selected compact-escape source. The earlier full source review `d4aa1d50265c4ff4220434487edea20818ff393835954b5e669081d562de73ec`, namespace-fix review `a153d8b7fc853f7804f753b25600f053f1ec61431a5b267f4de417dc8e124736`, corrected-bridge review `8ae65c6121b7e2183c8abb092b2a465aa5d5e730e6e2cfeeb5dfc91b3636615a`, Tube-corrected review `4a534128d1158f573d12a373c8fbb68d263b87985c8b457ab272df4e2feb2312`, domain-corrected review `3c80ee91c7b27c6ae5f18489733947a4eebe07002d11a0b0a9a42a75ab404286`, and alias-corrected review `0c345e5f6b5dc604b484bb2a5d32b81fadedbdc3cc254341f5cee6029ca4bb15` are preserved unchanged as history. This report is the current self-contained statement/status review for all seven exact source files.

The first hosted attempt `47662202030` failed on unresolved `HilbertParameters` identifiers. The corrected Selected file qualifies its two parameter binders, and the coherent Escape bridge qualifies its one binder, as the existing `JainFirst.Analysis.HilbertParameters`. One long variable declaration is also wrapped. There is no mathematical change, and the exact theorem-head inventory is unchanged. That failed run supplies no acceptance. The corrected first compact-escape package subsequently passed strict run `47674423862` and independent artifact review; this acceptance remains unchanged. The separate continuity run `47675538090` failed on the Tube scope/domain elaboration issues below and is not accepted. The analogous three-reference consumer collision was found and repaired during the held preflight, before continuity-v4 was launched. That v4 run, `47678442445`, passed the Tube root but stopped on the deprecated-alias warning in the consumer; warnings remained errors, and the owned root was not automatically retried. That run is also unaccepted history. The following v5 run `47680314318` compiled the continuity roots and coherent-continuity bridge but failed on the proposition-local `letI` style warning in the coherent-escape bridge; the audit was not reached. That run remains unaccepted. The current second package includes the exact local-instance correction, and its v6 validation has not yet compiled. A successful strict run and independent evidence review remain required.

## Exact source bindings

All paths in this table are under `JainFirst/Pairwise/`.

| Source | SHA256 |
|---|---|
| `NativeTrineCoherentEscape.lean` (one-token local-instance repair independently reviewed here) | `ebd0c3b8e877d4003f8a4348dee75e7ff9058912ac749eb4a4e41e0d36f77337` |
| `NativeTrineCoherentContinuity.lean` | `4649ba30f4529321b83d0ac88af2ca8374705e7431667fdc7399f5959e51875f` |
| `NativeTrineRegionalContinuityAudit.lean` | `f5104181ad3a98419cf84a0183c73128606798767cad7e2a932791324a9e7f14` |
| `NativeTrineRegionalContinuityTube.lean` (two-line repair independently reviewed here) | `55f555f49e76323d93e8e8d05e3e9f0e91981fb64c593e58e84afce6fd5dfe3e` |
| `NativeTrineRegionalContinuity.lean` (domain and alias repairs independently reviewed by `trine_class_design`) | `3d23f713348459ebdaa9d7f23f555e3d390a6071e2b2e2b4acd4e6f757aac3dd` |
| `NativeTrineRegionalContinuityFamily.lean` (unchanged earlier independent review) | `af553b7019f8f23fdeccb56a3d06c2910747fe7c0554eaac9bf1b7b90d14e1e4` |
| `NativeTrineRegionalContinuityLocal.lean` (unchanged earlier review) | `d3c436a7f9763d05494650cded754c3ce27f3949ce204738b75dabd23385443d` |

The expanded package has seven strict roots including the audit, six implementation origins, and 24 required public heads: 20 theorems and four definitions. Its imported `JainFirst/Pairwise/NativeTrineRegionalEscapeSelected.lean` is bound here to corrected SHA256 `b7df0cb99b2d50ed25112da86a11e15e4d22e9409641d505ab8244be344242f9`. That dependency differs from the original first-epoch source only by the two namespace qualifications described above. The other four compact-escape roots remain unchanged. No escape theorem statement, quantifier, witness, or mathematical proof was changed by the correction.

## Exact Tube repair and unchanged geometry

The earlier repair commit `01e465eda0c94ca14b9d1b09c4b5859253b012e9` changed only `NativeTrineRegionalContinuityTube.lean` from its parent `baf93d7f37457573f2edf2d3b93698d021b41c9d`. The Tube is unchanged in the current successor. I compared the actual Git blobs and verified that its complete public theorem statement is byte-identical across that repair. The exact two-line delta is:

```lean
open scoped ContDiff Manifold Matrix.Norms.Operator Topology
```

and, inside the central-region proof,

```lean
have hzClosed : z p ∈ Floer.closedStrip := p.2.1.2.property
```

The first line activates preexisting scoped instances; it does not define a new norm, typeclass assumption, or geometry. `TrineSpatialResidualDomain.lean`, which defines `TrineSpatialFeatures`, and the original `TrineHeightGluingInverse.lean` and `TrineHeightGluingSplicedSource.lean` already use exactly this `Matrix.Norms.Operator` scope. The feature type is the original transverse real time, three physical vector positions and three rotation matrices. Mathlib supplies the existing matrix operator-norm instances in this scope. Using those same instances permits the original central splice smoothness/continuity facts to elaborate with their original feature-space structure.

The physical displacement fibre is separately `TrineArcFibre = EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))`. Opening the matrix scope does not replace this fibre, its norm or its original ball. In particular the full `I.radius`, the original chart radius, and the domain `univ ×ˢ (univ ×ˢ ball (0 : Fibre) I.radius)` are unchanged. No radius shrinks and no new estimate is assumed.

The second line names the original Floer point-domain explicitly. `Floer.closedStrip` is the abbreviation `{z : ℝ × ℝ | z.2 ∈ Icc (0 : ℝ) 1}` from `Floer/StripDomain.lean`. This is precisely the domain expected by the supplied packet's `middle` and `literal` fields. The point `z p` has transverse coordinate `(p.2.1.2 : ℝ)`, so its existing interval-membership proof supplies the statement directly. No alternative strip, extension, boundary, or representative is introduced.

All tube formulas, the arbitrary parameter space and continuous length map, the original pointwise packet family, the source-ray lower bound, all assumptions and the conclusion remain unchanged. The original compactified outer tails and central original splice are the same. The source-level public inventory remains six implementation origins and 24 heads (20 theorems and four definitions). The earlier full geometric Tube review remains applicable with this precise instance/namespace repair; no compiler success is asserted by this source review.

## Exact consumer-domain repair and independent review

The earlier domain-repair commit `0695576bfe0dd96ab302df074eccced557fc11ce` changed only `NativeTrineRegionalContinuity.lean` relative to its parent `01e465eda0c94ca14b9d1b09c4b5859253b012e9`. Its exact change consists of three replacements of the bare name `closedStrip` by `Floer.closedStrip`: the target of the private helper `regional_fullBoundedValue_eqOn_closedStrip`, and the two finite-point membership proofs used by `regional_dist_compactValues_le_dist_readers`. Every other byte is unchanged, including every public theorem statement and the public proof bodies.

This consumer is in the namespace `JainFirst.Pairwise.TrineAmbient`. The parent namespace contains `JainFirst.Pairwise.closedStrip`, defined in `Pairwise/ScalarMaximum.lean` as `Set.univ ×ˢ Set.Icc 0 1`. That nearer name can shadow the opened Floer name. The intended closure API from `Native/BlockC2Geometry.lean` instead uses the original `JainFirst.Floer.closedStrip` predicate `z.2 ∈ Icc (0 : ℝ) 1`. The point `(s, (t : ℝ))` belongs to that domain by the existing `t.property`. The qualification restores precisely that existing API. The two definitions describe the same geometric closed strip, but have different definitional membership expressions; this repair changes no geometric domain or boundary condition.

`trine_class_design` independently compared the immutable predecessor to the corrected source and passed the exact three-reference repair. The report is `reviews/continuity-consumer-closedstrip-delta.md`, SHA256 `97b5f99e4135808ca69f1ec8d510e44ff62f940e73b363d1fb6ae013ebf84a42`. It binds the corrected consumer SHA256 `187ce6d5b323b5fb45ba27424f5f1cd3bcdb187e5af5e57effbed5c4d29944f8` and confirms the same almost-everywhere-to-closed-strip proof, dense finite evaluations, complete compactified square, source identifications, packets, full radius, physical maps, native strips and quotient projection. This exact file hash matches the domain-repaired parent Git blob; the current successor adds only the separately reviewed alias correction below.

A narrow scan of all seven owned sources finds no remaining unqualified `closedStrip` occurrence. All four actual domain uses are explicitly `Floer.closedStrip`. The sole bare `openStrip` in the consumer is unambiguous: the source tree declares only `JainFirst.Floer.openStrip`. Direct spatial-feature continuity occurs only in Tube, whose original matrix norm scope is now active; both coherent bridges already had that scope. This is a check for the specific known namespace/instance failures, not a substitute for Lean compilation or a claim that no other elaboration error can exist.

No declaration was added or removed. The six-origin, 24-public-head inventory, all seven strict targets, and all mathematical contracts remain unchanged. The accepted first compact-escape report and attestation remain byte-identical.

## Exact earlier deprecated-alias repair and independent review

The earlier alias-repair commit `d010a74756087defeed24f3642741535cae8a0d6` changed only `NativeTrineRegionalContinuity.lean` from its parent `0695576bfe0dd96ab302df074eccced557fc11ce`. Its entire byte-level delta is the single replacement `BoundedContinuousFunction.sub_apply` by `sub_apply`, at the existing `simpa only [dist_eq_norm, ...]` step in the private uniform-distance estimate. The rest of the file is byte-identical. All six other owned roots, the imported Selected compact-escape source and every public statement remain unchanged.

This is exactly the v4 compiler's prescribed replacement. In the pinned Mathlib `Topology/ContinuousMap/Bounded/Basic.lean`, the existing `IsSubApply` instance for bounded continuous functions is immediately followed by `@[deprecated (since := "2026-10-20")] protected alias sub_apply := sub_apply`. Thus the old name is an alias of the replacement theorem, and the simplification is the same pointwise subtraction identity. The repair adds no hypothesis, changes no estimate, and does not relax warnings or any other strict compiler setting.

`trine_class_design` independently checked the full immutable sole-path/one-name delta, the pinned Mathlib alias definition, and the actual v4 diagnostic. Its report is `reviews/continuity-consumer-sub-apply-delta.md`, SHA256 `9ce11e35a986f64d19d8e073026950e1deedb280f0f7a329b815e95e30cc861d`. It binds the alias-repair proof `d010a74756087defeed24f3642741535cae8a0d6` and the still-current consumer SHA256 `3d23f713348459ebdaa9d7f23f555e3d390a6071e2b2e2b4acd4e6f757aac3dd`. I independently rehashed all seven current source blobs and verified that the complete consumer file equals its parent with exactly that one replacement. No instance of the deprecated fully qualified name remains in any of the seven owned files.

The full failed-v4 job log is `build/continuity-v4-failed-job.log`, SHA256 `168c1a067a79ee6d1c3bf2f02e585281800ddd41dd25b320be77fa926a8d6d20`. Its observed owned diagnostic is the deprecation at consumer line 103. The log also records successful Tube compilation and successful bounded-memory retries of the two restored-equation prerequisites. These partial successes do not accept the failed package or its downstream roots. The next run still compiles all seven owned roots freshly and strictly; no compiler success is claimed by this source review.

## Exact current proposition-local instance repair

The only file changed by current immutable commit `3ef4622c4de235583424cc1261a04d03568de9b0` relative to its parent `d010a74756087defeed24f3642741535cae8a0d6` is `NativeTrineCoherentEscape.lean`. I independently compared both complete Git blobs. The entire delta is the one-token change `letI` to `let` at the local declaration

```lean
let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
  finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
```

The instance type, supplied proof value and concluding call to `(C.toRegionalFamily hrate).exists_nonstationaryNeck hδ` remain byte-identical. Every public signature and all other proof bytes and options are unchanged. The remaining six owned source blobs and the five accepted compact-escape dependencies also stay unchanged.

This matches the existing pinned linter's semantics. The project pins Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. I read and authenticated `Mathlib/Tactic/Linter/HaveILetI.lean` from that exact Git object, SHA256 `151caff7222c1094995bdf387590b054553b20874238fe2336d9c26dd9eaf73c`. It explicitly explains that ordinary `let` registers local instances in Lean 4; the additional `letI` behavior is value inlining. Its linter checks for a proposition target and recommends `let` because the inlining distinction is immaterial by proof irrelevance.

The target here is the original existential proposition supplying a common nonstationarity neck. The exact same finiteness proof for the complete original carrier remains available to instance resolution. No new finiteness assumption, carrier restriction, datum, packet, correction, radius, neck selection or witness is introduced. In particular the compact-escape theorem itself and all supplied `N`, `hN` and nonstationarity witnesses remain untouched. No linter or strict flag is disabled.

The independent delta report is `reviews/coherent-escape-let-binding-independent.md`, SHA256 `fcf69386fa36121f5f09f581b2637880546aaea2927bae5c470e8b3c9ac2d1f6`; the separate author record is `reviews/coherent-escape-let-binding-fix.md`, SHA256 `e1d91d69338d19bef35082438f40160819d525cd6bac5432502518f725a6c405`. The current coherent-escape source SHA256 is `ebd0c3b8e877d4003f8a4348dee75e7ff9058912ac749eb4a4e41e0d36f77337`. I rehashed all seven current immutable source blobs. A narrow scan finds no other `letI` or `haveI` occurrence in the seven roots. Source-level declaration heads and the 7-root/6-origin/24-public-head inventory are unchanged; actual generated/private declarations remain subject to the executed origin audit.

I also read the actual failed-v5 provider capture and full log: `build/continuity-v5-failed-provider.json`, SHA256 `9b26a0baa09d251df55624552cceed75d42c73097702370fcf7cb12a70aa34cb`, and `build/continuity-v5-failed-job.log`, SHA256 `c1e32d799cd8daeca4b169958578af3a9093dba0ea73fd0bdfbe8bb8c4743aba`. They identify failed run `47680314318`, failed job `146179592061`, helper `00e7143dea3c96d0b27fda49bad4e4a0ba57ecf0`, and the exact style diagnostic at coherent-escape line 59. The strict owned root was not automatically retried. The checkpoint save succeeded, but the overall run is not accepted. A proposed v6 restoration may reuse that checkpoint only as independently guarded per-module progress, with all seven owned roots removed and compiled freshly and strictly; final current-run/provider success and full independent archive review remain mandatory.

## What the actual producer supplies

I read the actual definitions and theorem statements in `JainFirst/Unconditional/TrineCoherentCorrections/{Interfaces,Main,Regional}.lean`, the relevant continuity fields and source proofs, the two current target records, and `blueprint/build.py`'s action/witness validation.

`TrineCoherentCorrectionFamily A hδ Csl` stores one common positive radius, one common positive inverse bound, and one neck. It stores its own right inverses and corrections, with the original packet/offset, equation zero, coordinate-region membership, inverse-range membership, uniqueness, and exponential correction bound. Its `continuous_carried` field is continuity on the entire original source-gauge neighborhood intersected with the ray of C. Thus there is no need to assume a stronger coordinate-continuity property than the actual producer proves.

`C.regionalZero` copies the exact original packet, original offset, selected correction, region proof, and zero equation. `C.toRegionalFamily hrate` uses the original branch geometry, `C.neck`, the envelope `(2 * C.bound * A.error_constant) * exp (-(rate * ℓ))`, and `C.correction_norm`. The readback lemmas for packet, offset, correction, and neck are `rfl`. Neither adapter selects a new Newton zero or uses the old finite family's correction or `native_recovery`.

The general constructor `exists_trineCoherentCorrectionFamily_of_originalPackets` takes

```lean
hInv : UniformSliceInverseAtOriginalPackets A hδ Csl
```

as an explicit final hypothesis. The selected-datum constructor takes the same premise for the same `Csl`. This proposition requires a common bound and neck and a centre-derivative right inverse into the same two-phase slice, together with injectivity on that slice. Its right-inverse/isomorphism variants and the implication to the original-packet form are proved in `Interfaces.lean`. There is no hidden declaration asserting that this premise holds. The original slice-inverse action remains Open.

Relevant producer hashes:

| Source | SHA256 |
|---|---|
| `Interfaces.lean` | `afe1d32c9acbec2a8fe69bc6f385f347a08ac34602ffaf552a680a9e7b57501f` |
| `Main.lean` | `14002783be8dec52f7fedd60cdfe7f5fac47cb1432b5ae295f82025374ad2c3d` |
| `Regional.lean` | `6d92a77108f6ae14d1eb45a73a04771a95253bb4910fc9a71d38e273fab3b336` |
| `Continuity.lean` | `623e76b3582eeb4ef17aa7a5fab23f7f4eb60a651c96311a926199bafa46d577` |
| `Audit.lean` | `779c1306955d01daa89501b7c72e050adc6cf767dc6b913cb97cfaef56ede8b9` |
| `RegionalAudit.lean` | `3993b8f8c0ad17920bf150b88008c0f60c4d3a941a046a13810cf1cf5411876c` |

## Continuity bridge

The four new public theorem heads are under `JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily`:

- `continuous_regionalSourceCoordinates`
- `continuous_physicalMap`
- `continuous_recoveredStrip`
- `continuous_quotient`

The coordinate theorem's nested-subtype inclusion sends a neck on a later ray into precisely the original gauge neighborhood at precisely the same base neck, and equips it with the proof `C.neck ≤ ℓ`. It is the continuous original `regionalSourceParameter` followed by subtype introduction. Composing `C.continuous_carried` with this inclusion produces exactly the earlier regional-coordinate function. The field projections, source identifications, correction values, and real neck coordinates are definitionally identical; the different proofs of neck inequalities are proof-irrelevant.

`continuous_physicalMap` concludes continuity of the literal `(originalPacket ...).tube.map (C.correction ...)` in the continuous-map space on the full compactified square. It does not merely prove pointwise or closed-window continuity. The original full radius, tube, source gauges, chart, moving planes, alignments, datum, weight and full chord endpoints stay fixed. Its conclusion applies already at `N = C.neck`, and also on any supplied later ray.

`continuous_recoveredStrip` uses the recovery of the same regional zero and the exact `rfl` map identity. Continuity then uses the original induced strip topology. `continuous_quotient` composes with the original `stripPoint` projection; it retains the supplied nonstationarity witness and uses the original translation quotient. Neither quotient compactness nor a new quotient topology is assumed. The positive rate and weight appearing in the recovery APIs are the original selected ones.

This fully implements the mathematical conclusion of `gluing-smoothness--trine-coherent-native-continuity` for its supplied C. In particular, a new smooth-recovery premise should not be invented: the bridge applies the accepted all-packet regional recovery to these actual zeros.

## Compact-escape bridge

The two new public theorem heads, in the same C namespace, are:

- `exists_nonstationaryNeck_of_originalLocalPacket`
- `exists_neck_quotient_outside_compacts_of_originalLocalPacket`

The first applies the regional nonstationarity theorem to `C.toRegionalFamily`; finiteness of the entire broken-configuration carrier comes from the same original selected packet, not an additional finiteness hypothesis or a restricted list of branches.

The second applies the selected original-packet regional escape theorem to that same forgetful projection. It retains the user's supplied common neck `N`, proof `hN`, and nonstationarity function `hNonstationary`. Its new threshold `T` satisfies `N ≤ T`; the eventual quotient uses literally `hNonstationary b ℓ (hT.trans hℓ)` and the corresponding composed original neck proof. It therefore restricts the same family beyond the supplied nonstationarity threshold. It does not replace the input threshold by the newly constructed one from the companion theorem.

The compact sets are an arbitrary dependent family over pairs of **full** original Hamiltonian chords; the output is uniform over every member of the complete broken carrier. This is stronger than the recorded single-pair compact-set formulation: a prescribed compact at one pair is included by using the empty compact set at the other pairs. The quotient is the original unbroken native nonstationary quotient. No properness, injectivity, gluing collar, or local coverage is inferred.

Thus the escape application is fully discharged relative to the same C and its recorded supplied nonstationarity threshold. The companion proves the existence of an appropriate threshold from C and the original packet, but this review does not promote or claim the separate `strip-gluing--trine-coherent-nonstationarity` action.

## Expanded audit

The audit imports all six implementation modules both publicly and with `import all`, lists the exact six new theorem heads under their actual C namespace, and requires their true module owners and theorem kind. The earlier four-origin inventory is unchanged. The declared totals are six owners and 24 heads, partitioned into 20 theorems and four definitions.

It enumerates the environment's actual module-origin declarations, including private and generated declarations, and recursively checks the axiom closure of each against exactly `propext`, `Classical.choice`, and `Quot.sound`. Missing/non-exported heads, wrong owners/kinds, duplicate heads/owners, empty origin inventories, and unexpected axioms fail. Source review confirms these checks; only actual execution can establish their results. The new consumer audit is not itself a replay of every producer constructor's axiom audit: it audits the declared consumer origins and their recursive closures.

## Compiler/axiom evidence: precise limit of this review

The tracked `blueprint/evidence/trine-coherent-corrections-referee.md`, SHA256 `69933aa7d6d91a4e48c5f0ee33bd11eec774bef3f6dbf6efa8348020a13f331e`, reports strict builds of all nine producer/adapter modules, 61 enforced audit guards plus nine regional guards, and an independent compiled referee check. Its quoted referee receipt reports exit zero with `lean -j 1 -M8192 -DwarningAsError=true` and Lean 4.36.0.

I verified that the actual source contains 61 and nine `#guard_msgs` commands respectively, with expected three-standard-axiom results, and found no `sorry`, `admit`, `native_decide`, `unsafe`, or custom axiom declaration in the nine producer/adapter source files. The explicit `hInv` parameter is visible in the actual constructor proof. I did **not** locate, authenticate, or replay the referee's untracked receipts/artifacts; the strict producer-build claim remains attributed to the tracked referee evidence. No compiler was run in this review. The forthcoming bridge build and independent archive verification are separate acceptance gates.

## Exact application status recommendation after acceptance

`blueprint/build.py` requires every direct prerequisite to be Proved before an action can be Proved. A Conditional action must instead name a nonempty list of unfinished direct inputs and give their mathematical meaning. Both target records currently have the coherent-corrections action as a direct input; the source-identification input is Proved, while the corresponding recovery/nonstationarity application is still Open. The validator also requires retained witness roles to come from prerequisites and forbids silently replacing a witness attached by a direct input. The two current target records have no explicit `witnesses` map, and nothing in this update should add a new selector or change a selected witness.

For **both** existing targets, after compiler/artifact acceptance use a single direct conditional premise of the following mathematical meaning, preserving all existing `needs` arrows:

```json
{
  "node": "strip-gluing--trine-coherent-corrections",
  "hypothesis": "The same once-selected coherent local-S correction family C over the original selected datum, weight, rate, complete matching-pair carrier, original packets, offsets, branches and source gauges, with its common constants and neck, its selected corrections and vanishing exponential bound, and its fixed-source coordinate continuity, as specified by strip-gluing--trine-coherent-corrections. All conclusions restrict this same C; no family or slices are selected again."
}
```

For continuity, the proof derives the required full-square physical-map continuity and actual native-recovery continuity directly from that supplied C. For escape, the statement retains any supplied original nonstationarity threshold exactly; the companion also derives the existence of such a threshold from C and the original selected packet. Evidence should state this, while leaving the adjacent action's status alone. There is no reason to invent an additional unsupplied analytic premise merely because that adjacent application node has not yet been updated.

The ultimate open analytic input is the uniform isomorphism on the **same** selected two-phase slices, already recorded upstream in C's Conditional premise. It is not a direct `needs` input of either consumer, so adding it directly to `conditionalOn` would violate the current graph contract and would be unnecessary. Nothing here proves that inverse or changes its status.

The paper-facing correspondence remains the stated gluing-end/collar prerequisite: continuity and escape of the same correction family. No manuscript correction is indicated by these attachments. They do not prove injectivity, local fullness, or the completed collar construction.

