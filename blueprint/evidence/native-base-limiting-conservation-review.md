# Independent review: native base limiting conservation

## Current review status and recovery venue (6 December 2026)

This is an independent mathematical and contract review of the ten implementation
modules listed below. The original reviewed source snapshot was the working tree at
repository HEAD `77275f4a670fddb5b57da39456b305905dbfb332`, including upstream
main `3b57380`. The reviewed ten implementation sources and the scoped Core
omissions described below are unchanged. The ten-source fingerprint, rather than
HEAD alone, identifies the reviewed implementations; its unique table and aggregate
below are preserved without alteration. This recovery refresh does not repeat the
completed mathematical review of those unchanged sources.

**Source-review conclusion:** no mathematical or same-witness contract blocker
was found in this snapshot. The code constructs the missing base-stage energy and
integral-class conservation and combines it with the existing proper-stage
consumer, at one initially selected datum and weight. It also constructs the
original ordered profiles to which that consumer applies.

**Current verification condition:** the original scratch workspace was reset.
Its local toolchain, compiler outputs, raw strict receipts and live runtime are
unavailable in the recovered workspace. The eight-root/twelve-module checkpoint
and receipt identities recorded below are historical observations from before
that reset. This refresh does not claim that those missing raw receipts were
recovered, that their local outputs were revalidated, or that a current local
compiler queue exists. The published proof sources remain available.

The earlier hosted diagnostic attempt,
[run 47597719407](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47597719407),
failed before any of the eleven owned strict roots or fourteen required source
replays completed. It supplies diagnostic and inherited-progress provenance,
with **zero owned strict-root credit**. Its original diagnostic-only and donor
contracts remain historical and are not upgraded into final proof acceptance.

The second hosted attempt,
[run 47626776705](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47626776705),
used workflow commit `01e4e9fd5f08aa170db4424e6555bc35afc1d424`. The inherited
`TorusAlgebraBaseChange` module passed with the repaired isolated 10,000 MiB cap.
The run then failed in the inherited
`JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives` module with an
interpreter `lean::memory_exception`. The completed job log reports 8,962
initially reused modules and 316 successful fresh inherited project compilations,
reaching 9,278 of 11,608 modules: 8,292 external modules and 986 project modules.
It contains no successful owned strict-root or affected source-replay invocation.
These are historical scheduler/log observations, not final proof acceptance;
the run's raw replay-status file and compiler receipts were not downloaded for
this refresh. The same-epoch incremental cache was saved, and all three artifacts
were uploaded. The proof-evidence artifact was explicitly invalid because the
full driver gate was incomplete. This attempt therefore supplies **zero owned
strict-root and zero required affected-replay credit**, with no owned theorem
failure reported.

The third hosted attempt,
[run 47628437713](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47628437713),
used workflow commit `62dac78a75c869e796d968d148e361b376e3b507` and workflow tree
`35848d54cfb68d3119541d06fc6fc51c55fd3dbb`. Its completed log exposed a cache
restore-order bug: the original unsuffixed exact key was selected ahead of newer
same-epoch generations, so the run began with 8,962 reused modules instead of
the second run's 9,278-module checkpoint. It completed 451 fresh inherited
project compilations and reached 9,413 of 11,608 modules, including 1,121 project
modules. `StationaryStripRepresentatives` passed at the isolated 10,000 MiB cap;
the next inherited resource failure was an interpreter `lean::memory_exception`
in `JainFirst.Floer.V4.PairExistence.StationaryStripTrace`. The completed log
contains no successful owned strict-root or affected source-replay invocation.
The run saved a new same-epoch cache of 257,687,752 bytes and uploaded an explicitly
invalid proof-evidence artifact because the full gate remained incomplete. These
are historical log/cache observations, with **zero owned strict-root and zero
required affected-replay credit**, not final proof acceptance or recovered local
raw receipts.

The fourth hosted attempt,
[run 47630809739](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47630809739),
used workflow commit `fdfc79d67a05101baa8ad48c4529ddfbae540e33` and workflow tree
`db07ea3951506187bdd842d2efd9170fd24a2324`. Its completed provider log again reports
restoration of the original unsuffixed legacy cache and 8,962 initially reused
modules, despite the visible restore inputs listing the same-epoch `-run-`
generation prefix first. Thus the intended generation priority did not restore
the previous 9,413-module checkpoint; the discrepancy's root cause is not
established by that log. The run completed 586 fresh inherited project modules
and reached 9,548 of 11,608 modules, including 1,256 project modules. All three
previously isolated modules passed. Two inherited modules then failed with the
exact interpreter `lean::memory_exception` diagnostic:
`JainFirst.Pairwise.TrineKleinHilbertFamily` and
`JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedInverse`.

The fourth run saved a same-epoch checkpoint of 290,125,059 bytes and uploaded an
explicitly invalid proof-evidence artifact because the full driver gate remained
incomplete. Its completed log contains no successful owned strict-root or
required affected-replay invocation, so it supplies **zero owned strict-root and
zero required affected-replay credit**. The recovered provider-log summary has
SHA-256 `203183e90cf354af29d89c20edfad5959ab818b0c18b927e2a4064dedd792af7`;
its bundled raw provider records and log match their recorded hashes. The run's
replay-status file and artifact contents were not downloaded or adopted for this
refresh. These are historical failure and progress observations, not proof
acceptance or recovered local compiler receipts.

The fifth hosted attempt,
[run 47634734963](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47634734963)
and [job 146035145022](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47634734963/job/146035145022),
used reviewed workflow commit `49d72d46b34dda176691b6569e4bd24773d4335f`, workflow
tree `68c0422932199ae7df6699c711b542ba22e5fc4f`, and immutable proof source commit
`1cabafaff1e8a0c9833e419511dd08a774218a27`. It completed with failure using the
same reviewed implementation fingerprint and pinned Lean 4.36.0 distribution.
The bounded retry code, previously published as an unactivated draft, was
activated in this run.

The reviewed retry permitted one isolated 10,000 MiB attempt for an inherited
project module with an unchanged 4,096 or 6,144 MiB baseline only after its exact
observed memory diagnostic and failed direct-compiler receipt. It drained the
queue, rechecked unchanged inputs and required the recorded resource admission;
it preserved the original failed receipt and log bytes in the retry evidence.
Owned strict roots, external modules and modules already at 10,000 MiB could not
enter this path. Independent code/package review, fifteen synthetic tests and
twenty-three tamper variants checked by both receipt policies supported this
resource-control change. Those synthetic checks supply no Lean proof credit.
The full source/compiler epoch, strictness, fresh-output, recursive-replay, axiom
and evidence-acceptance gates were unchanged.

The completed fifth-run log again shows the original legacy cache restored,
with 8,962 initially reused modules despite the ordered generation-prefix
restore inputs. It records 939 distinct successful fresh inherited project
compilations, reaching 9,901 modules: 1,609 project and 8,292 pinned external.
All sixteen eligible inherited memory retries succeeded at 10,000 MiB, each
with the other workers drained. The first owned strict target,
`JainFirst.Pairwise.NativeBaseStageLimitingFredholm`, then failed at its initial
4,096 MiB budget. The owned-target policy correctly refused an automatic retry.
The completed log reports **zero successful owned strict roots and zero
required affected replays**. The incomplete proof candidate was rejected,
and the run saved a fifth-generation checkpoint of 368,979,699 bytes. The
cache-selection discrepancy remains unresolved by this log.

The provider-log summary has SHA-256
`59373815b014fe1ae051dee5d2b0086ac068a7e9a9da1c73b8c2a9bcf7e03551`.
The subsequently authenticated diagnostics artifact `15984775926`, ZIP SHA-256
`edbcc51bcb9c40100752b4c53e2ff60ea7154cfab40090d201475face2e358a8`, supplies the
actual failed owned invocation. Its preserved
[raw receipt and log](native-base-limiting-conservation/hosted-fifth-failure/manifest.json)
record `-j1 -M4096 -DwarningAsError=true`, stable source/import snapshots and
exit code `-6`; the complete 196-byte log contains only the exact interpreter
`lean::memory_exception` diagnostic. The failed receipt's SHA-256 is
`0647e1aef5011a72ef46e7f4ea289df01e52a99daca2f335b1581e8af5fe322b`.
This is preserved failed-run evidence, with no successful-compiler or
action-status credit and no recovery claim for the lost local strict receipts.

The current execution is the activated sixth hosted attempt,
[run 47643328669](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47643328669),
observed in progress at workflow commit
`5319684cbfc11e3a63c612e1a8a5dd19be8e2807` and workflow tree
`85ffb582b8caa471ab3e13b25f9e9ac27d99b7fb`. Its independently reviewed
resource-only repair gives exactly the eleven owned strict targets an initial
isolated 10,000 MiB command, retaining warning-as-error compilation and the
prohibition on automatic owned retries. Its restore policy names the exact
fifth-generation checkpoint and requires its actual matched key before the
compiler queue starts. The actual run passed that matched-key guard and entered
compilation. Its restored/validated module count and final result have not yet
been observed at this refresh. This run still compiles immutable proof source
`1cabafaff1e8a0c9833e419511dd08a774218a27`, before the dependency change in
upstream main `0646e09b9d3f3e460572095e3346bf4be375ceaf` reviewed below.

Twenty-three synthetic tests and the independent reviewer's rerun passed for
the unchanged published repair. They check the resource and evidence policies,
not Lean proof acceptance. The inherited retry policy, proof sources,
source/compiler epoch, all twenty-one fresh modules, fourteen recursive
certificates and exhaustive audit gates remain unchanged. No successful owned
compilation, full candidate or final acceptance is inferred from activation.

**Final conservation verification remains incomplete.** This opening execution
history supersedes run-status references in the earlier mathematical
compatibility checkpoints below. For the active old-source attempt, the scope
is eleven fresh strict roots and fourteen fresh
recursive source replays, whose union contains twenty-one distinct modules.
Every attempt clears those outputs and receipts before compilation. The new
separate candidate format must preserve all six outputs for each of those
twenty-one modules, the full 11,608-module source/configuration DAG and artifact
inventory, all 3,316 project receipts and logs, and the 8,292 pinned external-cache
module inventories. These numbers specify the gate; they report no newly passed
checks. The actual audit must still cover ten implementation origins, all their
declarations including private/generated declarations, the exact thirty-five
required public heads and declaration kinds, and only the three permitted axioms
`propext`, `Classical.choice` and `Quot.sound` recursively.

Those old-source counts do not certify the newly merged checkout. The changed
`NativeBaseStageRegularProduct` is inside that recorded dependency DAG, and its
new import reaches `NativeBaseStageRetainedProductChoice`,
`NativeBaseStageInitialProductModel` and `NativeBaseStageLocalSectionModel`.
Final acceptance of current main requires a reconstructed current source DAG
and fresh verification of its affected closure, with the strict roots, full
provenance and exhaustive audit retained. Independent source reconstruction
finds 11,611 modules: 3,319 project and 8,292 pinned external modules. The new
ten-module migration cone combines with the preserved obligations to require
twenty recursive replays and twenty-seven distinct fresh modules, including
all twenty-one old obligations. These are source-analysis requirements, not
successful compiler counts. The source-epoch transition is not activated at
this checkpoint; a successful old-source candidate would not constitute
current-checkout acceptance.

The published inherited-retry policy, sixth-run resource repair and complete
candidate exporter/offline verifier have received independent code review.
A candidate pass still has `accepted = false`.
Final acceptance additionally requires authenticating the actual provider run,
job, artifact and complete ZIP digest; comparing packaged helpers with the
workflow commit; running the independent offline verification with those external
identities; and comparing the complete source/configuration DAG with the final
proof checkout. The two claimed actions remain Open in this refresh, and the
conditional recommendation below remains subject to those gates.

The preceding upstream checkpoint `e66e6124eb23df3d5abc396c71b841340928ff83`, compared with `3b57380`,
adds `NativeBaseStageQuotientFredholm.lean` from `4f4c1dc` and changes coordination
prose. It changes no existing Lean proof, configuration or graph contract.
The new module constructs a certified Fredholm completed physical section for
every actual base strip at the retained weight. Its observed-quotient and
chart-coverage results explicitly assume surjectivity of that exact certified
section. That explicit parameter is not an outstanding surjectivity theorem:
the existing `BaseCorrection.Onto.baseSectionOnto` supplies it for every such
certified section under the same original-packet and base-cap hypotheses, as
spelled out in the current compatibility review below. This composition does
not identify that section with this review's indexed base chart. The required
comparison of those chart derivatives remains separate from conservation.

### Compatibility with the merged cylindrical rigid-finiteness contribution

The subsequent upstream review covers main
`5b22be650b712f289e7d4d5f4cc0df45227412f2`, including PR #15, and its clean merge
into proof HEAD `c828908e6c8e7cbfc2a6c656d47bf2eaa2bb3766`. Relative to the
preceding checkpoint, that contribution adds eleven production
`NativeCylindricalRigid*` modules. Its only edit to an existing production Lean
module is in `JainFirst/Unconditional/CrossBlock/Mass/BubbleCostSphere.lean`:
the import of `Unconditional.Extraction.BubbleEnergy.SelectedBubbles` is replaced
by `Native.BlockC2SphereDegree`, without changing a proof body. That edited module
is outside the entire recorded 11,608-module conservation closure. All 3,316
project source hashes and all three root configuration hashes in that recorded
DAG still match the merged proof checkout. This check compares source/configuration
bytes; it does not recover the lost local compiler outputs or grant a new strict
pass.

The complete records and reviewed hashes of `energy-equality`,
`class-stabilization` and `mixed-regularity--selected-weight` are unchanged. The
upstream graph retains 607 nodes and 1,392 prerequisite arrows. Its one changed
action, `cross-block-equation--rigid-finiteness`, is now Conditional on the original
same-selection relative energy-index identity and all-strip regularity. The
totals at that checkpoint were 487 Formalized, 115 Open and 5 Conditional. Preserve
that contributor's conditional proof credit, hypotheses and recovery-evidence
limits; this review does not broaden them.

The manuscript, frozen graph geometry, template, blueprint builder and root
configuration are unchanged by this upstream delta. The existing conservation
metadata integrator passes its new-upstream baseline check, and all fifteen
documentation replacement anchors remain uniquely available. Its counts are
derived from the integration baseline; no integration-helper change is required.
The conservation status changes remain subject to the pending hosted and final
acceptance gates above.

### Historical compatibility checkpoint: index and joint-cap formulas

The next reviewed upstream checkpoint is
`9fc06f4be5705c571a337aa42af89cadc12f5294`, merged into proof HEAD
`88a5199431d8e7c602e3ca46dd4d80585f472c7e`. Relative to `5b22be6`, it adds the
three modules below, two scoped evidence JSON files and coordination updates.
It changes no existing Lean source, root configuration, manuscript, graph
contract, source-audit record or frozen geometry. None of the three new module
names occurs in the conservation DAG or its import list. All 3,316 recorded
project source hashes and three root configuration hashes still match this
checkout; the external dependencies retain the same manifest pins. The original
three reviewed action records, 607-node/1,392-arrow graph and 487/115/5 status
totals are unchanged. The metadata integration baseline and all fifteen
documentation anchors remain valid. These are source/contract compatibility
checks, not a new local compiler replay or acceptance of the pending hosted run.
The statements below describe those modules at that checkpoint; the current
composition and remaining scope are updated in the following subsection.

`Native.StripObservedIsolatedIndex` proves that an open chart at an isolated
point, centred at zero in a real normed vector-space model, has zero model
dimension. Its `index_eq_one_of_isolated_phase_kernel_chart` then proves
`D.index = 1`, given Fredholmness and surjectivity of `D`, a normalized translation
vector `orbit` with `D orbit = 0`, and a genuine open partial homeomorphism from
a supplied topological carrier into the exact kernel of
`D.comp slice.ker.subtypeL`. It constructs
the dimension/index deduction from those data; it does not construct the native
quotient chart or prove surjectivity of the derivative supplied to it.

This distinction matters for the actual `strip-compactness--isolated-index-one`
consumer. Its proper-stage theorem `selectedStage_index_one_of_isolated` was
already available for the same retained section under its onto hypothesis. The
remaining empty-stage conclusion names the derivative of the realized base
product chart from `mixed-regularity--base-stage`. The earlier certified-section
quotient producer has an onto parameter for its exact `CompletedPhysicalSection`,
discharged by the existing same-packet certified-section onto theorem. Combining
those APIs with the generic isolated-chart theorem gives the route to the index
of that certified section; it does not identify it with the prescribed realized
base product chart or this contribution's `selectedBaseSection`. The remaining
consumer obligation is the prescribed base-chart/index attachment, including
any comparison with that certified section or a direct construction on the
prescribed chart. It is not a missing certified-section onto theorem or a
missing generic isolated-chart dimension argument.
No such comparison is silently added as a conservation hypothesis.

`Pairwise.NativeBaseStageRelativeIndexAttachment` proves the exact normalized
product derivative's index sum and the corresponding finite-profile index
deficit, assuming that each supplied local operator is onto and has a
finite-dimensional kernel. Its `baseProductSectionChart_index` applies that sum
to the literal `baseProductSectionChart` constructor at the matching normalized
centre, with the supplied local derivative identities; it does not construct
those local onto hypotheses. These are proved analytic
constituents of `local-index-gluing--base-stage`. That module alone did not
supply a native relative Maslov formula or compare an independently selected
chart with our retained local index witnesses; the later energy-to-Maslov
formula and its composition with our local system are recorded below.
Our existing product Fredholm/index theorem needs local
Fredholmness, without an onto premise, so the new result is not a replacement
that removes an assumption from this conservation proof.

`Pairwise.NativeCylindricalJointCapAssembly` combines the retained two-parameter
Fredholm windows, both `EndTupleWeight` properties and three buffered planar gap
inverses under one positive cap chosen before the weight and both parameters.
Its selector form preserves an arbitrary supplied `Acceptance δ` without later
shrinking the selected weight. The continuation specialization adds the proved
package for the original seed references; it does not transport that package to
every `Q.data p` or complete the full retained-member spectral/continuation
attachment required by `cylindrical-test-curves--end-family-weight-cap` at this
checkpoint. The subsequent member spectral addition is recorded below.

The upstream evidence records strict checks and standard-three axiom guards for
these additions; their compiler outputs are not adopted by this review. Their
proof credit and the active Quadradot base/index/cap and cylindrical native-zero
claims remain separate. The current scope below supersedes any broader reading
of the historical remaining-attachment caveats. No manuscript correction or
conservation source/fingerprint change is indicated by these additions.

### Historical compatibility checkpoint: native Maslov and proper-stage quotient coverage

The upstream baseline at this checkpoint was
`19b9519df9f6eda78c67d20b1b043022a3a378d1`, merged into proof HEAD
`a120a81e2384bec4c911821273b1e823741b1632`. Relative to `9fc06f4`, it adds eleven
Lean modules and extends `NativeCylindricalJointCapAssembly.lean`. None of those
new or edited modules occurs in the recorded conservation source DAG or its
import list. All 3,316 project source hashes and all three root configuration
hashes still match the immutable hosted-CI source epoch. The 8,292 external
modules remain bound to the unchanged manifest and bootstrap pins; this check
does not claim a new local replay of their compiler outputs. The paper is
unchanged. The ten implementation sources, exhaustive audit source and unique
fingerprint below are unchanged.

The exact records and reviewed hashes of `energy-equality`,
`class-stabilization` and `mixed-regularity--selected-weight` remain unchanged
in the active graph, catalogue and source audit. The upstream graph then had
608 actions and 1,404 prerequisite arrows: 489 Formalized, 114 Open and
5 Conditional. It credits the retained cylindrical diagonal transfer and the
proper-stage native quotient coverage, and adds a separate Open base-stage
coverage action. Its updated frozen records, geometry, layout areas and lock
are the protected integration baseline; the earlier 607-node geometry is not
restored. All 608 active contract hashes and 1,596 source-audit hashes match
the current files. The unchanged conservation integrator passes its baseline
check against this main commit, and all fifteen documentation anchors remain
unique. These read-only checks require no helper, status or graph edit.

**Certified completed base sections already have onto derivatives.**
`BaseCorrection.Onto.baseSectionOnto`, whose full scope is recorded in
`coordination.md`, applies to every original base strip and every
`CompletedPhysicalSection` with certified tails, at the same `OriginalLocalPacket`
and positive weight below `BaseModelWeightCap`. It includes stationary strips
and requires neither a broken pair nor `AllStripsRegular`. The constructor
`exists_baseStage_quotientFredholmSection` supplies such a certified section
and Fredholmness for an arbitrary base strip; `base_height` supplies the exact
Hamiltonian equality needed by the onto theorem. Thus the `hOnto` parameter of
the existing observed-quotient producer is filled by these APIs for the same
section. The conservation selector already retains that original packet and
base cap. The producer's separate end-jet, rate and nonstationarity hypotheses
remain as stated; the presence of its `hOnto` parameter is not evidence that
certified-section surjectivity remains unproved.

This gives the existing observed-quotient construction for that certified
section, and the generic isolated phase-kernel chart theorem applies to its
own derivative once those stated inputs are supplied. It does not, by itself,
compare that derivative with the prescribed realized base-product chart or
with this contribution's `selectedBaseSection`. The precise outstanding
`strip-compactness--isolated-index-one` attachment is to the base-product
derivative named by that consumer, through a proved comparison or a direct
construction for that chart. No missing certified-section onto theorem is
being assigned to that remaining work.

**The native Maslov identity now composes with the retained local indices.**
`NativeBaseStageRelativeEnergyMaslov.nativeBaseMaslov_eq_sum_localIndexDefect`
proves that the native determinant Maslov number of the literal original
source-minus-matched-chain closed class equals the sum of local index deficits,
from the corresponding literal local energy identities. For our
`S : LocalIndexSystem (F.data aL) δ`, its `hLocalEnergy` is precisely
`S.relative_energy` applied to `localBaseStrip` of the source and each chain
member; `congrArg (localBaseChord ...)` supplies every full chord match. Taking
`sourceIndex v := S.index (localBaseStrip ... v source)` and the corresponding
profile indices therefore gives

\[
\mu_{\mathrm{native}}(\text{source-minus-chain})
= \operatorname{baseIndex}(\text{source})
  - \sum_i \operatorname{baseIndex}(u_i).
\]

The finite-sum rearrangement is the one already used by the base energy
deficit proof. The same initial local-index cap already includes `κR` from
`exists_trineHeight_family_uniform_relativeChain_energy_index`; no later
weight reduction or new packet is needed. Together with
`selectedBaseSection_index`, this identifies the deficit of our retained
indexed sections with that native Maslov integer. A native Maslov link is
therefore available for those witnesses. What remains for
`local-index-gluing--base-stage` is its exact derivative/chart assembly with
the realized base-product witnesses prescribed throughout its consumers,
including any required comparison with the separately supplied onto charts.
The new identity does not assert such a chart comparison.

**Proper-stage native coverage is now credited at its full realized-chart
scope.** `selectedMember_nativeQuotientCoverage` constructs an actual
`StripChart.Realized` covering every original proper-stage native quotient
point under the supplied `StageWeight` and `AllStripsRegular`. Its stronger
centre theorem restricts exactly the retained section, keeps one chosen phase
slice, constructs nearby-zero orbit vectors, regular sliced coordinates and
smooth phase fixing. The upstream action
`mixed-regularity--native-quotient-coverage` is consequently Formalized for
`stage ≠ ∅`. At this checkpoint the newly split
`mixed-regularity--base-native-quotient-coverage` was Open with the same
family and weight. Its requested realized-chart interface includes the full
nearby-zero slice/index clauses. An `ObservedNativeQuotientAt` chart alone
did not close that stronger interface; the later full construction is credited
in the latest checkpoint below. No smooth
transition atlas between centres is added as an extra obligation: the
consumer coverage interfaces use the original topological quotient charts.

The extended `NativeCylindricalJointCapAssembly` now includes actual physical
end-spectral realizations of every compact end-family member under one common
cap, together with the existing joint Fredholm windows, false/image end-weight
properties, planar inverses and seed-reference continuation package. The
retained diagonal transfer is separately Formalized for the literal retained
families, conditional on the original end-regularity premise and under its
uniform cap. At this checkpoint the whole
`cylindrical-test-curves--end-family-weight-cap` action still required the
member final-frame/rate and full window assembly; member end-spectral
realizations were already available. The latest checkpoint below records the
completed cap and the distinct continuation-homotopy scope that it does not
claim. These upstream contributions keep their own proof credit and evidence
boundaries.

The compositions in this subsection are source-checked interface comparisons.
This review adds no compiled corollary, adopts no new compiler receipt and
claims no additional status credit for them. The fourth hosted conservation
run and its provider, offline and final-checkout acceptance remain pending as
described above. No conservation hypothesis, fingerprint, paper passage or
other contributor's lane is changed by this compatibility refresh.

### Compatibility checkpoint: main `25c6a09`

Reviewed main `25c6a09df9f53d61788f7c3042b6f4b88a4789dc` is merged at proof HEAD
`3446f763d09d4c937a1514164f627f11d0fe1819`. Earlier compatibility checkpoints
retain their dated scope. All 3,316 project source hashes in the recorded
11,608-module conservation DAG still match; external dependency pins and all
three root configurations are unchanged. The six added Lean modules lie
outside that DAG and its import list; no existing Lean source changes. The
three reviewed action contracts, implementation/audit sources, unique
fingerprint and fifteen integration anchors remain unchanged or valid. The
integration baseline check passes. Frozen records, lock, layout, layout areas,
manuscript, builder and template are unchanged relative to `19b9519`.

The graph has 608 actions and 1,404 arrows: 491 Formalized, 112 Open and
5 Conditional. Preserve the newly Formalized retained-family stationary and
cross regularity; their all-strip consumer receives evidence and remains Open.

`Analysis.index_eq_of_local_section_morphism` now supplies abstract derivative
index transport from an actual local commuting section equation, a source
change with invertible derivative, a fixed bounded linear target isomorphism
and matching centres. It constructs none of those changes or equations for
the prescribed base charts and has no current consumer outside its own file.
The remaining base obligation is that concrete chart/change/equation
attachment. This checkpoint adds no compiler credit or status promotion.

### Compatibility checkpoint: base coverage and the cylindrical weight cap

Reviewed main `f96b15250e07d95df2c95f76db7aa7f511c15c0d` is merged at proof HEAD
`11986ed92f5686adc6f5546f5d5c7e50232a3bfa`. Relative to `25c6a09`, eleven Lean
modules are added and no existing Lean source changes. None of the additions
occurs in the recorded 11,608-module conservation DAG or its import list. All
3,316 project source hashes and three root configuration hashes match, and
the external dependency pins are unchanged. The exact three reviewed action
contracts and their catalogue/audit copies, implementation and audit sources,
and unique fingerprint are unchanged. The current-main integration baseline
and all fifteen documentation anchors pass. The manuscript, protected frozen
records and geometry, builder and template are unchanged by this delta.

The graph retains 608 actions and 1,404 arrows, now with 493 Formalized,
110 Open and 5 Conditional. Upstream promotes only
`mixed-regularity--base-native-quotient-coverage` and
`cylindrical-test-curves--end-family-weight-cap`, preserving both original
contracts and prerequisite lists. Both are now Formalized; the earlier Open
descriptions above record their historical checkpoints.

**Base realized native quotient coverage is available at our original weight.**
`NativeBaseStage.baseStage_realizedNativeQuotients_of_originalLocalPacket`
constructs a `StripChart.Realized` covering every original base quotient point,
for every complete base chord pair and every ordinary member, from the supplied
`OriginalLocalPacket`, `BaseModelWeightCap` and `δ < cap`. The ambient end jets
and a rate above the existing `δ` are derived from that packet. The proof uses
the certified completed section's established onto/Fredholm properties,
constructs the same-phase native embedding and nearby shift orbits, and supplies
the full realized-chart clauses, including the sliced derivative/index data at
nearby zeros. No extra ambient-rate cap, index or isolation premise, smaller
weight, or second packet selection is imposed. Our
`selectedWeightOrder_with_originalPacket_limitingIndex` already returns its
packet and base-cap hypotheses, so this producer applies directly to the same
`F`, `aL`, `δ` and every `P` retained by that selector.

**The full retained-member weight cap is available before selection.**
`NativeCylindricalCommonWeightPicker.exists_completeCylindricalWeightCap`
combines both end-weight properties, all joint ordinary member windows, the
three buffered planar inverse bounds, compact physical/final-frame spectral
realizations with the same gaps, compact member rates, and the actual cylindrical
member endpoint spectra/rates for both required profiles. It also retains the
every-certified-product-frame bound, conditional diagonal transfer and the
existing seed-reference continuation package. The compact and cylindrical
member rate transports keep the original witness rates while restricting
neighbourhoods inside the common protected sets.

For compatibility with conservation, first obtain this positive cap `β` for
the fixed cylindrical height, collar and literal families. Pass that `β` to
`selectedWeightOrder_with_originalPacket_limitingIndex`, then apply the cap's
universal conclusion to the returned literal `δ`, `F` and `aL`. This preserves
our `LocalIndexSystem`, base cap and every other field of that one original
selection while adding `OriginalPacketCylindricalWeight`. Invoking a second
packet picker is unnecessary. With the stated `CollarEscapes` hypothesis,
`endTuple_and_diagonal_residual_of_originalPacketWeight` also gives one residual
set of end parameters carrying the end-tuple regularity and both diagonal
transfer conclusions at this same weight.

The remaining base index attachment concerns the exact prescribed realized
product-chart derivative and any comparison with the certified completed
section or our `selectedBaseSection`. These additions supply no such local
section change or commuting equation; `local-index-gluing--base-stage` and
`strip-compactness--isolated-index-one` remain Open at this checkpoint. Generic
base quotient coverage and certified-section onto are no longer missing
ingredients. Separately, the cylindrical cap does not construct continuation
homotopies with the selected-member endpoint values or establish windows and
estimates for those moving-boundary/homotopy equations. Its ordinary member
windows and endpoint rates must not be described as still unproved. At this
checkpoint, selected comparisons, diagonal assembly and final all-strip member
selection retained their separate owners and scope. The next checkpoint records
completion of the latter two; selected comparisons remain separate.

The two same-selection compositions above are source-checked interfaces, not
new compiled corollaries. Their upstream proofs retain their own evidence and
credit; this review adopts no new compiler outputs. Our two conservation
actions remain Open pending completion of hosted verification and all final
acceptance gates. No conservation source, hypothesis, fingerprint, paper passage
or verification pin changes in this compatibility refresh.

### Historical compatibility checkpoint: the common regular cylindrical members

Reviewed main `fff67f1ca5adb1ce92f6a83aee3b0dda0ef3145c` is merged at proof HEAD
`d6072724aa8b82db4d13701974f47688f3ba0bd4`. Its two Lean additions are outside
the conservation DAG and import list; no existing Lean source changes. All
3,316 project source hashes, three configurations and external pins remain
compatible with the recorded 11,608-module closure. The three conservation
action contracts and catalogue/audit copies, unique fingerprint, protected
frozen files, geometry and paper are unchanged. The current-main baseline
and all fifteen integration anchors pass. No whole-source-audit replay or
new compiler acceptance is claimed by this compatibility check.

The graph still has 608 actions and 1,404 arrows: 496 Formalized, 108 Open and
4 Conditional. Upstream proves `cylindrical-test-curves--diagonal-regularity`
and `--all-strip-regularity` with their original contracts and inputs. It also
discharges the sole all-strip-regularity condition of
`cross-block-bubbles--positive-residual-chain-index`, preserving its original
statement, assumptions and prerequisite list. That action is now Formalized;
its previous conditional certificate remains historical evidence.

`NativeCylindricalSelectedDiagonalRegularity.selectedDiagonalRegularity`
transfers the realized diagonal result to every certified member selection
whose window contains the supplied weight, at the same supplied regular end
parameter. It changes neither that parameter nor the weight and covers the
outgoing profile at every stage and incoming when `edge ∉ s`.

For joint compatibility with our limiting-index system, the initial bound must
now come from `exists_completeAllStripPickingCap`: the minimum of the completed
end/diagonal cap and the stationary/cross cap. Pass this bound to our one
`selectedWeightOrder_with_originalPacket_limitingIndex` invocation. The cap's
universal conclusion then supplies `OriginalPacketCylindricalWeight`,
`RetainedStationaryRegularAt` and cross regularity for every end parameter at
the literal returned `F`, `aL` and `δ`, while preserving our local index system
and base cap. An arbitrary weight previously selected only below the older
common cap is not thereby proved to satisfy this stronger bound.

Under the stated `EndCollar` and `CollarEscapes` hypotheses,
use `selectedDiagonalRegularity_residual` and residual density to choose the
regular end tuple `pStar` in any prescribed nonempty open set. Then
`selectionWindows_of_jointWindowWeight` supplies the actual selections `S`
at that same `pStar` and `δ`, before cylindrical parameters are chosen.
`select_regularMembers_at_retainedWeight` takes these fixed witnesses and
selects one `bStar s` per stage in its prescribed nonempty open set. It
intersects the two profile residual sets first when incoming is required, so
both profiles use the same member. If `pStar` and `S` are already supplied,
this fixed-witness theorem retains them under its explicit regularity premises;
it asserts no equality with a separately selected end tuple. No second packet
selector or later weight shrink is used in this composition.

The resulting `CrossBlock.AllStripsRegular` has exactly the selection and weight
arguments of the existing `chainIndex_pos`. It supplies that theorem's formerly
conditional regularity premise for the same native matched chain with distinct
exterior chords; stationary levels remain present with nonnegative indices.
At that checkpoint, this did not settle selected-member comparison homotopies,
their analytic windows, gluing or compactification, or the prescribed base-chart
index comparison. These were source-checked compositions, not additional compiled
corollaries. The next checkpoint records the new shared-chart relative-index
proof and its dependency change. No conservation action was promoted here.

### Historical compatibility checkpoint: relative indices on the shared base chart

Reviewed main `0646e09b9d3f3e460572095e3346bf4be375ceaf`, including Quadradot's
`59c5006e3d9435ca70d1f62cca595a5034eecb77`, is merged at proof HEAD
`5f985928090b937b06c2511e59cedcd958b00348`. The delta from `fff67f1` adds eleven
Lean modules and changes one existing module, `NativeBaseStageRegularProduct`.
The exact three conservation-related node records, ten implementations, audit
source and unique fingerprint are unchanged. Root configurations, the manuscript
and protected frozen records and geometry are preserved. The graph has 608
actions and 1,404 arrows: 497 Formalized, 107 Open and 4 Conditional. Upstream
promotes only `local-index-gluing--base-stage`, preserving its original statement,
assumptions and prerequisites. Earlier Open descriptions of this action in this
review record their historical checkpoints.

**The original shared base chart now has its relative-index theorem.**
`RetainedBaseProductChoice` retains the exact local charts, centres, derivatives,
onto proofs, local models and product radii. Its `Q.chart` and `Q.center` are
the literal normalized product fields on the original datum. The revised
`baseStage_nativeRegular_all_of_localPacket` returns precisely these fields via
`Q.spec`. `retainedProductChoice_fredholm_index` proves the product derivative's
Fredholmness and index sum, and
`retainedProductChoices_relativeIndices_of_originalLocalPacket` proves its
source-minus-chain native determinant Maslov formula. The finite chain is
nonempty, full adjacent and exterior chords match, and stationary factors are
allowed. `RetainedBaseRelativeEvidence` registers regularity, Fredholmness and
the relative law on this same supplied `Q`, without another chart slot.

For moving factors, the retained canonical model and
`localSectionInitialModel_moving_nativeIndex_of_pairAcceptance` identify the
actual local derivative with a certified native-index witness. The local
Fredholm construction uses the original pair's recorded end gap and decay,
without a further small-weight selector. Stationary factors retain their
accepted charts and index-zero clause; the universal relative-chain identity
calibrates their certified native indices to zero. The closing
`selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices`
retains that universal identity by including its cap before the one original
packet call. Its registration therefore adds no assumed graph index formula,
class conservation or second datum choice.

**Compatibility with our local index system requires the precise universal
premise.** `LocalRelativeChainEnergyIndexAt` quantifies over arbitrary certified
native-index witnesses. Our `S.relative_energy` only states the identities for
the transports and indices chosen by `S`; these types must not be conflated.
Our selector uses a relative cap internally but does not export the universal
proposition. A compatible source-checked route is to obtain `κR` from
`exists_trineHeight_family_uniform_relativeChain_energy_index` before our
`selectedWeightOrder_with_originalPacket_limitingIndex`, and supply
`min κR βOther` as its arbitrary positive cap. `βOther` can include the stronger
all-strip picking cap of the preceding checkpoint. The returned `δ < κR`,
`F.height` and `F.roundEnds` then give the universal identity at the literal
returned `F`, `aL` and `δ`. Extract `hAcc` and `hOff` from that same packet and
apply `registerInitialBaseProductChoiceRelativeEvidence` to its common `Q`.
This uses one initial packet selection and retains our `LocalIndexSystem` and
base cap; an arbitrary already-retained weight is not retroactively upgraded.

There is a short numerical comparison available under that universal premise.
For each literal local strip `w`, take source `w` with `S.transport` and `S.index`,
and the one-element chain consisting of the same `w` with the certified witness
from `NativeIndexAtRetainedFactor`. Zero energy difference and `Real.pi_ne_zero`
force equality of these two local indices. Summing with
`retainedProductChoice_fredholm_index` identifies the index of `Q.chart` with
`baseIndex S`, and `selectedBaseSection_index` identifies the latter with our
separately constructed section's index. This is an **uncompiled, source-checked
corollary route only**. It is not equality of the charts or a new theorem or
action credit of this contribution.

The remaining quotient-isolation attachment is separate from the now-proved
relative-index action. `RetainedBaseRelativeEvidence` contains no native quotient
chart on the phase kernel of this exact `Q`; existing realized quotient coverage
uses the certified completed physical section. An actual quotient chart for
`Q`, or the needed comparison with that completed section, is still required by
`strip-compactness--isolated-index-one`. Compactified buildings, coherent
correction families, collar homeomorphisms and coverage, and selected-member
continuation constructions remain separate. The active sixth run's old-source
limitation is stated above; no new current-closure compiler acceptance or
conservation status promotion is claimed.

### Latest compatibility checkpoint: the actual selected comparison families

Reviewed main `2c8f6d1d189934dcac21fb69b34c5e17905f79fd`, including the parallel
selected-comparison contribution `7fbca356`, is merged at proof HEAD
`bbf4fcfc869e9beac0fdfa0cfb561eb585661734`. Its six additive
`NativeCylindricalSelectedComparison*` modules lie outside the current expanded
conservation DAG and import list. No existing Lean module changes in this delta;
the previously reviewed `NativeBaseStageRegularProduct` change remains the sole
existing-source difference from the active sixth run. The three conservation
node records, root configurations, implementation/audit sources and unique
fingerprint are unchanged. Protected frozen records, graph positions and all
fifteen integration anchors are preserved. The graph has 608 actions and 1,404
arrows: 498 Formalized, 106 Open and 4 Conditional.

Upstream promotes `cylindrical-test-curves--selected-comparison-endpoints` with
an **explicit correction of its statement and assumptions**: the selected
complex structure is retained globally, but its planar splitting is asserted
only outside the tight window. The comparison confinement rectangle is enlarged
to `window (WB.C + 3) (WB.H + 1)`, where `WB = bufferedWindow W`, equivalently
`window (W.C + 4) (W.H + 2)`. This is the one fixed comparison window for the
already retained buffered family, not a change of its test curves or endpoints.
The earlier contract is preserved in the upstream evidence; this review does
not describe the corrected contract as byte-identical to its predecessor.

`NativeCylindricalSelectedComparison.exists_retained_families` constructs both
directions at the literal `retainedData hQ W p s b` for every supplied original
`p` and `b`. Consequently it applies directly to the already selected `pStar`
and `bStar s` from the common regular-member construction. It invokes no height,
packet or regular-parameter selector and imposes no new weight bound. Its actual
`AdmissibleContinuationFamily` has both full endpoint collars equal to that
selected datum, preserves its entire complex structure, and supplies the exact
moving lower support, fixed upper support, smooth moving profile and cylindrical
shear. Exterior splitting proves confinement; support and a tighter exterior
barrier prove a nonempty open free-region visit in `sourceCore`. The family
supplies localized Hamiltonian directions. The lower, open end-neighbourhood
and exact end-fibre readbacks use the same end-family member and final frames.
Interior end-neighbourhood readback concerns the complex structure: the
auxiliary Hamiltonian need not vanish there inside the source core.

`retained_family_curvature_bound` supplies nonnegative `B₀,B₁` for the supplied
family before the auxiliary continuation parameter `c`, full chord pair and
native solution, bounding the absolute curvature integral by
`B₀ + B₁ * ‖c‖`. Its bounded-ball corollary gives one allowance for all such
solutions with `‖c‖ ≤ r`. Confinement is proved by the family, not supplied as an
extra solution hypothesis. This settles the actual selected comparison-family
construction formerly listed as missing. It does not construct the weighted
nonlinear continuation sections, identify their endpoint operators, prove the
geometric area bound, or supply a uniform total curvature allowance for a
homotopy with arbitrarily separating transition regions. In particular,
`continuation-analysis--sections` and the remaining homotopy estimates retain
their separate scope.

**The upstream paper correction is preserved.** The manuscript now states
`E = Area + integral(curvature)`, with `curvature = partial_s H` in its convention;
both endpoint Hamiltonians vanish. Energy equals area for the unperturbed
zero-Hamiltonian comparison, while the supported auxiliary perturbation requires
the additional curvature allowance. The text retains the possibly nonsplit
central complex structure, uses only exterior splitting for confinement, and
explicitly distinguishes a bounded-parameter allowance from uniform control
over arbitrarily long necks. The geometric area estimate remains a separate
input to the total energy bound. This delta changes both manuscript files:
TeX SHA-256 `9e1d137e40788577cf94349de9b970f2993d8bb96be147d10f05afaa45709453`;
PDF SHA-256 `28f261d9140a6423e9d7c4e8dc761cad17a16a0e8ba769239fe9fa10a16f52e6`.
The published manuscript references are updated accordingly. Earlier statements
that the paper was unchanged concern their dated conservation checkpoints,
not this parallel correction. No new conservation source or status change is
made here, and current-source compiler acceptance remains pending.

## Historical local verification observations (before the workspace reset)

At the last recorded local checkpoint, eight of the eleven required production
strict roots had been accepted, and twelve of the fourteen required fresh-source
modules had completed. The reviewer read the then-active runtime checkpoint at Unix time
`1796524197.0252762`: it records those counts, the 11,608-module closure and
`failed = false`. The two newly observed strict passes were an actual fresh
Selection replay and the corrected Core theorem. The three remaining strict
roots, completion of all fourteen fresh-source checks, and the final evidence
gates were still pending at that historical checkpoint.

The earlier dependency-ordered validation in runtime session `90981` confirmed
six unaffected strict roots after the frame-choice merge: IndexLocal, Index,
Fredholm, Section, Profiles and Conservation. Selection alone had changed
ancestors among the seven prior passes. The source-graph preflight
`frame-update-invalidation-preflight.json` predicted this scope but was not
itself receipt validation. The reviewer inspected the immutable historical
runtime snapshot
`frame-update-admission-65cef689.json`, SHA-256
`aa1f6f6d699a747ad9d1fb08dbca8c1df1c46f45f3bddcf3d70c3e64213772af`:
it records those six `strict_roots_done`, 11,608 total modules, 10,988 accepted
modules at that earlier checkpoint, and `failed = false`. This remains a
historical six-root checkpoint; it does not establish the two later passes or
completion of the remaining checks.

A subsequent replay attempt briefly reinstated Selection using its unchanged
pre-frame receipt: a direct-input cache shortcut failed to require fresh checks
after transitive frame-source changes. That seventh purported current-pass credit
was withdrawn. The six unaffected strict roots retained their credit in that
historical runtime. The runtime correction forced fourteen transitively affected
modules to be checked afresh and added recursive source-DAG certificates; the
invalidation correction was separately reviewed by `claims_audit`. This review does not count
the withdrawn shortcut result as a new strict pass. Selection's historical
36.677-second receipt was superseded at that checkpoint by the genuine
112.819-second fresh compiler receipt below, rather than reinstated. Core also
had a new successful strict receipt for its corrected source.

| Implementation | Historical strict result before reset | Observed elapsed seconds |
| --- | --- | --- |
| `NativeBaseStageLimitingIndexLocal.lean` | Historical pass after dependency validation | 6.475 |
| `NativeBaseStageLimitingIndex.lean` | Historical pass after dependency validation | 8.267 |
| `NativeBaseStageLimitingFredholm.lean` | Historical pass after dependency validation | 49.611 |
| `NativeBaseStageLimitingSection.lean` | Historical pass after dependency validation | 18.629 |
| `NativeBaseStageLimitingSelection.lean` | Historical fresh compiler pass with recursive source certificate | 112.819 |
| `NativeBaseStageLimitingProfiles.lean` | Historical pass after dependency validation | 31.836 |
| `NativeBaseStageLimitingConservation.lean` | Historical pass after dependency validation | 289.741 |
| `NativeAllStageLowDimConservation.lean` | Historical fresh compiler pass with recursive source certificate | 128.412 |
| `NativeBaseStageLimitingEnergyBound.lean` | Pending at the historical checkpoint | — |
| `NativeAllStageLowDimConservationSelection.lean` | Pending at the historical checkpoint | — |
| `NativeBaseStageLimitingAudit.lean` | Pending at the historical checkpoint | — |

The two fresh compiler receipts were observed under `build/receipts/` with these
exact historical identities:

| Module | Historical receipt SHA-256 | Recursive source-DAG certificate | Source modules |
| --- | --- | --- | --- |
| `JainFirst.Pairwise.NativeBaseStageLimitingSelection` | `e85308184e1b73f946cfee93dbf42c6a7d0fe913a1e4a3f1cbe63187063e67d0` | `48e128647df33e4e4d97282648de11258ba7bde50e699e9e5af3942f598bd2b4` | 10,725 |
| `JainFirst.Pairwise.NativeAllStageLowDimConservation` | `166f80ce5e91d65891a8e4772ac2455bacf39ca881820169f0c72952e1d934d0` | `d24642897b0ecd04fc1cdf7ec5591b5723029e2eea0b3de7a7434c99c7cb65d2` | 10,967 |

For both then-new receipts, the reviewer independently rehashed every recorded direct
source, configuration and imported artifact, all six outputs, the compiler
binary and the empty log. The receipts recorded Lean 4.36.0 with
`warningAsError=true`, exit code zero, identical stable before/after input maps,
and `sourceReplay.kind = "fresh-compiler"` with `strictInvocation = true`.
Their recursive source-DAG certificate records agreed before and after each
invocation. Those checks confirmed the actual receipts and their direct inputs
in that workspace; the runtime's recursive dependency validation supplied closure
acceptance at that time. The six retained passes above likewise had successful
strict receipts with stable inputs, six outputs and empty logs, supported by the
historical snapshot and subsequent runtime validation. All ten implementation
hashes were recomputed at that earlier refresh and matched the fingerprint below.

At that checkpoint, only the two extraction implementations `NativeBaseStageLimitingEnergyBound.lean`
and `NativeAllStageLowDimConservationSelection.lean`, together with the exhaustive
actual-origin, export, declaration-kind and recursive-axiom audit, remained pending
among the eleven required strict obligations. The final all-eleven and all-fourteen
gates had not completed. This preserved historical account does not replace raw
receipts or reduce the replacement run's complete verification obligations. Any
source change requires a renewed fingerprint and review of the change; the
promotion recommendation below remains conditional on successful strict checks
of all the exact accepted sources and validation of their current imported
closure. No action status was changed at that partial checkpoint.

Relative to the immediately preceding ten-source fingerprint
`14d22a8e3e451d18ea4dfb05ffd15c660ceaf5b316a75faeb30807a5847452da`, only
`NativeAllStageLowDimConservation.lean` has changed: a third scoped
`omit [DecidableEq V] in` now precedes `retainedAllStageIndex_base_actual`.
The earlier two scoped omissions on `retainedAllStageIndex_base` and
`retainedAllStageIndex_proper` removed the inherited use of that section
assumption, so the actual-base identity's unused assumption was exposed on
retry. The other nine implementation hashes are unchanged. These omissions
add no premise and alter no proof expression or witness; the completed
mathematical and consumer-contract review is unchanged.

Earlier compiler fixes in Index omit five unused
section `[DecidableEq V]` assumptions and use `simpa [hIndex]` to simplify the
singleton relative-chain formula in `base_fixedIndex_energy_eq`. Section omits
two unused `[DecidableEq V]` assumptions. These changes add no premise and
preserve the actual source, index, section and selected witnesses. The earlier
Fredholm changes open the existing `Matrix.Norms.Operator` scope, install
completeness of each actual `StripW1p` factor from its definition as a closed
submodule, and omit an unused `[DecidableEq E]` assumption. The original product
derivative, energy/class contracts and scope conclusions below are unchanged.

The reviewed source snapshot also preserved the upstream `e7343bf`/`74d386b` base completed-section
surjectivity, pointwise all-stage correction and six recovery conclusions, the
general-family APIs, and the `8691c2a` selection of neck-continuous retained
frames. Their relevant interfaces are reviewed below for compatibility with the
same original selection. These are accepted upstream results, separate from the
pending checks of this contribution. The current active graph and historical
proof credit are preserved; retired recovery action records are not restored.

Only this review file is written by the independent reviewer. No Lean source,
paper, action status, dependency or layout is modified here.

## Exact original gap and consumer

The existing actions `energy-equality` and `class-stabilization` include the base
stage of the same ordinary-stage family. Their statements respectively require
total original-energy conservation and eventual integral-class conservation in
the required index-one/index-two ordinary limits. They do not ask for
arbitrary-energy compactness or a recursively assembled bubble tree.

`NativeSelectedStageLowDimConservation.ordinaryStage_lowDim_selected_conservation`
already treats the proper stages with the explicit hypothesis `stage ≠ ∅`. It
consumes the original `ActualStageSelectedProfile` family and its full
`OrderedLevelsAlong` witness. The new base theorem uses this same selection
interface; the all-stage wrapper preserves the proper-stage operator and proof.

For fixed original `P`, `StageWeight G φ P δ`, a constructed
`LocalIndexSystem (F.data aL) δ`, and the existing retained proper-stage regularity,
`NativeAllStageLowDimConservation.allStage_lowDim_selected_conservation` applies
to every stage, full chord pair and fixed-index sequence, with index one or two.
It accepts the supplied original profiles `p`, subsequence `σ`, centres `c` and
positive concentration cost `χ`. Its single conclusion returns:

- one strictly increasing further subsequence `τ` and one optional actual
  boundary disc `b`;
- `SelectedDiscAlternative` for those same profiles and that same disc;
- the original complete ordered-level convergence restricted literally to
  `σ ∘ τ` and `c i ∘ τ`;
- `b ≠ none → k = 2`;
- equality of every original source energy with the sum of the unchanged profile
  energies and the actual optional disc area;
- energy convergence and eventual equality of the full signed integral
  `polygonClass` with the sum of those same profile classes and the genuine
  optional disc class.

Energy and class are therefore conclusions for one common constructed limit.
Neither conclusion, absence of concentration, a bubble certificate, nor a
replacement family of profiles is supplied as a new hypothesis.

### Which base index the conservation and compactification contracts require

The two unchanged action records in `blueprint/milestones.json` ask for
conservation on the required index-one/index-two sequences of the same original
ordinary family. Neither record specifies a pre-existing selected base chart or
an index of an independently chosen onto chart. Their preceding evidence
explicitly left base limiting accounting open because the proper-stage theorem
has `stage ≠ ∅`. The dated compactification evidence likewise says that no base
index had yet been retained. These historical checkpoints do not fix a competing
base index against which the new theorem silently compares its integer.

`NativeBaseStageSectionRealized.baseProductSectionChart` is a constructor
parameterized by the local charts, their positive normalization radii and the
full chords. It is not a canonical chart already selected for every base strip.
The earlier `baseStage_nativeRegular_all_of_localPacket` and
`StageRegularity.BaseStageNativeRegular` return existential realized onto charts.
The strengthened initial selector preserves that existential conclusion; it
does not identify its witnesses with the indexed charts.

The present product realization proof is also made with that exact constructor:
`exists_product_native_indexedSection` defines
`C := baseProductSectionChart G φ δ datum input output c r hr i o`, with the
local charts and centres supplied by the retained index witnesses. It proves
the actual derivative formula and its Fredholm index. `selectedBaseSection`
retains a realized chart, its actual centre, and the proved index equality.
`retainedAllStageIndex_base_actual` therefore identifies the sequence hypothesis
with an actual full original graph-section derivative at the original weight.
It does not assume equality or index equivalence with a separately selected
onto chart, and its structure does not store such an identification.

The native compactification interface does not already impose a different
specific base-chart index. `FloerGeometry` in `Floer/GeometricCounts.lean` has
data, expansion and degree fields, but no selected analytic index field.
`FloerGeometry.OneDimensionalPolygons` in `Floer/PolygonGluing.lean` is defined
by interval neighbourhoods in the original class-fibre quotient.
`NativeInterface.V2.CompactificationAcceptance` and
`CompactificationFibreAcceptance` in `NativeInterface/V2/Boundary.lean` consume
that topological stratum. Their `ParametrizedConverges` energy and class clauses
refer to the actual maps and classes; they do not name `baseProductSectionChart`
or a pre-existing base derivative index.

Consequently, the present actual-index conservation theorem supplies the two
analytic actions at their stated fixed-index scope without a chart-equivalence
assumption. It does **not** show that every point of the native topological
one-dimensional stratum has this retained index two. Attaching the actual native
geometry and quotient strata to these selected charts remains part of the open
native-quotient/compactification work. Likewise, the new
`local-index-gluing--base-stage` record requires its same-chart relative
determinant-Maslov identity, and `strip-compactness--isolated-index-one` requires
the index-one conclusion for the prescribed realized base charts. This review
does not promote either record or claim that chart independence, an onto bridge,
or an isolation/index bridge has been proved by the conservation modules.
Neither new action by itself is assumed to supply every later native-stratum
attachment.

## Mathematical and witness review

### Local indices and the physical product formula

`NativeBaseStageLimitingIndexLocal.LocalIndexSystem` retains a certified transport
and an actual `TrineSpatialSectionHasIndex` witness for each local strip. The
constructor `exists_localIndexSystem_cap` obtains its cap before the local family,
parameter and positive weight. Existing capped-phase, positive-index,
stationary-index and relative-chain theorems construct its fields. Original
off-centre regularity supplies positivity on nonstationary local strips;
stationary strips have index zero. The full source-minus-matched-chain energy
formula is constructed for these same transport/index witnesses.

`exists_originalPacket_localIndexSystem_cap` obtains the needed regularity from
the complete original local packet. In particular, the later consumer's
`LocalIndexSystem` premise has a producer at the original selection, rather than
being an assumed energy-conservation package.

`NativeBaseStageLimitingIndex` uses `P.base`, the actual selected trine product
datum. This datum retains its original Hamiltonian and perturbed structure; it is
not replaced by a globally round, unperturbed model. `localBaseStrip` is the
literal block restriction of the original full strip and `localBaseChord` retains
the complete chord paths. Physical energy is the sum of the block energies, and
nonstationarity is detected in a block. The index is the sum of the indices from
the same local system.

`base_energy_sub_sum_eq_pi_mul_index_defect` sums the local physical
source-minus-chain formulas, using the full ordered endpoint matches. It yields
the global relative energy/index identity without assuming an absolute
energy/index formula. `base_fixedIndex_energy_eq` then compares two actual base
strips with the same full ordered ends and the same index. This is the needed
constant-energy input, not a conservation premise about a limiting sequence.

### The integer is realized by an actual full derivative

`NativeBaseStageLimitingFredholm.baseStripNormalizedDerivative_fredholm_index`
proves Fredholmness and index additivity for the full normalized product
derivative. It uses finite-product Fredholm/index results and the bounded source
and target coordinate equivalences. The statement now includes the required
`[DecidableEq V]` instance. Completeness of each actual source factor is supplied
by `Submodule.topologicalClosure.completeSpace`, since `StripW1p` is defined as
the topological closure of the strip-core span in the complete jet `Lp` space.
This verifies the hypotheses of `fredholm_index_piMap` without adding a
completeness premise to the public theorem.

`localSection_of_hasIndex` extracts a realized local nonlinear section and its
actual derivative from each retained `TrineSpatialSectionHasIndex` witness.
`exists_product_native_indexedSection` uses those exact factor charts, centres
and derivatives to construct a realized original graph section. Its centre maps
to the entire original compactified strip map; it is a zero, its actual
derivative exists and is Fredholm, and its index is the sum of the retained local
indices.

`NativeBaseStageLimitingSection.exists_base_indexedSection` and
`selectedBaseSection_index` attach that product derivative to the exact
`baseIndex` used in the energy and concentration proofs. This is not a formal
integer assigned independently of the original analytic operator.

**Exact-chart limitation.** This chain proves Fredholmness and the index of the
chosen `selectedBaseSection` derivative. It does **not** assert surjectivity of
that exact derivative. The local index system has no field giving surjectivity
of every exact retained local operator. The original native base regularity
producer supplies a realized onto chart, but the code does not identify it with
this indexed chart. The merged upstream `BaseCorrection.Onto.baseSectionOnto` now
also proves surjectivity of the certified completed physical base sections and
supplies the exact exterior applications. Those completions are preserved. No
identification or transfer from them to this particular `selectedBaseSection`
is asserted here. Stationary index zero alone is not an onto proof. The reviewed
conservation proofs need the constructed index, its nonnegativity/positivity and
the energy identity; they do not silently use exact-chart surjectivity. No
isolation/index-one equivalence, quotient dimension or local chart-coverage claim
should be inferred from this contribution.

### One original selection, before every later consumer

`selectedWeightOrder_with_originalPacket_limitingIndex` places the local index
cap, the normalized base-model cap and an arbitrary additional positive cap `β`
inside the property passed to the existing native-base selector. There is one
invocation of `originalLocalPacket_selector`, after all these caps have been
fixed. It returns the same `rate`, `δ`, `F` and `aL` with:

- the entire `OriginalLocalPacket`, without deleting a count, gluing or
  coefficient-bearing field or weakening its square hypothesis;
- the constructed local index system at that same datum and weight;
- the retained base-model cap and the requested `δ < β`;
- `StageWeight` for every original family `P`, original base nondegeneracy,
  `BaseStageNativeAdmissible`, and the pre-existing realized native onto-chart
  conclusion.

There is no late weight shrinking, replacement local datum or second independent
packet. This is an existence result for the strengthened **initial** selection.
It does not show that an arbitrary previously chosen `δ` satisfying only
`StageWeight` automatically has a local index system. The original action is
applied at the common selected witnesses; documentation must retain this order.

### Classification on the original global profiles

`NativeBaseStageLimitingProfiles` applies the sharp physical selected-profile
budget directly to the supplied original global profiles. It does not extract
factorwise limits with unrelated subsequences and then substitute them for the
original profiles.

For index one, the relative energy/index formula and nonnegative local indices
exclude concentration and yield the required single essential level. For index
two with concentration, the same budget forces zero index for every principal
profile, hence stationarity and zero profile energy. Essentiality and the budget
then give exactly one principal level and one concentration point. The interior
cost is too large; the concentration is on the boundary. The original source
energy is `2π`, and the full source ends agree.

`base_criticalBoundaryProfile_of_selected` constructs a genuine
`CriticalBoundaryProfile` with the same original `σ`, centre and principal strip.
The index-two boundary-disc alternative is included, not excluded by an
incorrect base-product no-bubbling assertion. Empty vertex types and empty
profile families introduce no hidden nonemptiness premise in the final
consumer.

### Physical first disc and full integral class

`NativeBaseStageLimitingConservation.base_lowDim_selected_conservation` uses the
all-stage `CriticalBoundaryProfile.exists_physicalFirstDisc` and the existing
generic physical-disc/class-conservation helpers. It constructs an actual
boundary disc of area `2π` and Maslov index two in the concentrating case. The
disc class is its original boundary-labelled integral class, not an element
defined only by the energy scalar.

In the nonconcentrating case, `τ = id`: the original subsequence is preserved.
In the concentrating case, `τ = w.sub`, exactly the subsequence of the constructed
physical first-disc witness. The same `SelectedDiscAlternative` is passed to the
integral-class theorem. The principal maps, original full ends and restricted
ordered-level jets are retained together with this disc.

`NativeAllStageLowDimConservation.retainedAllStageIndex` uses the new actual
base-product index at the empty stage. At every proper stage it is exactly the
old retained `selectedSection` derivative index.
`retainedAllStageIndex_base_actual` records its equality to the actual derivative
of `selectedBaseSection` at that section's own centre. The all-stage consumer is
the direct empty/proper stage split with these identifications.

### Extraction is supplied, with uniform quantifiers

`NativeBaseStageLimitingEnergyBound.base_fixedIndex_uniform_energy_bound` uses
the finite carrier of complete base chords and the proved same-end,
same-index energy equality. It selects a reference energy only for inhabited
fixed-index endpoint pairs, uses zero for empty pairs, and sums nonnegative
reference energies to obtain one bound before any chord pair or strip is given.
It does not assume finiteness of the strip moduli space.

`NativeAllStageLowDimConservationSelection` takes the maximum of this base bound
and the existing proper-stage bound. One `memberOrderedLevels` invocation
supplies a positive cost before every stage, full chord pair and source
sequence. `allStage_lowDim_conservation` constructs the original `σ`, `c` and
`p`, then calls the conservation consumer on exactly those witnesses. Both the
initial and final restricted `OrderedLevelsAlong` conclusions remain explicit.

For each fixed index `k`, the resulting quantifier order is: common cost and
bound; every stage and full chord pair; every sequence at that index; one
original extraction; one final restriction and optional physical disc carrying
both conservation conclusions. No user-prescribed energy cutoff is needed.

## Compatibility with the merged base correction and recovery

The upstream contribution in `e7343bf` and `74d386b`, retained through main
`68a0696` and the coordination-only updates through `3b57380`, fits the initial
selection used here. The general
recovery-family APIs published in `c1a8ab4` and documented by coordination commit
`fda3bd2` are also available. The selected frame witness changes in `8691c2a`;
its precise continuity and choice scope are recorded below. The following checks
concern the public contracts needed for compatibility, not a new audit of the
upstream implementation.

`BaseSectionOnto` in `BaseCorrection/InterfacesBase.lean` consumes the original
`OriginalLocalPacket εL hε hπ rate δ F aL`, a
`BaseModelWeightCap G φ εL baseCap`, and `δ < baseCap`. It then treats the same
member `P`, original base strip, original Hamiltonian and completed physical
section at `δ`, with the section's certified frame tails.
`BaseCorrection.Onto.baseSectionOnto` proves that contract.
`surjective_baseExteriorLeft` and `surjective_baseExteriorRight` in
`BaseCorrection/Main.lean` apply it to the literal retained exterior models;
`baseRetainedRightInverse` and the base-pair correction are consequently available
at the same packet and weight. All three initial packet/cap inputs are explicit
outputs of `selectedWeightOrder_with_originalPacket_limitingIndex`.

`BaseCorrection.stageCompletedCorrection` and
`Recovery.allStageCorrectionFamily` consume those same initial outputs together
with `P`, `hw : StageWeight G φ P δ` and
`hreg : AllStripsRegular G φ P hw`. This last condition is compatible with the
`RetainedRegular G φ P hw` input of our all-stage conservation theorem:
`surjective_selectedSection_of_retainedRegular` extends it to stationary proper
strips, yielding `AllStripsRegular` on the same `P` and `hw`. No further datum,
weight or member selection is required. The hypothesis-form constructors should
be instantiated with these retained witnesses; a second invocation of an
order-of-choices selector is unnecessary.

`Recovery.AllStageCorrectionFamily` retains one common set of constants and one
threshold over the original carrier `AllStageBrokenConfigurations G φ P`,
including the base. Its preglues use the current selected `retainedFrames`; the
`proper` field preserves the current revision's selected proper-stage inverses
and corrections literally. It does not identify those choices with witnesses
from an earlier revision. Its recovery theorems provide smooth maps, the original physical
equation, finite energy, eventual class addition, total-energy addition and
convergence, and physical-jet convergence for that same family. The reviewed
`TotalEnergyAt` and `PhysicalJetsAt` contracts quantify over the all-stage carrier.
Their earlier active action names contained historical `proper-stage` text;
those two records are among the upstream retirements in `8691c2a`. Their Lean
conclusions and historical evidence are preserved, while the active coherent
recovery applications remain distinct obligations.

The correction in this structure is a pointwise choice for each neck length
`R`; its interfaces impose no continuity in `R`. Physical-jet convergence along
cofinal neck sequences does not assert continuous neck dependence. In addition,
the `proper` field pins the existing proper-stage choices separately at each
neck length. The current general interfaces in `Recovery/General.lean` remove
that choice restriction:

- `Recovery.PairCorrectionFamily W` supplies the common correction bounds and
  a corrected zero for every sufficiently large neck for one retained framed
  pair `W`, at any stage including the base.
- `Recovery.StageCorrectionFamily P hw` supplies the common bounds and corrected
  zeros over the entire original all-stage broken carrier. It has neither a
  `proper` field nor an `hreg` parameter. `StageCorrectionFamily.toPair` restricts
  to one carrier member; `exists_ofPairs` assembles supplied pair families over
  a finite carrier, retaining their zeros and inverses after a common threshold.
- `Recovery.AllStageCorrectionFamily.toGeneral` forgets the old `proper` field.
  The `General.*_toGeneral` equivalences identify the old recovery predicates
  with the general predicates for precisely this forgotten value. They assert
  no equality between an independently supplied general family and the old
  selected family.

`Recovery/GeneralInvariants.lean` supplies the invariant conclusions for arbitrary
families of these types. For a pair family `C`, the relevant results are
`C.eventually_polygonClass_add`, `C.eventually_energy_add`, `C.tendsto_energy`
and `C.eventually_nonstationary` (the last requires a nonstationary component).
For `S : StageCorrectionFamily P hw` and
`hFin : Finite (AllStageBrokenConfigurations G φ P)`,
`S.exists_invariantNeck hFin` supplies one later neck with nonstationarity,
original class addition and exact original energy addition for every member.
The projections include `S.eventually_classAddition hFin`,
`S.exists_energyNeck hFin` and `S.exists_nonstationaryNeck hFin`.
`S.tendsto_energy` holds for each member along cofinal neck lengths.
`S.quotient` uses a proof of nonstationarity, and `S.exists_quotientNeck hFin`
retains the original quotient-point class and energy sums.
`General.recoveryProperties S hFin` bundles the six recovery conclusions.
Here `hFin` is supplied by the existing
`finite_allStageBrokenConfigurations G φ hPacket P hw hreg` at the retained
packet, member, weight and all-strip regularity. At the individual-zero level,
`Recovery/Pointwise.lean` already supplies `isCorrection_smooth`,
`isCorrection_physicalEquation`, `isCorrection_finiteEnergy` and
`isCorrection_nativeStrip`.

These general interfaces and their invariant theorems are currently available;
they do not prove continuity of the supplied correction zeros or construct
coherent collars. A later coherent family can use these contracts over the same
retained datum, positive weight and current frames without being identified with
the pointwise selected `AllStageCorrectionFamily`. No such choice identification
or completed coherent collar construction is assumed in this review or in the
limiting-conservation proof.

At `8691c2a`, `Frames.retainedFrames` is selected through
`NeckContinuity.retainedFramesOf` from
`NeckContinuity.existsNeckContinuousRetainedFrames`.
`Frames.retainedFrames_neckContinuous` proves `NeckContinuousFrames` for that
exact current object, for every original member and `StageWeight`, every stage
including the base, and every matching pair. The literal preglue and transport
matrices are continuous in the compact-open topology on the compactified square;
the two alignments are continuous; and, at every base neck, the true first strip
jets converge uniformly on the whole closed strip as the neck approaches that
base neck within the ray. This does not assert global uniform continuity over
the unbounded neck ray. No cap, member or weight is reselected for this theorem.
The change is a new choice across
revisions, with no equality to the earlier frame witness asserted.

These are ambient continuity clauses. As stated explicitly in
`Frames/NeckContinuity/Interfaces.lean`, they do not prove continuity of the
literal chart-coordinate trace planes, whose model fibre reads the moving
sphere chart. They also do not prove continuity of restored tubes, radii,
coefficient sections, offsets or regions, nor of right inverses or correction
zeros. The twisted source identifications and one coherent correction family
over the current frames remain separate. Existing pointwise correction and
recovery results are interpreted after rebuilding against this current frame
choice; continuity of those pointwise choices is not inferred.

These upstream energy/class statements apply to the generated gluing family.
Our conservation statements apply to the arbitrary original fixed-index source
sequences and their actual ordered extractions. The upstream constructors do not
choose or replace our source `u`, subsequences `σ` and `τ`, centres `c`, profiles
`p`, or physical first-disc witness. The two constructions can therefore retain
the same ambient data and weight while serving their distinct consumers.

Exact retained exterior surjectivity and the complete common pointwise correction family,
with these recovery applications, must now be described as available upstream.
The present contribution neither earns their proof credit nor restores retired
records. Upstream `8691c2a` makes an approved structural and geometry update:
33 active records are added and 12 retired, a net increase of 21. At the merged
main baseline the graph has 607 actions and 1,392 arrows, with 487 Formalized,
116 Open and 4 Conditional actions. `strip-gluing--stage-neck-continuous-frames`
is already Formalized; the coherent correction and collar actions are not
closed by that theorem or by this contribution. Preserve this current active
graph, the archived proof history and the current approved frozen geometry.
The remaining caveat is the absence, in these ten modules, of a separate onto or
isolation bridge for our particular indexed base chart. Full compactification
topology, collar coverage/coherence and the geometric weighted-square and final
common-witness conclusions remain beyond the reviewed conservation result.

## Manuscript correspondence

The manuscript examined is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. These are the precise
labels or named paragraphs supported by this contribution:

| Paper location | Relevant assertion | What the reviewed chain supplies |
| --- | --- | --- |
| `sec:intersection`, “Closed classes and relative indices”; `eq:relative-index-area` | Differences of actual strip indices equal the Maslov difference and the area difference divided by `π`, with the same full ordered ends. | The local actual relative-chain formula, transported and summed on the literal base product. |
| `sec:intersection`, “Fixed-index energy bounds”; `eq:fixed-index-energy` | “Thus every fixed-end, fixed-index moduli space has one energy.” | Actual base fixed-index energy equality, its finite-end uniform bound, and the all-stage bound. |
| `sec:intersection`, “Compatible weights for strips” | Cutting and sewing add the full labelled classes; disc attachment uses the class of its boundary label; stationary strips have zero class. | Eventual equality of the original full `polygonClass` to the principal classes plus the same actual disc class. |
| `eq:fixed-boundary-structures` | Boundary bubbles use the prescribed boundary structures. | The selected original datum and actual first-disc witness remain the ones used by the existing physical-disc construction. |
| Proof of `lem:vertex` in `sec:vertex`, paragraph “Finite vertex counts” | Nonstationary components have positive index; stationary strips have index zero; low total index restricts bubbles and breaking. | The base-product index and physical budget justify the required index-one and index-two profile alternatives, including the stationary-plus-disc case at index two. |
| Proof of `lem:graph-integral-weights`, paragraph starting “At the all-equator stage” | Grouping half-edges by vertices gives the product comparison; “A cut adds the labelled classes”. | Literal product restriction without changing native labels, and full integral-class conservation in the corresponding ordinary limits. |

No contradiction with these manuscript assertions was found, and no paper
correction is recommended from this review. The energy identity and class
bookkeeping are components of the paper's compactification argument. They do
not alone establish compactness of the zero-dimensional translation quotient,
its identification with index-one strips, all boundary collars, the full
square-zero identity `eq:pair-square`, or the final nonvanishing/Jain conclusion.
The manuscript's broader claims should not be marked fully formalized on the
strength of this chain alone.

## Conditional action recommendation

After the replacement hosted run supplies a fresh strict build of the exact
reviewed sources, all fourteen recursive source replays, and successful exhaustive
declaration/origin/export/recursive-axiom checks, and after the provider, offline
evidence and final-checkout equivalence gates above pass, promote exactly:

| Action | Recommended status change | Reason |
| --- | --- | --- |
| `energy-equality` | Open to Formalized | The original required low-dimensional limiting-energy conclusion now includes the base stage, with a producer for the same selected profiles. |
| `class-stabilization` | Open to Formalized | The same final selection now carries eventual conservation of the original integral class, including the genuine optional boundary disc. |

Keep the original statements and their low-dimensional, same-family scope. Keep
the existing action dependencies and the approved frozen graph positions of the
current integration baseline, including the `8691c2a` structural update. The
`ordered-levels` action's recorded proper-stage statement should not be
silently broadened: the new all-stage producer uses the existing general
bounded-energy `memberOrderedLevels` library theorem together with the new base
bound. The proper-stage first-disc and control statements likewise retain their
precise scopes; their generic helpers are applied to a newly constructed base
critical profile.

No additional active edge to a separately chosen base onto chart is justified by
this proof, because that chart is not its index witness. Do not promote ordinary
low-dimensional compactification, native quotient coverage or isolation,
collars, weighted square, joint base counts or the final theorem from this
contribution. Preserve the accepted upstream exact-exterior, completed-correction
and frame conclusions, the current active recovery records, and historical
proof credit described above. Do not restore retired records. The dated
compactification evidence describing no retained base index and missing base
energy/class accounting is a historical checkpoint: after the stated gates
pass, the current two prerequisite records supersede those particular gap
descriptions, while native configuration attachment and full compactification
remain open. This report changes no status.

## Reproducible ten-source fingerprint

The order below is part of the fingerprint. Each file hash is SHA-256 of its
unmodified bytes. The aggregate SHA-256 input is, for each row in this order:
UTF-8 repository-relative path, one NUL byte, the lowercase hexadecimal file
hash in ASCII, and one LF byte. Thus neither whitespace nor file order is
normalized.

| Order | Repository-relative path | SHA-256 |
| --- | --- | --- |
| 1 | `JainFirst/Pairwise/NativeBaseStageLimitingIndexLocal.lean` | `0d63c12906a66e026f219ada8afbdd880847f158aa93e3ac70143065b1c60c49` |
| 2 | `JainFirst/Pairwise/NativeBaseStageLimitingIndex.lean` | `679a43f5968109e2175fe4ee8a5bede4ad59b9a7e76af0b74e11091e2cf463c7` |
| 3 | `JainFirst/Pairwise/NativeBaseStageLimitingFredholm.lean` | `7b0f5c7ddee20f357490a78e1044f80d0a62cc3e57696a3995bde0795b95dfcb` |
| 4 | `JainFirst/Pairwise/NativeBaseStageLimitingSection.lean` | `802aed8cf247dc95bc1076068805a98667a51a8a7119d6f90fb8be936a921a2c` |
| 5 | `JainFirst/Pairwise/NativeBaseStageLimitingSelection.lean` | `dcf6a3b142bed8eba9f37fbc82a52ffb57f5f4bdb15bf3101d7f4c476ee86500` |
| 6 | `JainFirst/Pairwise/NativeBaseStageLimitingProfiles.lean` | `a9ef547e7e288c9cd2a1515040475dc83254256ae72ed90f069c1bf4d32006c9` |
| 7 | `JainFirst/Pairwise/NativeBaseStageLimitingConservation.lean` | `f65b71bb6f5c27031f820cbcc27e88ed318c98d302e5fc9f65bb898153fa41ac` |
| 8 | `JainFirst/Pairwise/NativeAllStageLowDimConservation.lean` | `ece3e2777ad57fa250356a33fde1632289d336c872db43c6b37fb85a48544643` |
| 9 | `JainFirst/Pairwise/NativeBaseStageLimitingEnergyBound.lean` | `27699af5a7dbbeff13ad31c7e0edb7f5cfe9b3b23aee2c81b020d8bfb594cf85` |
| 10 | `JainFirst/Pairwise/NativeAllStageLowDimConservationSelection.lean` | `ddcb79452cdc81267c9965609ae2fb605a8c6e2b9dccea1a37f07ea1607efe60` |

Aggregate digest:
`f04732fe70046d9fe18e126d1044e2930eceb9e45acf3662b14b73562f229a0a`.

Reproduce from the repository root with Python:

```python
import hashlib
from pathlib import Path

names = [
    "NativeBaseStageLimitingIndexLocal",
    "NativeBaseStageLimitingIndex",
    "NativeBaseStageLimitingFredholm",
    "NativeBaseStageLimitingSection",
    "NativeBaseStageLimitingSelection",
    "NativeBaseStageLimitingProfiles",
    "NativeBaseStageLimitingConservation",
    "NativeAllStageLowDimConservation",
    "NativeBaseStageLimitingEnergyBound",
    "NativeAllStageLowDimConservationSelection",
]
aggregate = hashlib.sha256()
for name in names:
    path = Path("JainFirst/Pairwise") / (name + ".lean")
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    aggregate.update(path.as_posix().encode("utf-8"))
    aggregate.update(b"\0" + digest.encode("ascii") + b"\n")
    print(digest, path.as_posix())
print("aggregate", aggregate.hexdigest())
```

This ten-source fingerprint excludes the separate audit module, imported
dependencies, manuscript and this review. Strict build receipts must independently
identify their full checked closure and audit source. The implementation digest
must be updated if any compile fix changes one of these ten files.
