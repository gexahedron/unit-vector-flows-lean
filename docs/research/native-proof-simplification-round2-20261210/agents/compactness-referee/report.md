# Independent compactness and chart-cover referee

Provenance: `/root/compactness_corollary_referee`, 2026-12-10. Baseline `1d8a17ec916043f8c7684540c8d99a6339b47725`. Independent source/contract reasoning and my own read-only graph code; no author migration was imported or executed. No builds, cache copies, jobs, model consultations, subagents, canonical edits, commits or pushes.

## Verdicts

| Proposed retirement | Verdict | What remains unfinished |
|---|---|---|
| `continuation-homotopies--parameter-compactification` | ESTABLISHED WITH CORRECTIONS as an early compactness assembly | The original metrizable topology, designated-limit uniqueness, all-sequence extraction, matching, classes and energy remain explicit Open producers. Density and manifold boundary charts remain supplied downstream by the already required collars and boundary-topology action. |
| `continuation-analysis--parameter-chart-cover` | ESTABLISHED WITH CORRECTIONS on the existing native-chart meaning of parameter-sections | Actual joint open-neighborhood native zero homeomorphisms for the geometric neck and the relative parameters are still owed by the existing Open parameter-sections realization. The currently available moving-section source does not prove them. |

These are mathematical prerequisite substitutions, not Formalized promotions or new compiled native theorems. They do not prove the ordinary `CompactificationAcceptance` record or complete the actual homotopy zero charts.

The second verdict is conditional on preserving the **existing strong contract**, not on adding a new premise: native-local-zeros already requires native-to-weighted coverage and smooth finite-energy recovery jointly with the allowed parameters in the compactness topology, and explicitly instructs restriction of those same family-preserving charts to `H_(tau,c)` when parameter-sections is constructed. Parameter-sections already says to retain the local native zero correspondence, including relative boundary charts. If the owner instead intends that phrase to mean only a setwise `zero iff PDE` statement, the proposed chart-cover retirement is a GAP: the jointly open native homeomorphism would then be a separate unpaid construction. The weaker reading cannot be silently used after retirement.

## 1. Compactness in the already retained topology

Fix the graph, selected data, original positive weight, one relative regular parameter, full ordered endpoint paths and state index zero. Let `I` be the original unbroken native carrier with `tau >= 0`. Let `F` be the tagged composition and interior end-breaking configurations. Retain the **same** carrier `I disjoint-union F` and the **same** metrizable topology `T` constructed by `parameter-convergence-topology`.

### Interior sequences

For any sequence in `I`:

1. `parameter-fixed-index-energy` supplies the common energy bound for index zero on precisely this entire family.
2. Pass to a neck subsequence converging in the compact extended nonnegative ray `[0,infinity]`. This is ordinary compactness of the neck coordinate; it constructs no new native datum.
3. `parameter-ordered-levels` then applies with that bound and neck subsequence. It gives the one retained extraction, with the canonical unshifted central level or the two canonical comparison windows, plus the retained ordered autonomous levels.
4. The unchanged matching, equation passage, bubble exclusion, class and energy actions apply to these **same** extracted witnesses. `index-zero-boundary-classification` says the result is an unbroken index-zero point, a composition configuration, or an interior end-breaking configuration.
5. The defining convergence equivalence in `parameter-convergence-topology` makes this a convergent strict subsequence in `T`.

No local jets are mistaken for full topological convergence: the actual class and energy convergence inputs are retained in step 4. No arbitrary independently supplied building is identified with a tagged end. The topology action continues to own uniqueness of represented limits.

### The added carrier is finite

For the fixed endpoints, composition configurations are finite products/unions of the complete finite native index-zero `K1/K2` fibres, over the finite complete intermediate chord carrier. Those are the original `continuation-maps--finite-counts` inputs, not chosen subsets.

An end-breaking configuration uses a native index-minus-one homotopy solution, one original index-one autonomous translation class, a matching complete chord and one of the two ends. `homotopy-count-finiteness`, the finite endpoint index-one carriers in `end-blocks`, and the finite complete chord carriers give finiteness. The real value `tau0` is already part of the finite homotopy solution carrier; it is not an extra freely varying face parameter. Use the existing quotient or fixed representative with its required representative independence. Do not quotient by a full-building image or discard tags.

### All sequences and compactness

For a sequence in `I disjoint-union F`, either infinitely many terms lie in `I`, in which case restrict to those terms and use the interior argument, or infinitely many terms lie in finite `F`, in which case some tagged face occurs infinitely often and yields a constant strict subsequence. No discreteness assumption on `F` is needed for a constant sequence to converge. Empty carriers are harmless.

Thus the whole space is sequentially compact. Pinned mathlib proves precisely the remaining implication in `Mathlib/Topology/Sequences.lean:408`, `IsSeqCompact.isCompact`, under `PseudoMetrizableSpace`; the supplied metrizable topology is stronger than that hypothesis. `compactSpace_iff_seqCompactSpace` is at line 418. This uses the already chosen topology and does not select a second topology or compare two candidate atlases.

If index-minus-one compactness is also intended by the prose, its already finite whole native carrier from `homotopy-count-finiteness` is compact in its native topology. No additional boundary compactification is needed for that finite carrier.

### Open interior, density and the old ordinary reference

Metrizability gives `T1`. The image of finite `F` is closed, so its complement, the unbroken native carrier `I`, is open. Because `T` extends the given native topology, the inclusion is an open embedding.

**Density does not follow from these early hypotheses.** The simple abstract case `I = empty` and `F = singleton` is compact and metrizable, with all assertions about sequences from `I` vacuous, but `I` is not dense. This rules out claiming a full dense-interior compactification record at this stage.

Density is already supplied later in the chosen full proof: each required composition/end-breaking collar extends continuously at its endpoint, while every finite collar parameter maps into `I`. Every tagged added face is therefore in `closure(I)`. No new existence theorem is created by postponing this consequence to those unchanged collar obligations. Identity-face points are already in `I`; the separate identity half-collar supplies the positive-neck interior approach needed by the eventual manifold statement.

I inspected all **nine** direct consumers of parameter-compactification:

- `continuation-homotopies` uses the eventual weighted boundary result and may retain the derived compact carrier.
- `parameter-weight-constancy` states a local assertion on the native unbroken topology; no early density or boundary atlas is consumed.
- `end-breaking-collar` and `composition-collar` explicitly build their own endpoint embeddings, with coverage separate.
- `end-breaking-slice-closeness`, `end-breaking-preglue-closeness` and `composition-closeness` concern sequences whose designated convergence is already supplied by `T`.
- `end-breaking-coverage` and `composition-coverage` retain their actual collar, closeness, coordinates, converse-equation and uniqueness inputs in the same topology.

None needs a dense interior or a manifold boundary atlas **before** the separately required collars. `parameter-boundary-topology` subsequently supplies the compact half-line manifold and exact identity/composition/end-breaking boundary.

The old source review cites `NativeInterface/V2/Boundary.lean:558`, `CompactificationAcceptance`, explicitly as an **ordinary reference contract**. That ordinary record includes all-arity building realization, exhaustion, an injective building map, a half-line atlas and dense interior. It is not a proved actual-H producer and is not the scope of the present compactness deduction. The current parameter-compactification evidence explicitly says that manifold boundary charts occur downstream. Do not resurrect the stronger ordinary reference as a hidden input.

### Exact substitution wording

Replace an incoming `parameter-compactification` edge by its unchanged prerequisites, including `parameter-convergence-topology`; deduplicate only genuinely transitive arrows. This preserves all extraction and analytic obligations while removing the separate compactness assembly.

At retained consumers, use:

> Use the same metrizable space constructed by continuation-homotopies--parameter-convergence-topology. Its compactness follows from the existing fixed-index bound, retained extraction/classification, class and energy convergence, and finiteness of the tagged composition/end-breaking carrier. This does not assume density or boundary charts; those are supplied by the already required recovery collars and parameter-boundary-topology.

Do **not** broaden `parameter-convergence-topology` to prove compactness or collars. Its original node record can remain unchanged.

## 2. Countable chart cover

Use the actual positive-neck native-zero carrier as a subtype of

    real neck × (original Hilbert parameter × original Hilbert parameter)
      × ContinuousMap(ChordInterval × ChordInterval, actual Target).

The target is the original finite-dimensional full product, with its second-countable topology. The compact source square is locally compact and second countable. The exact existing APIs are:

- `JainFirst/Analysis/SeparableHilbertParameters.lean:46`, `secondCountableTopology_hilbertParameters`.
- `Mathlib/Topology/ContinuousMap/SecondCountableSpace.lean:86`, `ContinuousMap.instSecondCountableTopology`; its hypotheses include **both** local compactness and second countability of the source.
- Products and subtypes preserve second countability. The project already applies this exact native-map argument in `NativeSelectedContinuationRegularityGlobal.lean:57`, `nativeCarrier_secondCountable`.
- The actual retained weighted state, with its original weight, trace planes and exponent 4, is second countable by `CobordismFixedBoundaryFiniteJointSeparable.lean:28`, `cobordismFixedBoundary_finiteJointStripW1p_secondCountable`. Product with the geometric real line and the original relative parameter pair supplies the chart-domain instances; no replacement Sobolev norm or separability assumption is needed.
- `Mathlib/Topology/Compactness/Lindelof.lean:582`, `TopologicalSpace.countable_cover_nhds`, extracts a countable subcover from a neighborhood at every point. The project already uses that theorem in `CobordismFixedBoundaryCountableRegularityCover.lean:24`, `exists_cobordismFixedBoundary_denseRegularParameters_of_localCover`.

For every actual positive-neck native zero, choose one of the **already required** joint native zero charts with its actual native neighborhood. Restrict its chart domain and native image to `tau > 0`. This is an open restriction and changes neither the physical map, neck nor relative parameter. The resulting images are neighborhoods in the same global native subtype topology. Apply the countable-subcover theorem, retaining the chosen chart attached to each selected point. The existing finite stage/complete-chord carriers permit the finite union of these countable covers.

The index set is allowed to be a countable set of chosen native centres with dependent state spaces. Each selected state space is the same retained weighted space attached to that chart; there is no need to identify the different state spaces or choose a new global chart. The one relative parameter pair remains the common parameter space for the downstream countable residual intersection.

### The decisive native-neighborhood gate

The exact required local output is: at every original `(tau,c,u)` with `tau > 0`, there are an open source neighborhood of the retained joint zero and an open neighborhood of `(tau,c,u.map)` in the original native carrier, and a homeomorphism between their zero/native subtypes, preserving `(tau,c)` and the literal physical map. Relative zero-neck charts remain owned by the separate relative-boundary part of parameter-sections and identity-face regularity.

The current contracts already require this meaning jointly: native-local-zeros says to retain the original native-to-weighted coverage, smooth finite-energy recovery and compactness topology, then restrict those same family-preserving charts to `H_(tau,c)` when parameter-sections is constructed. The latter already says to retain the local native zero correspondence, including relative boundary charts. This is the strong local-chart meaning under which the countable cover is merely a topological deduction.

Current source acceptance does not complete the gate. `NativeSelectedContinuationZeroChartsHomeomorph.lean:62`, `exists_continuation_nativeZero_homeomorph_of_closedRange_finiteKer`, returns explicit open source/native neighborhoods at lines 77–82. `NativeSelectedContinuationZeroChartsMovingActual.lean:86`, `exists_actualMovingContinuation_localZeroChart`, returns the corresponding fixed-prescribed-moving-family neighborhoods at lines 122–128. These are models for the required output, not proof for a varying geometric neck. `NativeRelativeContinuationSectionMovingSelectedAttachment.lean:17` explicitly excludes a completed native smooth atlas and its coverage; its `RetainedMovingNativeSectionAt` at line 123 must not be relabelled as that output.

A jointly smooth residual and a pointwise zero/PDE equivalence are insufficient: without an actual native neighborhood the countable-subcover theorem has no neighborhood cover to select. Preserve that existing realization duty explicitly while keeping parameter-sections Open. No status promotion follows from current hashes, imports, or the fixed-family source. I did not use unaccepted PR208 as acceptance evidence.

### Exact substitution wording

Replace `parameter-chart-cover` in `parameter-regularity` by its existing `parameter-data`, `parameter-sections` and finite-complete-chord prerequisites. Record in the regularity review:

> The countable cover is the countable subcover of the same jointly open native zero-chart neighborhoods already required by parameter-sections together with native-local-zeros. The original positive-neck carrier is second countable by the actual real/Hilbert/continuous-map product and subtype instances. The actual weighted chart sources are second countable at the original weight and trace planes. Parameter-sections remains Open until its required joint native neighborhood homeomorphisms, native coverage, recovery and relative boundary charts are supplied; joint residual smoothness alone does not close it.

Do not add this as a new claim of the already Formalized fixed-family native-local-zeros node.

## 3. Net accounting and independent graph check

My own `verify.py` reads the pinned baseline through Git, expands the exact existing prerequisites of these two removed IDs and performs its own ancestry computation. It does not import the author's migration or use its ledger.

The simulation confirms:

- Exactly two original Open IDs removed, no new IDs, no surviving status change.
- `771 -> 769` nodes and `146 -> 144` Open, with `615 Formalized` and `10 Conditional` unchanged.
- DAG and exact full target closure remain valid.
- Every old surviving prerequisite remains available transitively for every surviving node.
- The original topology, parameter-sections and native-local-zeros producer records are unchanged in the simulation.
- No Conditional guard points at a retired ID.

This proves structural accounting for those exact substitutions, not native theorem acceptance. No layout or rendering was edited or audited here. If the root combines these cuts with other changes, its integration must rerun the canonical blueprint checks and geometry preservation against the actual resulting state.

The mathematical adapter cost is finite-carrier/subsequence case elimination plus pinned metric sequential-compactness, and native second-countability plus a pinned countable subcover. There is no new analytic estimate, selector, norm transport, native topology, chart construction or geometric hypothesis introduced by either **correctly interpreted** substitution. The existing chart/topology/extraction/collar producers retain all their unfinished work.
