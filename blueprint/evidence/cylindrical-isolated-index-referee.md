# Source referee draft: cylindrical native-zero recovery and isolated index

**Review date:** 6 December 2026.  
**Status:** source-level mathematical and consumer-contract review; **whole-set strict compilation and exhaustive audit execution are pending**.  
**Reviewed proof-source commit:** `bdf1428ba44f2a548699aad3f38d5c7ed8d740b0`.  
**Publication boundary:** this draft is not a compiler receipt, an axiom-inventory result, a completed dependency-closure validation, or a blueprint status promotion. The source hashes below identify the reviewed snapshot. They must be refreshed if compiler-driven changes alter any source before publication.

## Exact contribution and conditional scope

The addition fills the specific native-zero recovery and isolated-to-full-index-one handoff identified in [the previous cylindrical rigid-finiteness review](cylindrical-rigid-referee.md). It works with the original cylindrical `StripData`, original lower and upper analytic embeddings, original physical-family selection, and one original positive exponential weight.

For every nonstationary centre and every weighted section `C` carrying the original selection's certificate, the geometric constructor supplies a genuine open neighbourhood `N` of zero, contained in `C.S.region`, such that **every** `b ∈ N` with `C.sectionMap b = 0` is the map of a smooth finite-energy native `Strip A input output`, with literal map equality `v.map = C.S.map b`. The theorem does not begin with a native representative, represented-core premise, smoothness premise, or finite-energy premise for that unknown zero.

The original physical phase then gives a continuous injection of all local sliced zeros into the original translation quotient. If the centre's native orbit is isolated and this same section has onto Fredholm derivative, that derivative has full index one. Its original certificate identifies that index with `CrossBlock.levelIndex`, the index of the selected zero-weight reference operator.

Combining the converse with the existing index-one-to-isolation theorem gives equality of the complete index-one and isolated subsets of the original quotient. Combining that equality with the existing rigid-finiteness theorem gives `Finite (Floer.SplitProduct.IsolatedStrip input output)` for each pair of **distinct full original chords** of the retained outgoing member, and of the retained incoming member under exactly `edge ∉ s`.

The local native-recovery premise has therefore been eliminated from the final retained applications. The original relative chain energy-index identity and all-strip regularity remain hypotheses. No actual regular parameter, relative energy-index identity, full weighted matrix, or index-two boundary compactification is constructed by this addition.

## Public conclusions and their exact remaining hypotheses

### Local recovery and the index converse

`NativeCylindricalZero.selectedLocalRecovery` retains:

- A finite cylindrical factor set `D`, the original cylinder times sphere-product target, and its original symplectic form.
- The actual smooth embedded lower and upper manifolds, their boundaryless finite-dimensional models, and the same proofs identifying their ranges with the original supports `L₀` and `L₁`.
- The original zero-Hamiltonian datum `A` and one supplied `MixedStageCobordismRelativeUniformFamilySelection ... A r η`.
- Lagrangianity of those actual two embeddings and the original positivity witness `0 < δ`.

Its conclusion is `SelectedLocalRecovery` for every nonstationary native centre and **every** weighted section carrying that same selection's certificate. The premise is not restricted to a separately chosen convenient section. Its reference longitudinal L² estimate comes from that certificate's `physicalSlice hn`, using the actual weighted translation jet of the centre.

`NativeCylindricalZero.selected_index_one_of_isolated` adds the original centre, its nonstationarity, `LevelRegular` at the same `δ`, and isolation in the original native quotient. It does **not** use a relative energy-index identity, a compactness theorem, a common end-readout rate, or `η ≤ r`. The original certificate supplies the genuine nonzero translation kernel vector, the derivative, Fredholmness and the index comparison; `LevelRegular` supplies surjectivity of that same derivative.

`NativeCylindricalZero.selected_isolated_iff_index_one` and `NativeCylindricalIsolated.isolated_set_eq_indexOneQuotient` additionally retain `hηr : η ≤ r` and `AllStripsRegular`. This margin is needed by the already-existing index-one-to-isolation direction. It is not inferred from an arbitrary supplied family-selection function. These equivalence statements do not require distinct ends.

### Final outgoing and incoming finiteness

The two final heads are `NativeCylindricalIsolated.retainedData_outgoing_isolatedStrip_finite` and `NativeCylindricalIsolated.retainedData_incoming_isolatedStrip_finite`, both in `NativeCylindricalIsolatedFinitenessAligned.lean`. Their complete retained setup is:

1. Finite vertex and edge types, the original graph `G`, its incidence equivalences `φ : ∀ v, Fin 3 ≃ G.Incident v`, and the chosen edge.
2. The original compatible reference structure `Jref`, prescribed compatible upper structures, radius `R` with `0 < R` and `R < 1 / 8`, original height `a`, collar `U`, and actual `EndFamily Q` with its supplied `EndMembers` proof `hQ`.
3. The original test window `W`, stage `s`, and Hilbert parameters `p` and `b`. The datum is literally `retainedData hQ W p s b`. The outgoing profile is the original buffered profile at height `C + 1`; the incoming profile is the original buffered profile at height `-C - 2`.
4. One `MixedStageCobordismRelativeUniformFamilySelection` for the actual `lowerEmbedding` and `upperEmbedding`, their literal existing range proofs, the same datum, and parameters `r, η`.
5. `hEI : RelativeChainEnergyIndex` for this selection. Its contract, in `CrossBlock/Interface.lean:116–123`, quantifies over each original native strip and every finite matched chain with the same full exterior chords, and identifies the original source-minus-chain energy with π times their full selected index difference.
6. `hReg : AllStripsRegular ... δ`. Its contract, in `CrossBlock/Interface.lean:142–146`, includes `0 < δ`, `δ < η`, and `LevelRegular` for every original strip, including stationary ones, at this same weight. `LevelRegular` at lines 104–114 retains the exact weighted section and selection certificate and requires its derivative to be onto.
7. `hηr : η ≤ r` and `hEnds : input ≠ output`, where `input` and `output` are full original Hamiltonian chord paths. Incoming additionally requires `edge ∉ s`. Outgoing covers every stage; incoming includes `s = ∅`.

`EndMembers` is substantive retained data: `CylindricalEndData/Interfaces.lean:199–219` preserves the height Hamiltonian, lower and prescribed upper complex structures, original chord germs, the seed at parameter zero, endpoint nondegeneracy, finite complete end-chord carriers, and the common lower final-frame structure. It is not a fresh zero-energy, regularity, or finiteness hypothesis about the cylindrical strip carrier.

The two final proofs supply zero Hamiltonian via `retainedData_hamiltonian_zero`; lower and upper Lagrangianity via the original `lowerEmbedding_isLagrangian` and `upperEmbedding_isLagrangian`; and weight positivity via `hReg.1`. They then apply the original retained-data index-one finiteness theorems. All confinement, factor-cost, finite-chord, closed-support and transversality obligations needed for that upstream finiteness theorem remain discharged by the existing retained-member construction.

No local recovery, unknown smoothness, unknown finite energy, compactness of the entire noncompact target, finite realized-class set, finite chosen subcarrier, extra index filter, or new weight selector remains in either final theorem.

## Mathematical checks of the new argument

**The radius is genuinely available.** The spatial section contract does not identify its radius with the compact geometric tube's radius. `NativeCylindricalZero.radius` is the minimum of the two, and `region` intersects the original section region with the corresponding strict bound on `fullBoundedValue`. Positivity, openness, zero membership and inclusion in the original region are proved. The section, derivative, weight, frame, target map and endpoint paths are unchanged by this neighbourhood restriction.

**Every weak zero uses the literal geometry.** The ambient normalization, almost-complex structure and zero Hamiltonian field are attached to the original inclusion. The physical readout uses the original tube's exact readout and globally smooth formula. The principal and zeroth-order coefficients are identified with the original spatial section coefficients. The moving trace planes are those of the original two embedded branes. The completed weak-zero bootstrap then proves closed-strip smoothness, the original raw-jet identity and the literal physical PDE for `C.S.map b`.

**The boundary and ends are complete.** The finite boundary traces use the original tube's lower and upper exactness. Continuity and the original ends supply the entire compactified edges. Every point of both full chord paths is retained. The final `Strip` constructor uses these exact proofs and the map `C.S.map b`; no alternative solution is selected.

**Finite energy is proved before constructing a strip.** The generic `Floer.ConfinedMapEnergy.stripFiniteEnergy_of_longitudinal_memLp` takes a smooth compactified map satisfying the original equation and an ambient longitudinal L² estimate. It bounds the original symplectic form and actual almost-complex structure on the map's own compact image and concludes integrability of the original strip density. It does not assume the map is already a native strip and does not assume a compact cylindrical target. For a completed zero, positive weighted Sobolev control supplies unweighted L² of the coordinate value and longitudinal derivative. Reference-subtracted readout estimates give L² of the full physical longitudinal derivative. The reference derivative's L² estimate comes from the same certified physical translation jet and the bounded original frame matrix.

**The index proof uses all zeros, not only represented zeros.** Local recovery chooses representatives with the prescribed literal maps. The native strip topology is induced by those maps, so the resulting choice is continuous; injectivity follows from the original tube-map injectivity. Nonstationarity is ensured on an open neighbourhood by retaining two distinct values of the centre at the same transverse time. The actual compactly supported physical phase produces a continuous injection of the full local sliced zero set into the original quotient. The existing generic isolated-orbit criterion then gives full index one for the same derivative.

**The finiteness transfer uses the entire carrier.** `Floer.SplitProduct.IsolatedStrip`, defined in `Floer/IsolatedStripCore.lean:20–22`, is exactly the subtype of original quotient points with open singleton. `NativeCylindricalRigid.indexOneQuotient` quantifies over every nonstationary representative with full selected index one. The new equality identifies these two complete sets. It neither restricts the isolated carrier to a predefined index-one subset nor assumes its finiteness.

## Manuscript correspondence and resolved endpoint convention

The reviewed manuscript is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. The following references are exact for the source hash below.

| Manuscript location | Precise correspondence and boundary of the addition |
| --- | --- |
| `sec:intersection`, lines 778–785 | Rigid strips are nonstationary full-index-one strips modulo longitudinal translation. The new carrier equality identifies them with isolated native quotient points under the retained regularity hypotheses. |
| `eq:fixed-index-energy`, lines 814–824, and `eq:finite-strip-count`, lines 826–827 | Fixed-end index-one finiteness is the existing upstream rigid-finiteness construction. The new result transfers that finiteness to the whole isolated carrier used by count adapters. The original relative energy-index identity remains a retained hypothesis. |
| Product discussion, lines 960–968 | The manuscript identifies regular isolated classes with rigid strips. The new cylindrical converse supplies the analogous necessary identification for the cylindrical carrier; it is not a new product-decomposition proof. |
| `lem:isolated-forward-slice`, lines 2581–2600 | The exact forward continuous-injection criterion is the pre-existing `Native.StripAnalysis.stripIndex_eq_one_of_forward_slice`. The new theorem constructs its input for the original cylindrical section. |
| `lem:vertex` proof, lines 2793–2828 | The physical phase, nonzero translation jet, recovery of nearby completed zeros, and continuous injective quotient readout are the explicit model for this addition. Those lines occur in the vertex proof; the addition instantiates the same analytic argument on the cylindrical target. It does not claim that the vertex lemma itself states the cylindrical theorem. |
| `subsec:cobordism`, lines 1194–1218 | These are the two-block matrix and diagonal identification consumers. The new isolated/index equality and distinct-end finiteness provide an attachment; the whole diagonal weighted-complex identification remains separate. |
| `subsec:cobordism`, lines 1237–1250 | The weighted index-two boundary identity is not proved here. Local recovery and finite zero-dimensional carriers alone do not prove this compactification or its weighted boundary. |

There is an apparent naming difference that must be resolved explicitly, rather than asserting literal agreement of `input`/`output` names. The manuscript at lines 783–785 uses `x → y` with negative end `x`, positive end `y`, and weight in row `y`, column `x`. The Lean definition `Floer/StripCore.lean:62–70` names the positive end `input` and the negative end `output`; `StripParameterTopology.lean:33–39` confirms the compactification's orientation. Thus the same physical manuscript strip `x → y` is a native `Strip A y x`, and its isolated class belongs to `IsolatedStrip y x`.

This difference already has a formal adapter. `Pairwise/NativeCylindricalDiagonalCounts.lean:45–59` defines the native matrix with negative ends in rows and the increasing-s manuscript matrix with positive ends in rows, using **the same original isolated class and exactly the same weight**. `increasingIsolatedMatrix_eq_transpose` is proved by `rfl`. `stageIncreasingMatrix_eq_transpose` at lines 78–85 gives the corresponding adapter for the existing `StageCounts.matrix`, whose native convention is explicit in `StageCountsCore.lean:40–44`. The historical alignment is recorded in `cylindrical-diagonal-geometry.json` under `paper_alignment` and in [paper-novel-formalization.md](paper-novel-formalization.md), “Paper correspondence.” `VertexSelectedContinuationCount.lean:183–185` likewise states its native input/output conversion explicitly.

The new finiteness application is sufficient for each distinct-end entry on either convention: apply it to native `(input, output) = (y, x)`, using the symmetry of inequality. The carrier, physical map, equation, energy, full Fredholm index and coefficient weight stay the same. No `s ↦ -s` change of variables, class negation or weight inversion is performed. Therefore the smallest appropriate amendment is this documented use of the already-existing transpose adapter; **no paper change is indicated by this addition**. This is not a blanket review of all manuscript-to-Lean count conventions or of all later matrix assembly.

The theorem still does not provide self-end finiteness by itself, and the matrix adapter's full `∀ a b, Fintype (IsolatedStrip a b)` input is not newly constructed here. The result directly supplies the distinct-end fibres used in cross-block entries. Any whole-matrix assembly must retain the existing separate treatment of the remaining entries.

## Recommended metadata attachment, without a new status claim

No milestone, index, coordination record, graph edge or frozen layout is changed by this draft. After exact compiler and audit acceptance, the appropriate existing attachments are:

| Existing record | Appropriate evidence update | Status boundary |
| --- | --- | --- |
| `cross-block-equation--rigid-finiteness` | Append this contribution as the downstream equality with the complete isolated carrier and the two literal retained-member finiteness applications. Link the final aligned source, selected recovery, and exhaustive audit. Preserve the existing full-index-one action statement. | Keep **Conditional**, with the original relative energy-index and all-strip regularity inputs. |
| `end-blocks` | Replace only the outstanding *cylindrical rigid-index identification* sub-obligation with the precise conditional carrier equality and its same-datum hypotheses. Keep the existing weight, end-reference, regular-member and diagonal split obligations explicit. | Keep **Open**. |
| `cross-block-equation` | At most link the recovered finite distinct-end carriers as supporting evidence for one prerequisite. No new weighted boundary or matrix identity is supplied. | Keep **Open**. |
| `blueprint/README.md` current cylindrical-rigid paragraph | Qualify the old statement that the cylindrical converse and whole isolated-carrier attachment remain separate, by linking this later contribution once accepted. Preserve the historical scope of the earlier rigid packet. | Documentation only; no broad node closure. |

### Optional single new prerequisite action

No current active action states exactly the cylindrical isolated/index-one identification. If the coordinator wants this bridge visible in the chosen full-proof graph, the smallest nonduplicative addition is **one** new prerequisite of `end-blocks`, rather than changing the existing rigid-finiteness statement or bundling recovery and finiteness into one node:

- **Suggested id:** `end-blocks--cylindrical-isolated-index`.
- **Title:** Identify cylindrical isolated orbits with full-index-one strips.
- **Statement:** For each original outgoing cylindrical member at every stage, and each original incoming member at a proper stage `edge ∉ s`, the isolated points of its original nonstationary translation quotient are exactly those with a representative of full selected Fredholm index one, for every ordered pair of full original chords.
- **Assumptions:** Retain the same `retainedData hQ W p s b`, actual embedded branes, physical-family selection, full original endpoint paths, positive weight `δ` in its family window and the selector's `η ≤ r`. Interpret all indices through that selection's certified native derivatives. No relative energy-index identity or distinct-end hypothesis is needed.
- **Proposed status after strict acceptance:** **Conditional**, pending `cylindrical-test-curves--all-strip-regularity` for the same selected member and original weight. The available theorem is the complete deduction under that retained input; it does not select the member.
- **Inputs to verify with the graph coordinator:** `cylindrical-test-curves--all-strip-fredholm` for the original selection/window/certificate; `cylindrical-test-curves--actual-brane-attachment` for the actual Lagrangian embeddings; `cylindrical-window--hamiltonian` for the retained member's zero Hamiltonian; and `cylindrical-test-curves--all-strip-regularity` for the same onto weighted derivatives. These are mathematical inputs, not evidence or audit nodes.
- **Existing consumer:** add this action as a prerequisite of `end-blocks`, whose unchanged evidence already records rigid-index identification as an outstanding component. Preserve all existing action statements, statuses and positions. The new action needs its own manually chosen free position; do not regenerate the frozen layout.

The distinct-end whole-isolated-carrier finiteness theorem can remain an explicitly named corollary in this evidence and in the existing rigid-finiteness evidence. A second node is warranted only if the chosen native weighted-count assembly actually consumes a separate all-isolated-finiteness action. In that case use a separate statement `cross-block-equation--isolated-finiteness`, scoped to distinct full chords, with prerequisites the new carrier-identification action and the existing `cross-block-equation--rigid-finiteness`; retain conditionality on the original energy-index and all-strip regularity inputs. Do not silently add self-end finiteness or replace the original rigid carrier. Without that demonstrated consumer, adding the second node would duplicate a consequence and enlarge the active graph unnecessarily.

The following actions remain untouched: `cylindrical-test-curves--all-strip-regularity`, its cross/stationary/diagonal regularity selections, `cross-block-bubbles--relative-chain-energy-index`, `cylindrical-test-curves--selected-comparison-endpoints`, `cross-block-equation--index-two-boundary`, and `cross-block-equation--broken-end-weights`. This addition claims neither their constructions nor ownership of their parallel work.

## Independent review and pending machine checks

The `paper_frontier` author wrote the four isolated-index/finiteness implementations and the combined audit. The `cylindrical_bridge` author independently reviewed those implementations and the final retained applications, checking all-zero coverage, original topology, same `C` and certificate, unchanged weight, actual branes, whole carrier and endpoint quantifiers. Conversely `paper_frontier` reviewed the geometry/coefficient/regularity implementations and the root's energy/recovery/selected attachments for mathematical and witness alignment. Root retains responsibility for the final evidence, validation and metadata.

`NativeCylindricalIsolatedIndexAudit.lean` is designed to require all twelve implementation owners as direct public imports and direct import-all imports. It requires exactly **51 public heads: 46 theorems and 5 definitions**, each with its exact originating module, public visibility and declaration kind. It enumerates every actual-origin declaration from those modules, including private helpers and generated declarations, and recursively permits only `propext`, `Classical.choice` and `Quot.sound`.

The `bdf1428` source checkpoint differs from the original reviewed implementation only by explicit `include ... in` binder guards. An independent source comparison confirmed all thirteen files at that immutable commit equal the current owned files and their recorded expected-source hashes. These guards retain the original normalization, centre, frame and trace witnesses in the theorem parameters; they do not replace the section or add a new analytic premise.

At this checkpoint, `JainFirst.Floer.ConfinedMapEnergy` alone has passed a strict local compile at source SHA-256 `5dd366164a8e8ac2c2a53f99cf61f843ec95cb2de8034b089b5b63d08c50200f`; the root inspected that receipt. The other implementation roots and the combined audit are still pending. This isolated successful component is not acceptance of the full contribution.

Those are the written audit's checks, **not an execution result**. The final publication must record fresh strict receipts for the exact accepted sources, the audit's actual inventory and axiom result, the toolchain/configuration/dependency bindings, and any separately reused upstream evidence. Existing historical rigid-finiteness receipts must not be described as fresh recompilation of that older contribution.

## Separate hosted-scaffolding review

The independently checked published helper commit is `50ffeb2ce153f03d20672c6854b89f01ba6c6f31`, for **validation-only PR #18**, based on and targeting `codex/base-conservation-verification-20261206-33b22`. Its source pin is the separate immutable proof commit `bdf1428ba44f2a548699aad3f38d5c7ed8d740b0`; it is not a request to merge either verification branch or to give the proof automatic acceptance. After fetching that exact commit, the reviewer independently compared all eleven helper/workflow files with their published Git objects: every published byte string matches the reviewed local file and the hash below.

The review found no source-level blocker in the hosted-validation design. The scheduler body below its hosted-runner guard is byte-for-byte identical to the existing `33b22` scheduler; only the guard is changed to the owned validation PR. The workflow retains read-only repository permission and separate checkouts for helper code and pinned proof source. All thirteen target names and source paths agree across the specification and target list. All Python helpers parse without executing the runner-only code.

Before validation, all thirteen owned receipts and all six owned artifact parts are removed; the scheduler is called with every owned root strict. A successful candidate additionally requires current strict target receipts, unchanged pinned source bytes, and the complete recursive changed-source replay validation. The changed-source policy is created before cache restoration and includes every modified project source and all thirteen roots. The original producer cache is recognized only by its exact `1cabafaff1e8a0c9833e419511dd08a774218a27` source/compiler/DAG marker. Later checkpoints use this PR's distinct schema and cache key, and still require the per-module checks. Failed jobs can preserve checked per-module progress, but the acceptance candidate is written only after the strict checks succeed.

No local or hosted proof build was performed as part of this scaffolding review. Pinned official external caches remain an explicitly inherited foundation. Job success, if later obtained, still needs independent provider/source/receipt review and does not change any blueprint status by itself.

| Reviewed helper | SHA-256 |
| --- | --- |
| `.github/workflows/cylindrical-native-zero-validation.yml` | `ee52ffc84bb7c0094695c177aa32a014b6793e6c3e6291a4bdf1a4e5a32a7f0e` |
| `.github/scripts/cylindrical-native-zero/bootstrap_external.py` | `2d09dfbe8529ca4cc19478c7bc8496e4a1bb97d43f8cf7d1aaaea27d452a6aa3` |
| `.github/scripts/cylindrical-native-zero/ci_common.py` | `155f9d61f0c18c0a5e6508afeecf081aaf6eb195a36c63119c072ee7da17592c` |
| `.github/scripts/cylindrical-native-zero/expected-sources.json` | `480c57d5474f7018dd027a872838296831c867a00b36e07cbb9f9e0e7ad5b5fa` |
| `.github/scripts/cylindrical-native-zero/lean_build.py` | `0b1ccf17f4c2fbd98295e8958c6571a9085b8071d6ffc1784c5dfa2507c0e9fe` |
| `.github/scripts/cylindrical-native-zero/package_evidence.py` | `5faab17f7544354fa2d8966404d03e8da6f911ae95e5d8b639da67e5e2b87617` |
| `.github/scripts/cylindrical-native-zero/prepare_ci.py` | `0d860c15c355620bc8ea2d94cd6b18a0a950fd7402cec4410124e796e868fed3` |
| `.github/scripts/cylindrical-native-zero/run_validation.py` | `2af1ceaea726f130cd41478720e643f2a16607eb8134505509aedd6a6f464f42` |
| `.github/scripts/cylindrical-native-zero/source_policy.py` | `f26a300e75a16f7a9141268428e7ba72451467003d34744c83bc8bf11a383cef` |
| `.github/scripts/cylindrical-native-zero/stamp_cache.py` | `7d44da9bc154bbe6a91bf4e6efefb72bddee1cbdebaf6da53efd7aa126bbf66f` |
| `.github/scripts/cylindrical-native-zero/targets.txt` | `9b3c01651c00a6f8319c053caedcb898daf19a5ebf8771510cd941b97e1e1d62` |

## Reviewed source snapshot

The table is a source-review fingerprint only. No compiler acceptance follows from a hash. The root should refresh it after any compiler-driven correction and bind final acceptance separately.

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Floer/ConfinedMapEnergy.lean` | `5dd366164a8e8ac2c2a53f99cf61f843ec95cb2de8034b089b5b63d08c50200f` |
| `JainFirst/Pairwise/NativeCylindricalIsolatedFiniteness.lean` | `02b37a8d5c1e0fa8c489b03804adf67049cb153666fe78d73a6d8ec46e97aa62` |
| `JainFirst/Pairwise/NativeCylindricalIsolatedFinitenessAligned.lean` | `d7ec3d81853b1e02744d1c1fa60c6c16b8957fe924160b9bfa7394abba606a7a` |
| `JainFirst/Pairwise/NativeCylindricalIsolatedIndex.lean` | `8d39414389ba5f6ac4e107008df284a20098da2b6f697e5ad142f23f4fb9dd57` |
| `JainFirst/Pairwise/NativeCylindricalIsolatedIndexAudit.lean` | `face9dc66157dfd85b823b464abebd7c8982c6598910a1b332e58fbf67b62067` |
| `JainFirst/Pairwise/NativeCylindricalIsolatedIndexSlice.lean` | `d2885506defca04f334bdf51cfad0f874e680c7a52102169c624a48f45fc56e9` |
| `JainFirst/Pairwise/NativeCylindricalZeroEnergy.lean` | `c32aa002b79ed9f74817a0a756606387285ed31184e7486d2dd8e0e43bde9b4c` |
| `JainFirst/Pairwise/NativeCylindricalZeroEnergyReference.lean` | `5bceb0d58d68a4345eaba18badb48c2e88d371a0c1f021587b2a16e04b17057f` |
| `JainFirst/Pairwise/NativeCylindricalZeroGeometry.lean` | `a1dfb1fb6097f329754ea71fbf6d79d7675b1f7e466a7b76a8c44ee504c32627` |
| `JainFirst/Pairwise/NativeCylindricalZeroGeometryCoefficients.lean` | `bce481cc0298eb88e4816d5b38b218608f63a8edfa34178f2a70e118f54438cc` |
| `JainFirst/Pairwise/NativeCylindricalZeroRecovery.lean` | `a7b3954eec351ddb5bb803854005d486561f12d1faa8ad49c8c91b5c73a74790` |
| `JainFirst/Pairwise/NativeCylindricalZeroRegularity.lean` | `ef68aa930c6d57218c6911bae15f3db55b4e7e78be0dade7435e36bf78582d7c` |
| `JainFirst/Pairwise/NativeCylindricalZeroSelected.lean` | `344a75affcf467f5fb39a5f94d091c4b5e61ef89e3f99960edc658149eac7135` |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `c98555c82b9cb6a8b7f6b59d8440eb163c6be901d2e978c2f810b63a9fb1c74d` |
