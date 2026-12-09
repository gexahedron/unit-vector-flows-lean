# Independent mathematical and manuscript review

## Review status

PASS for the original mathematical contract and manuscript correspondence, at the exact source fingerprints below. The independent review covers the six reused geometric/topological modules and the three new attachment/consumer modules. The all-nine-case theorem proves local constancy on the entire original native fixed-member fibre, which is stronger than the requested index-one restriction. Strict compilation, exhaustive kernel-axiom audit and executable build-evidence acceptance remain separate gates; this document does not itself confer those checks.

Reviewer: independent `gap_triage` agent, session `577a734b336d`, 9 December 2026. The review began from repository source baseline `bf2c92c6a506a50c386cddc8ed1865e111bc0644`; the separate current action claim was published at `e274897950f76d1e57f993b87563962488af3a21`.

## Original contract

Action: `transverse-test-image--continuation-class-local-constancy`.

> For every required continuation problem and every pair of full chords x, y, the original labelled class of native K-strips is locally constant on the index-one fibre of K from x to y with its native topology.

Original assumptions:

> Use the required selected comparison problems and retained data specified in continuation-analysis--end-window-passage.

The reviewed result must retain every original full chord path, selected continuation member and its parameter, positive weight, physical map, lower analytic track and upper support. The moving class must be the installed common coefficient-label class of that same map. It must not be a projected trace-only class or a class for a substituted fixed Lagrangian analytic boundary.

## Geometric proof review

`Radial.radial_mem_region` proves that every radial state `t • x`, for `0 ≤ t ≤ 1`, remains in the exact original weighted source region. Its proof uses the actual linear continuous value reader and the original source radius; it changes neither radius nor weight. `exists_radial_native_homotopy` uses `SpatialStripTube.continuousOn_map` and compactified-square evaluation to construct a jointly continuous homotopy of the literal physical maps. No continuity of a separately chosen breaking frame or centre-only approximation is used.

`Class.signedSquareClass_eq_of_regional_native_readout` applies the existing fixed-end homotopy theorem for signed integral square classes. Its endpoint clauses fix the complete paths `input` and `output`, for every transverse parameter, rather than only endpoint corners. The moving tracks are used first as the actual analytic sides of every interpolated map; only their inclusion in the fixed coefficient labels is applied afterward. The homotopy is not asserted to consist of solutions, and no such assertion is needed for class invariance.

`RegularWitnessClass.exists_native_signedClass_neighborhood_of_regularAt` legitimately handles a native solution represented away from the original chart centre. It compares both the given represented state and a nearby recovered state with that same chart centre, then uses transitivity. It never equates the given solution with the centre. The extension of `RetainedNativeChart.full_sides` to every compactified longitudinal point is complete: the two endpoints use `full_ends` and the centre's actual boundary traces, and an interior point uses `finiteStripParameter` and its exact inverse identity. There is no missing boundary-at-infinity hypothesis.

## Native topology review

`RegularWitnessRegion.exists_native_neighborhood_of_retained_regular_witness` restricts the existing zero homeomorphism of the same retained chart. The preimage of the original tube region is open in the native zero carrier. The proof lifts that relative open set to the ambient parameter/map product and then restricts to the fixed original parameter. The resulting `U` is an open subset of `C(ChordInterval × ChordInterval, M)`, contains the actual given map, and supplies original regional zeros for every native continuation solution with the same full chords and map in `U`.

Consequently the neighbourhood is in the original compact-open map topology. It is not a small-coordinate-norm substitute and does not assume a finite collection of charts, a compact solution carrier, or translation invariance of a genuinely nonautonomous equation. The original `NativeCarrier` from `NativeSelectedContinuationRegularityGlobal.lean` is the subtype of the parameter/map product carrying precisely this topology. Restriction to its fixed-parameter fibre and any further index-one subspace preserves these neighbourhoods.

## Original classes and moving labels

`RegularWitnessReadback.exists_native_polygonClass_neighborhood_of_regularAt` identifies the signed-square result with the original `ContinuationStrip.polygonClass` for fixed boundary supports. The equality is in the integral `PolygonClass` itself, before any character evaluation; it is stronger than constancy of one numerical or field-valued weight.

For moving data, `exists_native_coefficientView_class_neighborhood_of_regularAt` keeps the true moving trace in the source solution type and uses the coefficient-only view of its same compactified map. `RegularWitnessMoving.exists_retainedK_coefficientClass_neighborhood_of_regularAt` discharges the lower inclusion with `selectedTrack_subset_movingCoefficientLower`, uses the original time-one Hamiltonian image, and transports only across the proved equality `commonLabels_eq_nativeSupports`. The upper support is unchanged. The resulting class is exactly the published `retainedK_coefficientClass`, for either comparison direction, every supplied selected member and parameter, and the complete original input/output paths.

The underlying inclusion in `ContinuationMovingCoefficientLabels/Geometry.lean` retains the planar coordinate and all sphere factors through `originalCylinderAssembly`; it follows from the actual full compact support, not from projection to a planar trace. Its proof is independent of the existence of the later relative homotopy family.

## All required paper problems and the original selection

`Main.PaperClassLocallyConstant` was compared branch by branch against the existing `PaperContinuation` and `PaperFamilyRegular` definitions. It covers precisely the existing nine constructors:

| Constructor | Original endpoint/label preservation |
| --- | --- |
| `ordinary` | The source/destination ordinary data, stage (including empty stage), vertex constraint and edge-stage upper support are unchanged. |
| `compactPhysical` | Both full original physical trace-end chord carriers and their actual upper support are unchanged. |
| `compactFinal` | The final-frame datum, actual Hamiltonian-image lower support and the original upper support are unchanged. |
| `ordinaryToIncoming` | Ordinary output and original incoming physical input retain their complete maps and ordering. |
| `incomingToOrdinary` | The converse ordering uses the same original physical and ordinary carriers. |
| `selectedCompact` | The two distinct selected member parameters `pminus` and `pplus` are retained; they are not identified or replaced by a baseline member. |
| `ordinaryToSelectedIncoming` | The original selected incoming member `Q.data p` and ordinary member are retained. |
| `selectedIncomingToOrdinary` | The reverse comparison retains the same `Q.data p` and original ordinary datum. |
| `selectedMoving` | The actual retained cylindrical datum, both directions, original moving lower track, exact upper support, full end-chord carriers, and installed `retainedK_coefficientClass` are retained. |

`paperClassLocallyConstant_of_same_regularMember` consumes `PaperFamilyRegular` at the caller's exact original parameter `c` and weight `delta`; it performs no selection. `same_selected_parameter_has_localConstant_classes` uses that same `c` for the whole already-selected collection.

The independently written consumer `exists_original_regular_parameter_with_class_constancy` calls the already accepted original countable-family selector once, in the prescribed nonempty open parameter set, and retains that exact output parameter together with both its regularity and its class constancy. This is a joint initial-selection consumer, not a second downstream choice. Its only weight input is the original `OriginalPacketCylindricalWeight`; there is no new assumed regularity, class identity, homotopy, confinement, or relative-family construction.

## Explicit original index-one restriction

`Topology.NativeClassLocallyConstant` equips the actual `ContinuationStrip` type with the topology induced by its original compactified map. In `ContinuationStrip` that map is the sole data field; every other field is a proof of its equation, smoothness, finite energy, ends, or traces. Thus no hidden discrete choice or additional topology is introduced. This is the same map topology as the fixed-parameter slice of the existing `NativeCarrier`.

`Consumer.HasRetainedIndexOneWitness` copies every represented-state clause of the existing `NativeRegularAt`: the retained chart, state in its original domain and smooth core, exact map readback, original equation zero, Fredholmness and surjectivity of the literal fixed-parameter derivative, and its equality of index with the chart centre derivative. It then requires that **this exact represented derivative** has index one. There is no arbitrary external integer-valued index function in this consumer and no assumed equality to a new operator.

The fixed-pair and moving consumer theorems restrict the all-native class theorem to this subspace with the inherited native topology. The moving consumer fixes the actual `regularityMovingLowerBrane` and `regularityMovingUpperBrane`, together with the original `MovingJet` feature space of `SelectedMovingFamilyRegular`. These are literal arguments in its index-one predicate, not caller-supplied substitutes. The represented derivative is therefore the exact derivative in the original retained moving atlas. The complete Main theorem already holds before that restriction. No chart-independent geometric index formula is asserted or needed, and no choice-invariance or numerical index-attachment action is promoted.

`original_selected_moving_full_readback` additionally exposes equality of the literal original compactified map, both complete input/output paths and the physical continuation density. It is not merely an equality of coefficient values.

## Blueprint dependency and conditionality review

The current moving-track-label action includes both the fixed selected `K` case and future relative-homotopy `H_tau` cases. The present local-constancy action quantifies over fixed required selected `K` problems. Its exact fixed-`K` inclusion and installed class readback are already unconditional source theorems; no `H_tau` or `continuation-analysis--parameter-data` premise appears in the reviewed geometric result. Therefore the Open status of the broader moving-label parent does not by itself mathematically force this action to be Conditional.

The concrete all-nine-case application and original selector consumer have passed this source review. A final promotion still requires fresh accepted compiler/audit/evidence results. Its metadata must disclose the exact fixed-`K` label construction it consumes, add `continuation-regularity` if that accepted selector is used by the final application, and must not imply completion of the full moving-label or relative-family action. Any dependency-arrow correction must be recorded explicitly and leave the original statement and assumptions intact.

## Manuscript correspondence

The manuscript `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, §3, defines the class from the two signed triangles and separately labelled lower/upper sides in the degree-two mapping-cone chain quotient. It records parametrized asymptotic ends and fixes one evaluation through a comparison. The present proof uses exactly that class and fixes the complete chord paths during its homotopy.

In §3.1 the manuscript places every moving lower boundary in the fixed coefficient label `C × P'`, while retaining the genuine moving analytic boundary. The graph-coefficient discussion likewise allows this larger coefficient subset without claiming it is Lagrangian. The reviewed `coefficientView` and installed-label readback implement exactly this distinction. No manuscript amendment is required for this local-constancy step.

This contribution does not prove a compactification, boundary weight identity, continuation count finiteness, chain-map identity, inverse homotopy identity, geometric index comparison, energy bound, or the graph theorem. Those obligations retain their separate scopes.

## Reviewed source fingerprints

The following hashes bind the nine implementation origins actually reviewed: six unchanged geometry/topology modules and three new paper/topology/consumer modules. The unused `NativeNeighborhood` and two weight-evaluation wrappers are excluded from this contribution's required fresh/audit scope.

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/Radial.lean` | `65c2d78b8aa76afb70139b6ee78d032819546a4d3b322e2929594c0c186d99b1` |
| `JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/Class.lean` | `489d9b797a053a12aa5ef326ce329c12a6beac9f914d4801b82a997cb18e4f69` |
| `JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/RegularWitnessRegion.lean` | `469ba9b6a0140abf1b2895bc3fa9159378190de37c22a7eb2cbb679700bd9aba` |
| `JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/RegularWitnessClass.lean` | `ea666fdaa3ee5e37f118dbbcc82e4d563fe502e4fedf4c302a276b5ebdbe11f2` |
| `JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/RegularWitnessReadback.lean` | `b33764cad59b44e1c1b505ea15cb4257fed7625490d2b6f32445120e3cea8c21` |
| `JainFirst/Unconditional/ContinuationNativeClassLocalConstancy/RegularWitnessMoving.lean` | `d843d4e38202734dc2772924972568bc5ecb5770c9ef3b84238ace41394bf0a4` |
| `JainFirst/Unconditional/ContinuationClassLocalConstancy/Topology.lean` | `d7ffb30303cb86f6a3d23032cf5d06279f88de49b428d63ea45e6ee7c54276ce` |
| `JainFirst/Unconditional/ContinuationClassLocalConstancy/Main.lean` | `39ada836de54d8469c543ff7af668e629c22298814a809424bfc704fc2483e71` |
| `JainFirst/Unconditional/ContinuationClassLocalConstancy/Consumer.lean` | `50bb5ac4ccb4570918a81152b3410f99643ab5996b754db99f3db44e218652e2` |

## Independent audit-source review

The audit source directly imports all nine implementation origins both publicly and with `import all`, then enumerates declarations by the environment's actual module origin. It checks every originating declaration, including private and generated declarations, with recursive `collectAxioms`; the only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. Its required public inventory is exactly 23 heads: 19 theorems and four definitions. For each required head it checks actual origin, exported visibility, declaration kind and closure of the elaborated type, and emits both complete printed types and raw expression trees. Module and total summaries are emitted for independent recomputation from the individual rows. These checks are substantive source properties of the audit; no successful compiler execution or particular resulting declaration count is inferred from reading them.

Audit-source SHA-256: `aa1d90fb7f0d00b62c4dc35ceed3cc75714e54fe28a00265ab93a61427afeb10`.

## Hosted compiler feedback and reviewed repair

Hosted run `48210042921`, source `9e874c92bfd40f0614241dcffc3ab97f6e5df4b6`, failed during the incremental build of `Topology.lean`. It reported an unresolved `BraneData` name, the class-definition reducibility warning for `nativeTopology`, and three proof-local `letI` style warnings. The compiler's accompanying `declaration uses sorry` message belongs to failed elaboration recovery; it is not an accepted proof or an admitted source declaration. No fresh owned-root receipts or successful exhaustive audit were produced by this run, and it supplies no theorem acceptance.

The independently reviewed repair opens the original `NativeInterface.V2` namespace containing `BraneData`, marks the same `nativeTopology` definition `@[instance_reducible]`, and changes only the three proof-local `letI` declarations to `let _`. Every public statement, original predicate, map, parameter, class and hypothesis remains unchanged, including the two statement-level topology `letI` bindings. No warning gate is disabled. The updated Topology fingerprint above binds this repair; all other reviewed implementation and audit sources are unchanged. Fresh compilation and artifact acceptance for the repaired source remain pending.


## Subsequent comparison-binder repair

The later compiler-feedback repair in `Main.lean` renames the comparison binder `K` to `comparison`. An independent comparison of the original Main source and the source at `52e62d976bb9dafdf5b386d2dfc2e9340a3254d7` found exactly 29 complete-identifier replacements and no other changes. All nine cases retain the same selected families, parameters, original native fibres, complete chords and installed class readbacks. This is a binder-name repair with no changed mathematical statement, hypothesis, selection or proof route. The updated Main fingerprint above binds that source. Run `48215450485` is checking the repaired source; fresh compilation, exhaustive audit and independent artifact acceptance remain pending. This addendum grants no theorem acceptance.


## Subsequent original-notation repair

The next hosted check compiled the renamed `Main.lean` and then failed in `Consumer.lean` while prechecking two local notations. An independent full-file comparison of the Consumer source at `52e62d976bb9dafdf5b386d2dfc2e9340a3254d7` with `bb7e1908c59e4f2811c1cc10d2462397dcc55cd0` confirms exactly two replacements: `Target` now names the original `JainFirst.Pairwise.NativeCylindricalBroken.Characters.CylindricalTarget` explicitly, and `High` applies the original `JainFirst.NativeInterface.V2.BraneData.support` projection to the same original `JainFirst.Pairwise.CylindricalGraphBraneAttachment.upperBrane edge hR s`. Every other byte is unchanged. The actual target, upper brane, boundary support, moving feature space, index-one predicate, complete chords and proof bodies are preserved. No notation check or warning gate is disabled, and no mathematical hypothesis is changed. The Consumer fingerprint above binds this repair. Successful incremental compilation of Main alone does not supply the still-pending fresh ten-root checks, exhaustive audit, or independent artifact acceptance.


## Subsequent explicit-elaboration repair

The next Consumer check reported an unresolved type for the moving theorem's statement-level `letI` and insufficient expected-type information for its final angle-bracket proof. The independently reviewed repair supplies `TopologicalSpace` of the identical original `ContinuationStrip` carrier and explicitly passes the original model `I` and target to `nativeTopology`. It preserves the whole index-one statement, including the original represented derivative and branes. The full-readback theorem keeps its statement verbatim and now proves it with the existing `retainedK_coefficientView_map`, explicitly named `And.intro` constructors, the coefficient view's own full input/output endpoint projections, and `congrArg` applied to the same original continuation-density function. An exact source comparison verifies that only this topology annotation and proof term change; no hypothesis, native carrier, parameter, class, map, endpoint, density or mathematical result is replaced. The Consumer fingerprint above binds reviewed candidate Git blob `638ffa6b52347bcc1a590f1b75d0ab9e3595873c`. Fresh successful checks and independent artifact acceptance remain required; this source review does not grant them.

## Subsequent notation and section-dependency repair

Hosted run `48219336180` checked source `6e324eaf00b1d5967168fb0cb80a59e8bad568a5` and again failed in Consumer elaboration. The official job log reports the local notation `I` colliding with the named argument key in `nativeTopology (I := I)`, followed by an unresolved `hMap` type. Its failed proof context already contains elaboration-recovery placeholders in the comparison family's upper brane and buffered window; these are diagnostic recovery terms, not accepted source admissions. The independently reviewed candidate Git blob `f13e9b08c059080cb008d6d8632e643c1731b7cd` makes exactly two kinds of change: it renames the local model alias to `MovingModel`, and it spells out the existing product-structure compatibility, original manuscript upper brane and compatibility proof, and `bufferedWindow W` in the section variable's comparison-family type. These are precisely the original alias expansions. An exact whole-file comparison confirms no other change, including no change to either theorem's mathematical proposition or proof body. The same retained family, window, original datum, parameter, derivative-index predicate, full ends and coefficient readback remain required. The Consumer fingerprint above binds this candidate. The failed run supplies no fresh theorem acceptance; successful ten-root checks, exhaustive audit and independent artifact acceptance remain pending.

## Full audit types without generated indentation

A source-only audit-rendering repair removes generated indentation from both the full `Meta.ppExpr info.type` output and the complete `repr info.type` expression tree. It adds one private structural traversal of `Std.Format`: every text fragment, append order, line, alignment flag, group behavior and tag is retained; only `nest` wrappers are removed. The Lean v4.36.0 primary sources at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` establish that `reprStr` is precisely `reprPrec` at precedence zero followed by `pretty`, that `nest` changes the indentation level, and that derived Expr representations retain all constructor/argument text. This follows the independently inspected formatting-only peer change `64249185c6924e54ab153103e1688ec4a5a0ea0d` and applies the same layout treatment to both of this audit's complete type renderings.

An exact source comparison confirms that all other audit bytes are unchanged: all nine implementation origins, all 23 public heads, declaration kinds/visibility/actual origins, full level parameters, expression fingerprints, closed-type checks, recursive axiom collection, Std3 restrictions and complete independently countable rows remain present. No implementation theorem, mathematical predicate, public inventory, source scope or size/complexity gate changes. The unchanged independent checker `505d8398be3224bc313e3ab52151820597aaf468e02953da233467f7f9c96e50` discards generated whitespace while parsing complete raw expressions, so this rendering repair preserves that parser's substantive input. Printed/raw type hashes are measured from the new complete output, rather than asserted byte-identical to the earlier layout. The updated audit-source fingerprint above binds the repair. The exact primary-source hashes and comparison checks are documented in the separate audit-format source review. Its actual output size and successful fresh compilation remain unmeasured for this candidate; every existing artifact/compiler/audit acceptance gate remains required.

## Review conclusion

The exact-source implementation satisfies the original class-local-constancy action without changing its statement or original selected-data assumptions. It proves equality in the original integral class, has the correct native topology, covers all nine required comparison constructors, retains every chosen member and full chord, and supplies the index-one restriction and a one-call original-selector consumer. No mathematical or manuscript mismatch was found in this contribution. The stronger entire-fibre statement does not consume any open compactification, root repair, index-comparison, or relative-homotopy-family hypothesis.

The proof core was already tracked in the repository and is reused unchanged. The new contribution is its full original-paper attachment and exact topological/index-fibre consumers together with fresh scoped verification; authorship of the existing homotopy core is not reassigned.
