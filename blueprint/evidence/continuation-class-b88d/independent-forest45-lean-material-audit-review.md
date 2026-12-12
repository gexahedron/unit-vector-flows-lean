# Independent review: forest/collar Lean audit, material bodies, and generated state

## Result and scope

PASS as a source-level review of the exact controls below. This does not assert that the 45 implementation modules or this new audit have compiled, and it does not close the compact-and-moving class-conservation action. A successful standard fresh build, lossless audit output, and review of the actual elaborated contracts remain required.

Reviewed controls:

- Lean audit: `084b21b43e2e46aa9eec42567d56bfadff6f9bb2`.
- Contribution manifest: `df650237198426628ff024a67cd03addde8faf7f`.
- Material selectors: `2dcc2aa0891d211c0267ad0da0c8a17501086948`.
- Exact source inventory: `1b3c823c7880fc7a0761a2cf158bfcc2174a356e`.
- Complementary JS validator review: `ddea6e7f722eb976ef03b4403b78071a2b296f3c`, covering validator `ac3fa93cb04e3e3724d444fff2bf26ce7880b50c`. I did not duplicate that validator mutation test.

I independently read the complete Lean audit, mechanically parsed all its arrays and imports, and compared them with the source-derived 45-module inventory and material JSON. All three fetched control contents reproduce their declared Git blob identities.

## Exact inventory and imports

The audit has exactly 45 distinct actual implementation owners, 45 direct public imports, and 45 direct import-all entries. All three ordered lists equal the inventory's 45 source modules. The manifest has those same 45 implementation roots and exactly one additional audit root, `JainFirst.Unconditional.ContinuationLevelClass.ConservationForestB88dAudit`.

The required public list equals the complete source inventory, including namespaces outside ContinuationLevelClass: 138 distinct explicit declarations, consisting of 118 theorems, 19 definitions, and the one CoefficientForestCutState inductive head. Owner/name/kind triples agree exactly. The audit rejects missing or private required public heads, wrong actual origins, incorrect declaration kinds, open elaborated types, duplicate names/owners, missing direct public imports, and missing direct import-all access.

The 19 public definition selectors equal all and only the required public definitions. The separate generated-member list has 20 entries: all 19 state projections in source field order, followed by its constructor. These are additional to the 138 explicit declarations.

## Material bodies

The audit requires 34 complete bodies: the 19 public definitions, all 10 named private definitions identified in the source inventory, and all five material anonymous instances. The private source names and their owners match the exact declarations in SignedSquareEndCorrection, MovingCoefficientLabelHomotopy, CoefficientCollarClassTransport, FrozenGraphClassTransport, and OriginalMatchedLevelClocks.

Private definitions are resolved by the pair (logical private source name, recorded module origin), using Lean.privateToUserName and getModuleIdxFor?. The audit requires exactly one match and then requires that the match is private. It never guesses a compiler-generated private prefix and never uses a namespace prefix as evidence of origin. The pinned PrivateName.lean confirms that privateToUserName strips the actual private prefix while preserving the logical source name.

Anonymous material instances are resolved among actual-origin definitions by stripping the full forall telescope from their elaborated types and checking the resulting class head. The exact selectors are ContractibleSpace in SignedSquareEndCorrection, plus ChartedSpace and IsManifold in each of OriginalCoefficientFiniteForestExcision and OriginalCylindricalForestClassConservation. The audit requires exactly one match for each selector. The contraction instance must be private. For the four source-local atlas/manifold instances, must_be_private=false intentionally imposes no privacy polarity; the actual privacy flag is still recorded and checked against the exhaustive declaration row by the complementary validator. This avoids inventing the compiler's chosen visibility for a local instance.

Every selected material body must be a definition with no metavariables, free variables, or loose bound variables. Bodies are rendered with deep terms, proof terms, binder types, and a large finite printing budget. Remaining omission marker `⋯` is rejected. Actual declaration name, owner, privacy, full rendered body, type fingerprint, and body fingerprint are emitted. Duplicate selected bodies and incomplete total coverage fail the audit. Full elaborated types and recursive axiom dependencies for these same declarations are also emitted by the exhaustive actual-origin pass.

The generated projection bodies are not accepted as opaque handwritten substitutes: the audit separately verifies the registered projection metadata and exact source constructor/field index. The material bodies of initial/refine explicitly constructing the state are included among the 19 public bodies.

## State structure and generated declarations

I compared the projection list with the literal CoefficientForestCutState declaration: clock_strict, processed_closed, square, lower_mem, upper_mem, radius, radius_nonneg, radius_grows, physical_small, parent_small, incomparable_small, error, error_nonneg, error_zero, caps, exterior, disjoint, ends, and class_eq. The order and count are exact.

Each generated head must exist in both full and exported environments, be non-private, have the exact recorded implementation owner, have the expected theorem/definition/constructor kind, and have a closed type. The constructor must be a real ctorInfo for the required state inductive with exactly 19 fields. Each projection must be registered in Lean's projection environment extension with that exact constructor and its exact zero-based field index. This prevents matching a similarly named unrelated declaration or silently omitting/reordering a state condition. The pinned Lean constructor API defines numFields as arity minus parameters, so this check counts the 19 declared fields, not the section parameters.

The state inductive itself is a required public declaration. All generated recursors, matchers, auxiliary proofs, and private declarations originating in the state module are additionally included by the exhaustive pass, even when they are not individually listed in generatedRequired.

## Actual origins, recursive axioms, and printable closed types

The exhaustive pass folds every constant in the full environment and selects it by getModuleIdxFor? and the environment's actual moduleNames table. Selection is not based on a theorem-name prefix. This includes private/generated declarations and declarations whose mathematical namespace differs from the implementation module.

For every selected constant, collectAxioms is called recursively and every axiom outside propext, Classical.choice, and Quot.sound is rejected. In the pinned Lean source, collectAxioms explicitly uses the private environment and checked kernel data, traverses both types and values, and reuses imported axiom summaries where available. Thus private imports and generated declaration names do not bypass the recursive check; sorryAx cannot pass.

Every actual-origin type is checked for metavariables/free variables/loose bound variables, rendered with the same complete-print settings, and rejected if an omission marker remains. AXIOMS rows bind name, actual owner, kind, privacy, exported status, required-public status, full type, fingerprint, and recursive axioms. Per-owner and total records account for every selected declaration. I mechanically verified that the entire actual-origin/Std3 tail, starting with the allowed-axiom array, is byte-identical to the reviewed root-stage audit `ae3adbec293f775aa6d77711c57a4cb06228fb5d` after only FOREST_B88D/ROOT_B88D marker normalization.

## Pinned API evidence

The following primary Lean 4.36.0 files were fetched and read directly:

- src/Lean/PrivateName.lean, blob `80f0d81c37f6b98fabf4196d1bfdbd13cbed70f6`: privateToUserName and isPrivateName.
- src/Lean/Environment.lean, blob `1dc15fcc135f8898ece3bf5e31cad04235268585`: actual const-to-module mapping and full/exported environment views.
- src/Lean/ProjFns.lean, blob `f47377a99582c086f62a221465970fc4d23b1274`: registered constructor and zero-based projection index.
- src/Lean/Declaration.lean, blob `ed4c6fd541dbb550e50b6f86c4f9ce4f3925c69e`: constructor inductive and field count.
- src/Lean/Util/CollectAxioms.lean, blob `e789f33849debe5cc1f1d9bc60aa3e54a56df0d9`: recursive traversal of checked types/values with private environment access.

## Small metadata qualification

The final source inventory retains one older explanatory sentence under known_generated_structure_members saying “135 explicit public declarations.” Its actual counts, complete declaration arrays, final Lean audit, manifest, and material JSON all correctly contain 138. This is a stale prose count only; it is not used by either executable audit or selector logic. This review binds the correct final total of 138 and does not request any source or gate weakening.

## Acceptance boundary

No source/audit/manifest correction is requested by this review. The controls are ready for a standard fresh forest45 build. Actual exported/private names, all 34 rendered material bodies, all 20 structural members, every actual-origin declaration, and the final original-map/collared propositions must still be checked from the executed fresh audit. The separately prepared root26 stage and its compiler repairs are dependencies, not evidence that this forest45 stage has already run. Moving-cylinder conservation alone also does not discharge the remaining required compact comparisons.
