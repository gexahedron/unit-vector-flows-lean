# Independent review of the exhaustive audit and contribution manifest

Static review passes. No audit or manifest defect requiring a code change was found.
This approves the audit mechanism and its declared scope. It does not assert that
the hosted build or audit execution has succeeded.

Reviewed objects:

- Audit: `56f77ef5ffa87c9e74e282c1da8bcc0b45456823`
- Contribution manifest: `f426212a72f0ea2b07ec5defb1f554c91deb8a87`
- Current PR source checkpoint: `05de7c511b2d90050ab8396ccf11dee4f152f2ff`
- Action: `continuation-maps--level-class-conservation`
- Reviewer role: claims/original-contract audit subagent
- Review date: 2026-12-10

The reviewer independently fetched the current branch reference and PR #245 file
inventory. The PR contains exactly fourteen implementation Lean files in this
scope, plus `ConservationB88dAudit.lean`. Both reviewed blobs are the ones
recorded in the PR at this checkpoint.

## 1. Origin selection is exhaustive within the declared contribution

The audit selects declarations by their actual originating module:

```lean
fullEnv.constants.fold ...
fullEnv.getModuleIdxFor? name
fullEnv.header.moduleNames[idx.toNat]! == owner
```

This does not depend on a declaration's namespace. In particular, it correctly
includes the compact-reference theorem declared under
`JainFirst.Floer.SquareNeighborhoodRetracts` even though its implementation
module belongs to `JainFirst.Unconditional.ContinuationLevelClass`.

The full environment is obtained using `env.setExporting false`. Each
implementation owner must be present in the imported module table and must have
both a direct public import and a direct `import all`. Enumeration therefore
includes available private declarations and compiler-generated declarations
from each actual owner.

The audit rejects duplicate owners, empty owner inventories, duplicate counted
declarations, owners without required public heads, and direct imports in the
contribution's module family that are absent from its owner inventory.

The prefix check on direct imports is an additional inventory guard; it is not
the declaration-selection mechanism.

## 2. All fourteen implementation paths and twenty-six public heads are covered

The reviewer cross-checked the manifest roots, the audit owner array, the
required-head array, the actual implementation sources, and the current PR file
inventory.

Every module below is under
`JainFirst/Unconditional/ContinuationLevelClass/`.

| Implementation module | Required public heads |
| --- | ---: |
| CompactReferenceSquareHomotopy | 2 |
| EmbeddedBoundaryNodeContraction | 1 |
| BoundaryDiscContinuousExcision | 2 |
| BoundaryDiscUpperExcision | 1 |
| ConfinedBubbleFreeMatchedClass | 2 |
| MovingCoefficientRetracts | 6 |
| MovingBubbleFreeClassReadout | 1 |
| ActualParentReadbackAfterApproximatePatches | 2 |
| NativeBoundaryDiscLeaf | 2 |
| ActualForestSlowRadiusDiagonal | 3 |
| InteriorLeafHomotopy | 1 |
| InteriorLeafActualSurgery | 1 |
| InteriorFixedSphericalLeaf | 1 |
| InteriorActualForestSphericalLeaf | 1 |
| Total | 26 |

The twenty-six heads consist of twenty-five theorems and one definition. There
are no duplicate required names or omitted public source declarations in the
reviewed implementation scope. The inline declaration
`@[simp] theorem coefficientLowerEmbedding_apply` is present and correctly
included.

For every required head, the audit verifies actual ownership, public
availability, a nonprivate name, and the expected declaration kind. It cannot
satisfy a required theorem entry merely by finding a same-named definition or
axiom.

The manifest names exactly the same fourteen implementation roots and adds
`ConservationB88dAudit` as its sole audit root.

## 3. Private and generated declarations receive recursive axiom checks

For every actual-origin declaration, the audit calls `collectAxioms name`
and rejects every axiom outside:

```lean
#[`propext, `Classical.choice, `Quot.sound]
```

This check is not restricted to the required public heads. Private helpers,
generated declarations, and other declarations attributed to an implementation
owner receive the same recursive check and an individual output row.

The reviewer also checked the implementation of `collectAxioms` in the
repository's exact Lean toolchain, Lean v4.36.0. That implementation internally
switches to the private environment. It uses the compiler's recursively
computed imported axiom metadata where available and otherwise traverses
declaration types and bodies in the checked kernel environment. Consequently,
calling it from the audit's current command environment does not omit private
dependencies merely because `fullEnv` is a separate local variable.

Primary source:
https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Util/CollectAxioms.lean

This remains subject to the normal executable-evidence requirement: the
imported artifacts and their metadata must be bound to the exact source,
toolchain, and admitted cache provenance.

## 4. Elaborated types are checked for closure and printed without budget omissions

Both required public heads and every enumerated actual-origin declaration are
checked for:

```lean
info.type.hasMVar
info.type.hasFVar
info.type.hasLooseBVars
```

Any such open elaborated type causes failure.

The audit prints every required public type and every actual-origin type with:

- Deep-term printing enabled.
- Proof-term printing enabled.
- Function binder types and let-variable types enabled.
- A large explicit pretty-printer step budget.
- A large formatting width.
- An explicit rejection of any remaining `⋯` character.

The reviewer checked the exact Lean v4.36.0 pretty-printer options and omission
implementation. Depth, proof, and exhausted-step omissions use this marker,
so the final rejection makes those omissions fail the audit instead of
silently appearing in an accepted record.

Primary sources:

- https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/PrettyPrinter/Delaborator/Options.lean
- https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/PrettyPrinter/Delaborator/Basic.lean

The records deliberately retain ordinary readable Lean notation and
inferred-argument presentation. They are full guarded pretty-printer views of
the checked expressions, rather than a serialization of every expression
constructor. The checks for closure operate on the complete in-memory
expressions; the recorded fingerprints also refer to those expressions.

## 5. The public contract definition has its body audited

The implementation scope has exactly one public definition:

```lean
JainFirst.Unconditional.ContinuationLevelClass.coefficientLowerEmbedding
```

It is required to have declaration kind `definition`, and it is explicitly
included in `contractDefinitions`. The audit checks its body for
metavariables, free variables, and loose bound variables, then prints the body
with the same guarded pretty-printer settings and records a body fingerprint.

There is no omitted public definition or public structure in these fourteen
sources needing another contract-body entry. The remaining twenty-five
required heads are theorems.

Private and generated implementation bodies are covered by recursive axiom
collection; the audit does not claim to print every private proof or generated
function body.

## 6. The current namespace repairs preserve the reviewed contracts

The reviewer fetched the three current implementation blobs and compared them
against the previously reviewed exact source text.

| File | Current blob | Difference |
| --- | --- | --- |
| BoundaryDiscContinuousExcision.lean | 6f12a1eab1a3edac3d00b7fff18462e1b365062c | Only `Floer.StripCompactness` to `StripCompactness` |
| BoundaryDiscUpperExcision.lean | 182541951c0823265d20a1cc5e775349c410c969 | Only the same namespace repair |
| NativeBoundaryDiscLeaf.lean | 4b7f1ec2c1421a27db923e80e64575c463f8225c | Only the same namespace repair |

There are no accompanying changes to theorem assumptions, conclusions, or
proof bodies in these comparisons. The namespace repair agrees with the actual
declaration namespace `JainFirst.StripCompactness`.

## 7. What final executable acceptance still requires

The source mechanism is suitable for the intended acceptance check. Final
evidence must still establish:

1. Successful execution against the accepted final source checkpoint.
2. Successful checking of all fourteen implementation roots and the audit root.
3. Complete audit output containing all twenty-six public records, the
   coefficient-embedding contract-body record, fourteen origin summaries,
   and the final total.
4. Agreement between the per-origin counts, declaration records, and final
   totals, with no error or omitted output.
5. Exact binding of the evidence to the implementation files, audit file,
   manifest, toolchain, and build provenance.

The existing source reviews remain mathematical contract reviews. This
additional review approves the exhaustive audit's design and inventory.
Neither review changes the full action's Open status: whole-neighborhood
attachment control and finite recursive class accounting remain unfinished.

No implementation files, audit code, contribution manifest, or branch
references were changed during this review. This review document was
subsequently preserved as a Git blob at the parent agent's request.
