# Additive output-root alignment proposal

This is an uncommitted prototype for review. It changes no old definition,
blueprint status, layout or acceptance predicate. The old `FullConverges` and
all `DiscLimits.Rerooting` negative theorems remain untouched.

## Source convention

`Floer/GeometricCounts.lean:51` defines `D.endPaths` by `Fin.cases z.val ...`:
external end zero is the entire native output chord `z`. A main component
uses that same end ordering. `Floer/Polygon.lean:21,71,100` places the output
at the initial puncture and uses the negative half-strip/filter precisely
for index zero. A valid breaking consumes a parent's local input `i > 0`
and the child's local output `0` (`NativeInterface/V2/Boundary.lean:225`).
The intended ordered output-root convention puts the distinguished
unconsumed output on the root. This is not a consequence of the old
`Valid` predicate, which also permits the disc-root counterexample.

The manuscript `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex:707`
and `:784` writes `x → y` with `x` at negative infinity and `y` at positive
infinity. Thus the native output is the manuscript's negative end `x`, not
its arrow target `y`. Neither this numbering nor the root refers to strip
time `t=0,1`, the two boundary labels or the two endpoints of a chord.
The inspected manuscript passages fix the strip orientation; they do not
explicitly spell out a rooted stable-building convention. Root anchoring
is the proposed alignment with the existing ordered native polygon/tree
convention and still requires original-geometry review.

## Actual witness, not a static root test

`ExternalEndsAlong u b r external` is the complete original external-end
clause: injectivity, exact full chord paths, coverage of unconsumed ends,
and the actual source-puncture limits. `OutputAnchoredAlong` requires:

```
ConvergesAlong u b r ∧ ExternalEndsAlong u b r external ∧
external 0 = (root 0, local end 0)
```

The gauges `r` are shared by every original convergence clause and the
certified external assignment. Although old `ConvergesAlong` already
contains an existential external assignment, the additional assignment is
fully certified at those same gauges and can replace it. The original
map, smooth, equation, domain, node, breaking, side, energy and class
clauses all remain present unchanged.

`OutputAnchoredParametrizedConverges` binds these actual witnesses.
`OutputAnchoredFullConverges` descends existentially through the unchanged
root-preserving building quotient, retaining the original sequence.
Forgetting recovers old parametrized/full convergence. The anchored witness
also proves the actual source output-puncture limit in the original root
gauge, and hence `rootEnds B[0]? = some z.val`.

Quotient invariance under `EqvGen BuildingReparametrizes`, and under each
original rooted geometric reparametrization, follows from `Quotient.sound`.
The external assignment's anchor is preserved by root-preserving vertex
relabellings with unchanged local end indices.

This does **not** prove raw parametrized convergence transport to every
representative. In particular, the existing affine equation-clause
transport has a chain-rule issue at points mapped to infinity; it is not
silently solved by the quotient-level invariance theorem.

## Exact counterexample exclusion

The existing `rerootedFaceBuilding` has empty root ends. The anchored
relation cannot converge to that quotient point, for any sequence or
representative. At the same time `old_rerooted_limit_excluded` retains the
old theorem that every old canonical-face limit is also an old limit of
this distinct rerooting. `not_original_realization_of_face_limit` also proves that the additive
relation cannot satisfy the old two-way `ConvergenceRealization` contract
in the presence of that supplied canonical-face limit. The prototype
therefore preserves the historical negative result and excludes its incompatible external-output placement.
It does not prove that no other exhaustion obstruction exists.

## Required migration before full-proof use

1. Review the geometric output-root convention and the exact witness
   semantics. The prototype is not an accepted replacement definition.
2. Prove canonical forward compatibility, with the original witnesses:
   one-component interior producers, original broken-strip chains and the
   selected critical two-component disc building must provide their actual
   external assignment with end zero at root/end zero. The prototype does
   not yet establish those producer upgrades or nonvacuity.
3. Introduce reviewed anchored analogues of `ConvergenceRealization`,
   `StableExtractionAcceptance`, `BoundaryExhaustionAcceptance`, the
   `nativeConv` relation and `Compactification(Fibre)Acceptance`. The
   additive `OutputAnchoredConvergenceRealization` makes the new target
   explicit. It implies old convergence in the forward direction, not the
   old two-way realization predicate: rerooting prevents a general converse.
4. Reprove the actual GIVEN-limit classification/exhaustion for the
   anchored relation, preserving all components, full ends, maps, class,
   energy, disc marks and the single designated face assignment. Do not
   replace exhaustion by existence or `FaceRealization`.
5. Rebind the topology/collar equivalences and final proof consumers to
   the reviewed relation. Existing consequences of old convergence remain
   available through forgetting, but stronger extraction, convergence and
   full acceptance are not provided merely by this implication.

No existing negative theorem is deleted, and the root-preserving carrier,
its energy/class descent and old geometric equivalence are unchanged.

## Validation state

The sources are `OutputRootAlignment/Main.lean` and its exhaustive actual
origin audit. No contribution manifest claims an existing blueprint action
has been completed; this remains a proposal. Common-tool plans may name
both modules explicitly. The audit includes all public heads and every
actual-origin private/generated declaration, checking ownership, kind,
closed types and recursive Std3 axioms.

Before any dependency rebuild, the portable checkpoint run `48343661093`
was checked for `lean-checkpoint-1`; no such artifact was available. A
private COW copy of the preceding native diagnostic cache is prepared;
its inherited basis is unqualified. After the prioritized boundary-weight run released the single compiler
worker, both prototype roots passed strict native diagnostics with
`warningAsError=true`, `-j1` and `-M10000`. The final executed audit covers
one implementation origin, 24 declarations (one private, 23 exported),
and 21 required public heads (five definitions and 16 theorems), with only
`propext`, `Classical.choice` and `Quot.sound` recursively. These diagnostics
use an unqualified inherited native basis; authoritative Linux and artifact
acceptance have not run. Exact commands, source/output/log hashes and the
complete audit transcript are preserved under
`blueprint/evidence/output-root-alignment-20261209/native-diagnostic/`.
The compiler worker was released immediately after these two checks.
No large Linux build, commit, push or core migration was performed.
