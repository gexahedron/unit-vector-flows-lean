# Stationary attaching-node normalization: scope and validation status

## Status

The two owned Lean roots are ready for a fresh compiler run. They have **not
been compiled or accepted by the exhaustive audit** in this worktree. No
tracker status, dependency pin, common checker, or admission rule is changed.

The branch is based on `14389c1bebb71335e2ad8bbecb51409c475c9fc8`.
The contribution manifest is
`ci/lean/contributions/native-stationary-node-308c.json`, with the action
identifier `local-diagonal--stationary-node-normalization`. That identifier
belongs to the proposed reduction; this contribution does not create another
Open action.

## Exact contract

`JainFirst.Pairwise.NativeStationaryDiscNodeNormalization` has nine public
theorems. They cover the following existing native objects.

- The actual compact-square preglue at a real attaching node is exactly the
  preglue at node zero after longitudinal translation. Both sides use the
  same attached disc, its marked point, boundary label, and insertion scale.
  Pointwise closeness transfers with the same radius.
- A translated genuine nonstationary strip represents the same point of the
  native strip quotient. Translation preserves the original labelled polygon
  class and the native coefficient, including the original trine--equator
  carrier through the existing `nativeLabelStrip` conversion.
- The actual stationary-strip-plus-disc `Face` carrier represents the same
  rooted building after moving the root flag to length zero. The proof uses
  the same normalized marked disc on both sides, the identity disc
  automorphism, and the existing generating reparametrization whose vertex
  permutation is `Equiv.refl`. The labelled disc component itself is equal
  before and after the change.

This contract does not extract an arbitrary rooted building into the face
carrier. It uses no arbitrary rerooting. It asserts no gluing theorem,
uniform right inverse, weighted Sobolev norm invariance, or norm equivalence.

The audit root checks the nine named heads, their theorem kind, public export
and original owner, then scans **all** declarations owned by the implementation
module, including its private coordinate calculation and generated declarations.
The recursive axiom allowance is exactly `propext`, `Classical.choice`, and
`Quot.sound`.

| Required public theorem | Original geometric contract retained |
|---|---|
| `stationaryPreglue_translate_to_node_zero` | Equality of the actual compact-square preglues, with the same `AttachedDisc` and scale. |
| `stationaryPreglue_closeness_to_node_zero` | The translated actual strip has the same pointwise closeness bound to the normalized preglue. |
| `translatedStrip_same_point` | The same point of the native quotient of genuine nonstationary strips. |
| `translatedStrip_same_class` | The original integral labelled polygon class, for any pair of ends. |
| `nativeStrip_node_normalization_weight` | The original coefficient on the native-label strip carrier. |
| `trineStrip_node_normalization_weight` | The original coefficient on the trine--equator carrier through its existing native-label conversion. |
| `stationaryFace_normalizeNode_reparametrizes` | One root-preserving generating reparametrization of the actual marked face building, using the same representative. |
| `stationaryFace_normalizeNode_same_building` | Equality in the existing rooted `FullBuilding` quotient. |
| `stationaryFace_normalizeNode_same_disc_component` | Literal equality of the labelled attached disc component. |

## Minimal scope and source reuse

The elementary coordinate calculation is a specialization of
`Unconditional/DiscClassSurgery/Uniform.lean::compactifiedMap_lengthShift` to
node zero. Its proof is reproduced locally with source attribution because
importing the whole `Uniform` application also imports unrelated ordinary
stage surgery. This is existing mathematics with a smaller import scope.

An optional retained-critical-configuration wrapper is omitted from the
active roots. It is an application of this universal covariance theorem to
`trineAttachedDisc C`, together with the existing facts about that disc, mark,
and class. Adding it as another public wrapper would increase the dependency
cone without changing the normalization contract. The expanded source and
audit are preserved in the main research worktree under
`docs/research/v2-simplification-308c/source-proposals/`.

The actual `DiscFaceBuildings.Face` import is retained. Replacing it with the
lower-level independence file would remove just one inherited module and
would require rebuilding the actual marked carrier in the consumer.

## Dependency inspection and checks performed

The final source import closure contains **1,519 project modules**, comprising
the two fresh roots and **1,517 inherited modules**. Of the inherited modules,
**54 are absent from the currently qualified cohort index**. The exact names,
source hashes of both owned roots, and the inspection status are recorded in
`source-cone-status.json`. This file is a source-cone inventory, not a compiler
receipt or dependency qualification.

The previous expanded version had 211 inherited modules missing from that
index. The final scope reduces that shortfall to 54 while retaining all
essential quotient, class, coefficient, and actual marked-carrier statements.
These are cache availability counts, not counts of new mathematical tasks.

The preparation helper's previous attempt stopped at its explicit
`uncached inherited modules` check before creating a qualified build namespace
or invoking Lean. After the final import reduction, a direct source-cone
inspection confirmed the remaining 54-module shortfall. No qualification
receipt or successful compiler run is claimed for either owned root.

Static review checked the exact existing covariance, native translation and
root-preserving building producers. The implementation contains no `sorry`,
`admit`, or new axiom declaration. Whitespace validation passed. These checks
do not replace Lean elaboration or the exhaustive audit.

## Intended compiler procedure

`scoped_check.py` is the two-root dependency-qualification helper specialized
only to these roots, this manifest, and an isolated state directory. It
preserves the pinned compiler, package revisions, original source and import
hashes, original successful dependency receipts and logs, and all six output
companions. Once the inherited dependencies are available, preparation must
succeed before `--check-run` is used.

Fresh elaboration is delegated to the unchanged `tools/lean/ci.py` and its
admission gate, with `warningAsError=true` for the two owned roots. Historical
dependency warning settings are recorded without being rewritten. The root
agent coordinates admission and hosted CI. A successful implementation build
alone is insufficient: the exhaustive audit and original-contract review must
also pass before the proposed node-normalization action can be counted as
already supplied native transport.
