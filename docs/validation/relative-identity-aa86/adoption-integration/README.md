# Prepared identity-chart adoption

Status: **source candidate; no compiler acceptance**. This directory stages the next integration outside the active source checkout. The nineteen-root build pinned to `193c60d08219743fc2ba860c5f354a3ea880b15f` is unaffected.

## Exact bases and scope

The identity base is [193c60d0](https://github.com/gexahedron/unit-vector-flows-lean/commit/193c60d08219743fc2ba860c5f354a3ea880b15f). The moving-section base is merged [PR173, d053b6bc](https://github.com/gexahedron/unit-vector-flows-lean/commit/d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231). The mathematical source is the independently reviewed [61256cf4 adoption candidate](https://github.com/gexahedron/unit-vector-flows-lean/blob/61256cf4c587cfba05628fc5ee1ff358a7de44ae/docs/validation/relative-identity-aa86/adoption-173/adoption-candidate.patch).

The complete `integration-candidate.patch` contains three added implementation modules, two modified moving-section implementation modules, the expanded identity audit, its contribution manifest, its public inventory, and the lane-specific evidence verifier's count adjustment. It applies to the combined bases; it has not been applied to an active checkout.

The three new module paths are:

- `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry`
- `JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceAdoption`
- `JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption`

These semantic names are unoccupied at both source bases. The new declarations use the semantic `Adoption` namespace and names without a PR-number suffix. All pre-existing peer exports keep their names and exact theorem types. Relative to the reviewed handoff, preparation consistently renames the new module paths/imports and new declaration identifiers, makes the new module introductions describe their mathematics, and qualifies two new modules' `JainFirst.Pairwise` opens using the same namespace disambiguation already required by the identity build. The mathematics and proof terms are unchanged modulo those identifier replacements. Both pre-existing peer theorem statement strings remain byte-identical.

## What the active selection will do

`movingRelative_nativeContinuationSection_at_reference` constructs the entire native joint section on a supplied reference. It retains all nine native property blocks. The original generic existential producer keeps its exact theorem type and calls this supplied-reference construction.

At each native centre, `select_retainedStageSection` chooses an actual package retaining the reference, joint section, state derivative and parameter derivative. At zero neck it extracts the original regular cylindrical certificate once, constructs its finite readout once, and supplies exactly that canonical restricted tube to the joint-section producer. The actual state's derivative is identified with the original certified linearization at the same weight. At nonzero neck the existing generic producer is used.

The modified active selected-attachment module exposes:

- `retainedMovingSection_at_regularMember`
- `retainedMovingSection_at_regularMember_native`
- `retainedMovingSection_at_regularMember_identity_regular`

Thus the identity conclusion belongs to the same explicitly selected local section whose native properties are exported. The old `exists_retainedMovingRelative_nativeContinuationSection` theorem keeps its exact type and remains available as a wrapper.

## Audit and manifest delta

| Inventory | Existing identity build | Retained peer declarations | New declarations | Prepared total |
|---|---:|---:|---:|---:|
| Implementation origins | 19 | 2 modified origins | 3 added origins | 24 |
| Required public heads | 105 | 3 | 24 | 132 |
| Expanded definition bodies | 23 | 1 | 5 | 29 |

The final public kinds are 97 theorems, 29 definitions, 3 structures and 3 constructors. The audit still enumerates every actual-origin declaration, including private/generated declarations, and retains the existing recursive standard-three axiom policy and complete type/body rendering.

`integration-plan.json` records every exact source hash, the 24 new public heads, the three retained peer heads, all five new expanded definitions, the retained peer predicate body, and the static import graph.

The lane-specific `verify_identity_evidence.py` has hardcoded reviewed inventory counts. The prepared patch updates only those counts and their diagnostic text. The common `ci.py`, `local_ci.py`, `lean_gate.py`, existing source lexer and evidence checks are unchanged.

## Static checks completed

- Both original peer theorem statement strings are byte-identical.
- The complete original `RetainedMovingNativeSectionAt` predicate, including all nine properties, is byte-identical.
- The public source scanner reconciles all 132 heads with the proposed inventory.
- The 33-module graph consisting of the nineteen identity roots, eleven peer roots and three new roots is acyclic. In particular, `SelectedIdentityAdoption` imports `MovingAttachment` and `MovingReferenceSelected`, and does not import `MovingSelectedAttachment`.
- `git apply --check` passes against the exact staged baseline files.
- No Lean/Lake process was run, and no active source or manifest was written.

## Integration sequence

1. Obtain and address the current nineteen-root build feedback.
2. Bring the reviewed identity changes and merged moving-section sources together.
3. Refresh this candidate's base inventory after any compiler fixes; retain the actual source hashes.
4. Apply the implementation/audit/manifest/verifier candidate together, then run the same fresh strict-root and exhaustive audit gates on all 24 implementation roots plus the audit.
5. Independently review fully elaborated types, expanded bodies, actual-origin output, source/input stability and evidence.
6. Bind the parameter-sections local witness to the exported selected packet. Keep the original five identity-face prerequisites unchanged.

No additional global atlas premise is proposed. The exact node wording asks for the actual local joint section at each native centre. The remaining native zero correspondence and relative boundary chart work belongs to the original open parameter-sections prerequisite. See `local-section-contract-review.md` for the precise contract analysis. The identity-face action remains Open until validation and original-contract acceptance.

`prepare_candidate.py` regenerates the audit, inventories, count-only verifier changes, patch and plan from the fixed staged bases. It does not modify an active checkout or invoke a compiler.
