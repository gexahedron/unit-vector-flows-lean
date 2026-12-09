# Audit correction: kernel kinds of named proposition instances

## Cause and scope

The scoped hosted run [48353446060](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48353446060), job `148480024183`, stopped while building `AuditD032` at its required-head check for `baseLocalFullnessManifold`. The audit had classified three source declarations written as `local instance` as kernel definitions. Their types are propositions, so Lean stores them as theorem declarations. This is an error in the audit's declaration-kind inventory; the mathematical implementation sources are unchanged.

The pinned compiler is `leanprover/lean4:v4.36.0`. Its `src/lean/Lean/Elab/PreDefinition/Basic.lean` explicitly handles `DefKind.instance` by choosing `mkThmDecl` when `Meta.isProp preDef.type` is true, and `mkDefDecl` otherwise. The locally read compiler-source file has SHA256 `44501571eeb51e3104469864f568f7fad02f66a5fea9e1ae94b9500fc249cb74`; the corresponding upstream source is [PreDefinition/Basic.lean at v4.36.0](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Elab/PreDefinition/Basic.lean).

The affected exported names are exactly:

| Source declaration | Source type | Required kernel kind |
|---|---|---|
| `bo4BridgeFour` | `Fact ((1 : ℝ≥0∞) ≤ 4)` | theorem |
| `baseLocalFullnessExponent` | `Fact ((1 : ℝ≥0∞) ≤ 4)` | theorem |
| `baseLocalFullnessManifold` | `IsManifold (sphereProductModel D) ∞ Pt` | theorem |

All three remain explicit required public heads and explicit expanded-body members. Their source syntax remains recorded as `local instance` in the inventory.

## Preserved audit obligations

The corrected audit still requires the same 18 actual implementation origins and the same 48 public names, with their original owners and complete exported types. Their exact kernel-kind census is now 31 theorems, 15 definitions, one inductive declaration and one constructor. The code enforces those counts explicitly.

The complete 18-member body list is unchanged. Its name is now `contractBodies`, comprising all 15 definition bodies and the three named instance proof bodies. The renderer accepts `thmInfo.value` only for those exact three names. Every other expanded member must be a `defnInfo`; conversely, none of those three may silently become a definition. All bodies and types must remain closed, and the complete rendering checks still reject the pretty printer's omission marker.

The audit's total row now reports `expanded_contract_bodies = 18`, `expanded_definition_bodies = 15` and `expanded_instance_proof_bodies = 3`. Each contract row also reports its actual kernel kind and whether its body is a definition or an instance proof. No owned result parser depended on the old misclassified count.

Actual-origin/publicity checks and the exhaustive scan of private and generated declarations are retained. The recursive axiom allowance remains exactly `propext`, `Classical.choice` and `Quot.sound`.

## Source verification and acceptance boundary

A bounded source/inventory comparison against published checkpoint `0c892da4af8261fda356206fa5a5e40a8273ff11` confirmed that all public names, their owners and source locations, all body members and their order, all origin entries and all 18 implementation source hashes are unchanged. Only the three instance kernel kinds change within required-head records. The origin-validation and recursive-axiom scanning code was compared byte for byte and is unchanged. JSON parsing and the explicit 48-head / 18-body partition checks passed.

| File | SHA256 |
|---|---|
| Previous `AuditD032.lean` | `b3a8bd7c57d7874b874b49755152d40586a05e640ce5fc8738c01ea27a9a7733` |
| Corrected `AuditD032.lean` | `38b7b4db406f3338ebd52d1f125eeb5c645f7f5f427445cc71aa8c0a73d6aa2e` |
| Corrected `audit-inventory-d032.json` | `84ceff583cf0289be1aeab2c8f48f43c994c3cc55107fba0ecc3d0418f62c243` |

This document records the source correction and its preservation checks. The corrected audit has not yet been accepted through a successful fresh compiler run. The failed hosted run remains failed evidence, and no action status, paper statement, prerequisite, original mathematical witness or implementation theorem is changed by this correction.
