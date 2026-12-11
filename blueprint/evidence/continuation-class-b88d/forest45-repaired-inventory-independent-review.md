# Independent rebind review: repaired forest45 source inventory

## Decision and exact objects

**The bounded repaired-inventory check passes.** The final source inventory is `8bfd87f16b7256f4111d8a2ec6cfa2accfa188fe`. Detailed independent verification is saved as `fbce7440fa9d97be4ac1c820215a92ae4788274f`.

This checks the exact proposed source binding and unchanged validation controls. It is **not** compiler acceptance. The separate root prerequisite stage remains unaccepted; its current source `3a9ecc5d2df18584af650a440220a8a4e95c0507` has a failed compiler step in run `48680033422`, with terminal diagnostics still being packaged at review time. No forest or root success is inferred from this inventory.

| Control | Exact blob |
| --- | --- |
| Final repaired forest source inventory | `8bfd87f16b7256f4111d8a2ec6cfa2accfa188fe` |
| Previous forest inventory | `1b3c823c7880fc7a0761a2cf158bfcc2174a356e` |
| Unchanged exhaustive Lean audit | `084b21b43e2e46aa9eec42567d56bfadff6f9bb2` |
| Unchanged manifest | `df650237198426628ff024a67cd03addde8faf7f` |
| Unchanged material-body/generated-member selectors | `2dcc2aa0891d211c0267ad0da0c8a17501086948` |
| Unchanged lossless raw validator | `ac3fa93cb04e3e3724d444fff2bf26ce7880b50c` |
| Separate repaired root inventory | `92d0891f79c23acf3844ae12460cfb0a7f82523e` |

## Complete implementation and declaration binding

I independently recomputed Git blob identities, SHA256 hashes and UTF-8 byte lengths from the complete contents of all 45 implementation sources. The nine changed sources were independently retrieved; the other 36 sources were rehashed from the previously fetched complete original blobs. All checks match the final inventory. Total source size is **493,803 UTF-8 bytes**.

I reparsed all source declarations, import modes and guarded axiom-print commands. The public set contains exactly **138 unique explicit declarations: 118 theorems, 19 definitions, and one structure**. The sources additionally contain 45 private theorems, ten private definitions, one private anonymous instance and four local anonymous instances. The nine repairs do not change public names or normalized ConstantInfo kinds, imports, or axiom-print commands.

The `coefficientStripLabelInclusion` repair is explicitly recorded as `def` to `abbrev`. Its compiled category remains `defnInfo`, so it remains a required public definition with a full material body. Its reducibility-hint change is not hidden as byte-identical source. Likewise the previously reviewed `OriginalCutDiagonalAllCharts` universe restriction to the actual universe-zero interface is bound by the new complete header rather than described as an unchanged general statement.

## Full headers and material source bodies

I independently extracted every public header using balanced delimiters and the outer theorem proof boundary. All **138 complete public source headers and their SHA256 values** match the inventory. In particular, the five formerly truncated target-let headers now contain their complete cut/class or clock conclusions:

- lower and upper continuous coefficient-node excision;
- lower and upper slow coefficient-node cuts;
- `exists_ready_parent_whole_domain_clock`.

Those five source files were not changed to make this metadata correction. The `NativeFrozenBubblePayload.coefficientLabels` type excerpt is now separated from its equation body, while the full equation declaration remains separately material-bound.

All **35 complete material source declarations** were independently matched and hashed: 19 public definitions, the one structure, ten named private definitions, and five anonymous/local instances. The executed audit is correctly required to print **34 definition/instance bodies**, with the structure handled by its full public type and structural member checks.

The state source is unchanged. Its 19 field names were independently read from the structure declaration and match the required projection order. The constructor plus these 19 projections remain the **20 mandatory generated state members**. The generated members are additional to the 138 explicit declarations, not a substitute for exhaustive enumeration of all auxiliaries.

## Unchanged audit and validator scope

I reparsed the actual arrays emitted in the Lean audit, rather than trusting comments. They contain exactly 45 owners and 138 name/owner/kind triples matching the inventory. Every owner has its exact direct public import and direct import-all. The manifest lists those 45 implementation roots plus the audit.

The actual material arrays match the separate selector JSON exactly: 19 public definitions, ten private source identities, five owner/class instance selectors, and twenty generated member name/owner/kind records. The explicit structure projection array matches the source field order.

The audit/manifest/material/validator blobs are unchanged from their independently reviewed versions. Consequently this rebind introduces no namespace-prefix-only shortcut, private-helper exemption, axiom relaxation, body omission, projection-index weakening, or parser gate change. Actual-origin enumeration, closed elaborated types, recursive Std3 checks, complete material bodies and the structural constructor/projection checks remain executable requirements.

The material-selector JSON retains its original inventory reference for the unchanged identities; the repaired inventory supplies the current exact source headers and bodies. Its names/selectors and the validator do not silently choose an older implementation body.

## Exact repository boundary and repaired prerequisites

I independently fetched all **66 distinct repository files** recorded in the boundary rebind at exact commit `3a9ecc5d2df18584af650a440220a8a4e95c0507`. Every returned Git SHA matches. These comprise the 60 direct repository boundary modules plus the six separately copied repaired root-stage prerequisites. I also independently derived the 60 direct boundary module names from the actual 45 implementation imports; the set matches the inventory exactly.

The six prerequisite replacements are:

| Module | Exact blob |
| --- | --- |
| OriginalRootLevelOuterAnnulus | `d5decdbbd9cfbb6d93fa4272dbdc16564256eee8` |
| OriginalRootPlaneProbeLimit | `0ee5a9f0af49cc4eadd9a76f7d89e29be47160de` |
| OriginalRootOrderedSources | `d505d09c5ed39f774986aad3a7a3cc5c4078501c` |
| OriginalRootInteriorJunction | `62fceb2e4ee37eb2409cb6852dbb2f9668dda444` |
| OriginalRootBoundaryProbeLimit | `4dd0ce4480e372dfcf3cbc2d230aa3d2f90ace26` |
| OriginalMixedRootProbeRegimes | `2e9597d83183f57935002474554a3389bdc346b2` |

The last prerequisite adds import-all visibility of the existing strip-rescaling definition module. It does not add a distinct direct boundary to the separately prepared root inventory.

The repository's `lake-manifest.json`, `lakefile.toml`, and `lean-toolchain` were fetched at the same exact commit and match the bound hashes `91cb985e775b02a98ea5f72c4c696893702c6e03`, `8ca984471b85e5b56644f7aa12d55f988beb7f58`, and `00f848359b1cdaf7c12cd6b7acc5b4364752e154`.

The unchanged contribution requests 46 fresh roots including the audit. If the ordinary planner also selects the six copied prerequisite changes, all resulting 52 actual commands and sources must be bound by the runtime evidence. Extra planned roots must not be filtered away to force the requested-root count.

## Metadata corrections and limitations

The intermediate inventory `8346928d6f19850ac47a5a0eb84e5f6e7e64381b` still contained stale prose referring to 43 owners or 135 public declarations. I flagged those descriptions. The final `8bfd87f` corrects them to 45/138 and describes the already implemented 34 material-body and 20 generated-member obligations. I verified that this final descriptive delta changes none of the source rows, headers, bodies, boundary bindings, selector arrays or controls.

This review approves the exact source/candidate inventory for a subsequent controlled retry. It does not approve a failed prerequisite as compiled, certify a future branch that differs from these blobs, or close the paper action. No branch mutation was performed.
