# V6 coherent-consumer integration tools: author delta

Author: `/root/trine_class_design`. Status: frozen for independent root/Build Environment review. This is an author record, not an independent review, compiler result, artifact acceptance or permission to apply the tools.

## Exact identities

| File under `build/` | SHA256 |
|---|---|
| `integrate_continuity_metadata_v6.py` | `26da2eb7474a79db536a73afa91facfe718df993854019eb358130098191da57` |
| `pack_continuity_evidence_v6.py` | `11b59ccfb112d4db3ee5335a51f20aaa8173f05ea063671a05a0025be8ef3456` |
| `verify_continuity_candidate_v6.py` (separately authored, unchanged here) | `7ea5b087a9bf75eb10d8cb1c28a017079886ce41662d195fca84f1e4dbe4b02c` |
| frozen predecessor `integrate_continuity_metadata_v5.py` | `f95fda62f8321dcc00f5e3bcd6cb2ef88051aee3fa58b33597acaa087e118546` |
| frozen predecessor `pack_continuity_evidence_v5.py` | `fba78bebaffdd1c6bcb44659dbcf8f18d5587762ca9fcd87454cb3ee408fcd5a` |

Consumer proof: `3ef4622c4de235583424cc1261a04d03568de9b0`. Current complete source/status report: `reviews/coherent-bridges-and-producer-upstream-discharged.md`, SHA256 `f724b48ebf359b6b1510c0fcba108cd6accdf8182c8f8e49ac7d6b2086b8187a`. Reviewed upstream main: `a63a1656b65bd754011bd2a0a3ea85f9a35d57de`. The current immutable consumer inventory remains seven strict roots, six implementation origins, 24 required public heads (20 theorems/four definitions), and 42 owned output parts. Only the coherent-escape source hash changes relative to v5, reflecting the independently reviewed proof-local `letI` to `let` correction. All other consumer bytes and public contracts remain unchanged.

## Intentional semantic change in the integrator

The new main proves the original sliced inverse and supplies the same coherent C. The former C-only Conditional premise is therefore removed from this successor. This is an intentional control-flow change and requires independent review; it is not a literal-only repin.

The new resolver reads target and prerequisite records from an explicit `--expected-main`, verifies that this equals fetched `origin/main`, and requires it to be an ancestor of the integration HEAD and a descendant of the reviewed upstream main. Current records must equal the corresponding exact-main records. Both target contracts and six distinct direct-prerequisite contracts are pinned. The contract digest excludes only `status`, `conditionalOn`, `files` and `evidence`; every other existing or newly added field is included, including statements, assumptions, needs and selected-witness maps. Thus legitimate status/evidence/file advances are allowed, while a changed mathematical record fails closed. Source-audit digests of each prerequisite must match its actual current record.

For each target independently, C must be Proved with no residual condition, and every direct prerequisite other than its designated adjacent input must be Proved with no residual condition. The designated inputs are `strip-gluing--trine-coherent-nonstationarity` for compact escape and `strip-gluing--trine-coherent-smooth-recovery` for native continuity. If that input is Open or Conditional, the target becomes Conditional with exactly the corresponding one-element clause from the current source report. If all direct inputs are Proved, the target becomes Proved and `conditionalOn` is absent. Any other input status, changed direct-input inventory, changed reviewed record, or changed relevant source identity stops integration. No adjacent action is promoted or otherwise edited.

`resolve_application_updates`, `application_status_description` and `application_status_change` are the three added functions. `contract_digest` is strengthened as described above, and `main` consumes the resolved decisions. Counts, matching catalogue fields, source-audit support, validation footer, the two own coordination paragraphs, printed plan and integration receipt now reflect the actual allowed decisions. The receipt schema becomes `native-trine-coherent-consumer-applications/v2`; it records the exact latest-main pin, prerequisite statuses, contract hashes and actual two-action transition. In the Proved case, missing `conditionalOn` is also removed from the catalogue. Expected status counts exclude zero entries and are checked against the exact two changes.

The new upstream source map binds all 28 entries of the separately published `native-trine-physical-sliced-inverse.json` inventory, including the actual coherent adapter, selected endpoint and original selector path. Each must match its immutable reviewed-main blob, explicit latest-main blob and working-tree bytes. These are identity guards only: they are explicitly marked `freshConsumerChecks: false` and are not added to the seven-root output inventory or accepted imported-project receipt counts. The existing entire consumer import-closure/configuration guard remains in force. `origin/main` is rechecked before writes and after the ordinary blueprint rebuild.

## Packager delta and status boundary

The packager has an identical nonliteral Python AST to frozen v5. It changes 15 string constants: exact proof/CEscape/verifier/report identities, v6 epoch/schema names and the scope paragraph in the generated README. Provider/helper/run arguments, archive contents, output-part inventory, authentic success requirement, separate independent attestation, metadata transport, overwrite refusal and durable verification logic are unchanged.

Its README records source-proof and artifact scope without selecting blueprint statuses. It explains that only the guarded latest-main integration receipt records actual status decisions. It does not describe the separately accepted upstream inverse as freshly compiled by this consumer artifact. The failed-v5 checkpoint remains progress only under the frozen v6 verifier, never acceptance.

## Retained gates and write scope

The integrator still requires the complete actual provider archive, frozen-verifier acceptance, authentic successful current run/step evidence as checked by that verifier, all seven strict roots and 42 parts, six-origin/24-public-head audit, allowed axiom closure, and a distinct independent final-artifact attestation bound to the exact archive, source, verifier and run. It preserves the first accepted compact-escape receipt and evidence, all other milestone/catalogue/audit records, all other coordination paragraphs, the frozen layout/history/header, existing mathematical contracts and needs, and the complete imported-source/configuration bindings. It changes only the already enumerated metadata/evidence paths and ordinary generated current pages. Original atomic-write, differing-prior-evidence refusal, post-build byte checks and scoped rollback paths remain unchanged.

The evidence-document prefix before `## Validation boundary` is deliberately retained. The authorized v6 evidence refresh must therefore make that prefix current and status-neutral, including its link to the upstream-discharged report, before this integrator is applied. The new validation footer supplies the exact final decision and acceptance identity only after all gates pass.

## Static checks actually performed

Both successors were parsed with `ast.parse` without importing or executing them. I checked the complete source diffs, independently read the current status/source report, compared its exact JSON clauses, rehashed the frozen verifier/report, rehashed all seven consumer Git blobs and all 28 upstream Git blobs, matched the upstream source map to the immutable published source inventory, and recomputed both target plus all six prerequisite contract hashes using the strengthened field rule. I checked that both v5 predecessors are byte-identical and that the packager's nonliteral AST is unchanged. No helper acceptance path, resolver, compiler, blueprint builder or packager was run. No proof file, repository metadata, status, evidence package, stage or publication was changed here.

Machine-readable author inventory: `build/continuity-v6-successor-author-inventory.json`, SHA256 `427d980ebfe925e8345a6bff22efcb3c19d63220606ff360ee853ae5ba7d3d01`. Independent source review and later actual compiler/archive acceptance remain mandatory.
