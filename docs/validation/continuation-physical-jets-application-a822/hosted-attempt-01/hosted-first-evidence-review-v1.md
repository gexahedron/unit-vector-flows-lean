# First hosted evidence review: physical continuation jets

## Result

The artifact is a faithful, byte-bound record of an **unsuccessful incremental compilation** at proof commit `f7a5042f886387b56f6c3574d0072e1dee2bdaba`. Three new implementation modules have successful incremental build lines, three have source elaboration errors, and the remaining six implementation modules plus the audit have no incremental completion line. **None of the thirteen owned roots reached a fresh strict check. No declaration or recursive-axiom audit ran, and this report grants no mathematical or blueprint acceptance.**

This review is separate from the proof authors' ongoing repairs. It reads immutable Git blobs at the original proof commit, so later working-tree edits cannot change the interpretation of this run. The review helper also authored the earlier task-local compiler driver; its role here is independent of the hosted controller and proof edits, not an independent review of the mathematics.

## Producer and artifact commitments

| Item | Exact value |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| Action | `continuation-maps--breaking-physical-jets` |
| Hosted run / attempt | `48345728028` / `1` |
| Job | `148452149186` |
| Controller commit | `98dbc7f0f36b38b9f6b4505890865398ae86bc60` |
| Proof source commit | `f7a5042f886387b56f6c3574d0072e1dee2bdaba` |
| Proof source tree | `e6a22bb3c3206e8db219c102c578c09f2f1c1173` |
| Artifact ID | `16307850133` |
| Artifact filename | `hosted-first.zip` |
| Artifact size | `3,087,181` bytes |
| Artifact SHA-256 | `cb3e23ffa6fd207936b11e950c2267058b3b10415dc064edbcc897e479a375f0` |
| Internal run directory | `runs/1796833270524765050` |
| Incremental exit code | `1` |
| Incremental duration | `195.932` seconds |
| Incremental log SHA-256 | `8be0b88d615957a4b3d16236c7aaf6d7e94ff89fbfed3645357834720b55a609` |

The independently obtained GitHub artifact API metadata binds the artifact ID, digest, run, repository, branch, and controller. The supplied producer API snapshot was obtained while the run was active; it establishes identity and does not by itself establish the final overall Actions job conclusion. The compiler summary and complete incremental log establish the failed build stage.

## Checks completed

All **85 inventoried files plus the inventory itself** are present with safe unique archive paths, and each inventoried file matches its recorded SHA-256. The ZIP has 86 files and 41,224,125 uncompressed bytes. The entire inventory is covered by the independently confirmed ZIP digest.

The helper compared all **3,314 project source files** in the planned import closure against immutable Git blobs at the proof commit and verified equality of recorded source inventories before and after the run. It checked the explicit twelve implementation roots plus `ApplicationAudit`, all bound owned sources, the contribution manifest, package lock, Lean/Lake configuration, the unchanged common checker and gate, and the unchanged inherited generic jet core at `484845684`. The complete tracked source inventory also agrees with the proof commit. Compiler identity is Lean 4.36.0, SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.

There is **no strict receipt** in this artifact. Accordingly, no per-owned-root fresh command, complete actual-import inventory, source/import/output stability receipt, or fresh audit output can be certified for this run. The helper's generic import-verification capability was not exercised. External dependency bytes absent from this proof ZIP were not independently rehashed by this review. Their package/compiler identity and the hosted restoration records remain provenance, not a substitute for missing fresh receipts.

## Exact owned-root status

All names below have prefix `JainFirst.Unconditional.ContinuationJets.`. A successful incremental build line records useful progress; the required strict status remains pending in every row.

| Owned root | Recorded incremental result | Preserved partial files | Fresh strict status |
| --- | --- | --- | --- |
| `ApplicationAudit` | No incremental completion reported | None in artifact | Pending |
| `CentralFixed` | Incremental build succeeded | Six Lean facets, C output, Lake metadata/setup (16 files) | Pending |
| `CentralMoving` | Incremental build failed | Setup metadata only (1 file) | Pending |
| `CentralPaperGeometry` | No incremental completion reported | None in artifact | Pending |
| `CentralRecovery` | Incremental build succeeded | Six Lean facets, C output, Lake metadata/setup (16 files) | Pending |
| `CoherentFamilies` | Incremental build failed | Setup metadata only (1 file) | Pending |
| `CompactApplication` | No incremental completion reported | None in artifact | Pending |
| `EndpointEquation` | Incremental build failed | Setup metadata only (1 file) | Pending |
| `EndpointJets` | No incremental completion reported | None in artifact | Pending |
| `EndpointPaperGeometry` | No incremental completion reported | None in artifact | Pending |
| `Paper` | No incremental completion reported | None in artifact | Pending |
| `PaperClosedLabels` | Incremental build succeeded | Six Lean facets, C output, Lake metadata/setup (16 files) | Pending |
| `RetainedFamilies` | No incremental completion reported | None in artifact | Pending |

The three successful incremental modules account for eighteen Lean-readable facets in total: `.olean`, `.olean.server`, `.olean.private`, `.ilean`, `.ir`, and `.ir.sig` per module. The artifact additionally preserves generated C and Lake scheduling/setup metadata. The three failed modules have only `.setup.json` remnants. **File existence is not used as a success test.** Every partial file has an exact hash in the machine-readable review, while its original bytes remain in the primary ZIP. No duplicate extraction was performed.

## Source diagnostics and classification

The incremental log contains exactly **24 error headers** across three owned roots; none were dropped or truncated in the diagnostic contexts saved in the JSON report.

| Module | Errors | Original locations | Diagnosis supported by the compiler output |
| --- | ---: | --- | --- |
| `CoherentFamilies` | 4 | `130:37`, `159:37`, `170:8`, `187:8` | The first two errors request `HSub`/`HAdd` between `ℝ × ℝ` and `ℝ × ℕ`; the latter two report `introN` with no remaining binder. The mixed scalar type is an elaboration error; treating the later tactic errors as cascading is a repair hypothesis. |
| `EndpointEquation` | 6 | `90:2`, `91:4`, `92:4`, `93:4`, `126:45`, `129:45` | Three almost-complex-family definitions cannot be used as simp unfolding rules because their bodies are not exposed; a simplified term has the wrong type; two `hs` projections lack an established structure type. The proposed explicit locus annotation is a repair hypothesis until recompiled. |
| `CentralMoving` | 14 | `42:34`, `42:68`, `43:48`, `45:33`, `87:38`, `88:75`, `90:10`, `92:80`, `93:55`, `103:46`, `105:31`, `107:55`, `114:13`, `116:13` | Each diagnostic is an ambiguous `closedStrip` term arising from open namespaces. |

These are concrete Lean source elaboration/API errors. They are distinct from the earlier task-local resource-termination attempts. The diagnostics do not establish that the mathematical statements are false, nor do they establish correctness of the proposed repairs. A new source commit and new successful compilation evidence are required.

## Retained evidence and next gate

The original ZIP preserves all source diagnostics and actual partial outputs. The JSON report preserves source commitments, per-file output hashes, all diagnostic headers and contexts, and explicit fresh-pending roots. The hosted cache/checkpoint from this completed attempt may preserve useful dependency progress for the next run, but such reuse must retain the existing cache qualification and fresh owned-root gate. No multi-gigabyte checkpoint was downloaded locally.

The next evidence review must bind the corrected immutable proof source, its controller/run/artifact identity, successful fresh checks for every owned implementation, and actual `ApplicationAudit` output including public heads, printed original contracts, generated/private declaration origins, and recursive axioms. The reusable helper is deliberately pinned to this original source commit; accepting a later source requires an explicit reviewed input change, not silently reading the edited working tree.

## Review files

| File | SHA-256 |
| --- | --- |
| `hosted-first-evidence-review-v1.json` | `e51c42e964d0040dc8ed07d3036ed7554244f22a20a6e7dc657775b8fb359bd0` |
| `review_hosted_evidence_a822.py` | `98a21f4ab63c3a66d9b96ff15838b4a106197c04bfe026f73cd249cae236c3d6` |
| `hosted-first-artifact-api-v1.json` | `d7bd2b47ac8fadd78cb3e3df8ecdaf321d9bbcfdba43a38f86ae14839b62b48b` |
| `hosted-run-api-observation-v1.json` | `53c291371f388561ccbe6af7ddd9b75d5dd77caaa305a1be826e79186ea99832` |

The helper returned status `incomplete-hosted-evidence` and exit code `2`, as expected for this incomplete run. Its successful integrity checks are not a successful proof-build verdict.
