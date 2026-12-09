# Independent source review of the disc physical-equation receiver, version 2

## Result and scope

The reviewed receiver implements the intended checks for the exact final warm-helper profile described below. I found no remaining blocking source-review defect in these bytes after the repairs recorded here. I independently ran the assembled receiver's standalone fixture suite: **12 positive cases and 101 rejection cases passed**. Its result explicitly says `fixture_only: true` and `mathematical_acceptance: false`.

**This is a review of the verifier implementation and its expected inputs. It is not acceptance of an actual original checkpoint, successful hosted reception, a compiler replay, or closure of the mathematical action.** I did not run `verify` on the actual original provider artifact for this report. Mathematical status must remain unchanged until the original bytes have passed reception and the separate original-contract review has passed.

The reviewer was `/root/paper_review/receiver_review`, separate from the receiver's author `/root/paper_review`. This report concerns the new version 2 implementation reconstructed after executor loss. It makes no byte-continuity claim about the old, unaccepted development receiver or its temporary files. Failed earlier `pp.all` audit snapshots are not accepted by this version's lossless-DAG interface.

## Exact reviewed bytes

The following SHA256 values were independently computed from the files read for this review. A subsequent change requires a new binding or a review of the exact change.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `tools/lean/disc_physical_equation_verify_1da18.py` (reviewed development copy in `recovery/`) | 100962 | `5afb9bffb2b75077652ba658f78a7e1b8188d46e05d3a2cd263e41a818379f55` |
| `expected-warm-33186ea-v2.json` | 12171 | `76e37f38696198554b42693234105c00bf564b56e9dd6a44d2595091c5727702` |
| `receiver-workflow-template.yml` | 6591 | `9407c288103a2c4bc5429bd7e541e0a024163f1d70abc2a782f9351b8340baf4` |

The receiver and template were read at `/tmp/jain-1da18/recovery/`. The template still contains placeholders for the actual original artifact ID, ZIP digest and length, and final receiver digest. It is a reviewed template, not a claim that those values have been filled or a reception workflow has succeeded.

The expected bundle binds these immutable identities:

| Role | Identity |
| --- | --- |
| Repository | `gexahedron/unit-vector-flows-lean` |
| Mathematical action | `face-pregluing--disc-coherent-physical-equation` |
| Reviewed proof | `5f1978d14fd9caef9506e1492b15a154604e0185` |
| Original producer controller | `33186ea158397852b0c0f7de5123300bf8104abc` |
| Original executed workflow merge | `3012bd3156d0cdba3631fe33da0e88e89c7343c4` |
| Original run / attempt | `48289869307` / `1` |
| Original job | `148257613448` |
| Producer workflow Git blob | `0a3ad49cf0b46d40ba83383aa968ca799dc19d5b` |
| Producer workflow SHA256 | `4bb8c372b01c3eb05b4f50353740f847641a2fc66d5d80b07af8aa4b77d3fedf` |
| Expected schema | `disc-physical-equation-independent-expectations-1da18/v2` |
| Type encoding | `disc-physical-equation-expr-dag-1da18/v1` |

The expected bundle recorded the run while it was `in_progress`. That observation is provenance, not success. Actual reception separately requires the final raw provider run, job and required steps to have succeeded.

## Common producer and immutable-source checks

I independently fetched the stable common producer controls from the immutable proof reference used during development. Their exact hashes are `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` for `tools/lean/ci.py`, and `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` for `tools/lean/lean_gate.py`. The receiver's expected bundle binds the final proof's complete source/configuration/control records; it does not accept a producer-selected replacement expectation.

Source verification reads raw Git objects, recomputes Git object identities, and checks exact reviewed blob, byte-count and SHA256 bindings. It walks the project import closure from the seven roots at the immutable proof commit. It also checks the locked dependency revisions and exact contribution manifest. Worktree files do not substitute for immutable proof objects.

Workflow ancestry is read from the raw commit body. This matters because `git rev-list --parents` can hide parents at a shallow boundary. The receiver disables replacement objects and lazy fetching and requires the original controller to be the second parent of the executed merge. The workflow at that merge must equal the exact reviewed controller workflow. Its pinned proof, fresh build, original-input preservation and post-build source check must remain present.

## Archive bounds and original-byte accounting

The receiver checks the outer ZIP size limit before hashing it. It validates the central-directory extent and entry count before constructing `ZipFile`, including ZIP64 end records. Only the two expected ZIP members are allowed. The original provider's recorded ZIP digest and length are compared before decompression.

The gzip payload is streamed through a manual tar reader. The reader verifies checksums, canonical paths, entry kinds, PAX records, padding and final tar alignment. Duplicate paths, foreign members, links, sparse entries, traversal and unsupported extension fields are rejected. Every regular member must appear in the original inventory with the original size and SHA256. The metadata must be first, with exactly the selected run and ABI cache namespace.

The configured limits are explicit: 32 GiB ZIP, 64 GiB decompressed tar, 4 GiB individual member, 250000 files, 1 MiB PAX metadata, 64 MiB retained JSON/log reads, and 384 MiB selected retained content. Bulk cache and imported-body members are hashed while streaming and are not extracted into the small retained packet. These are bounded processing limits, not a guarantee of tiny memory use for every allowed metadata input.

In addition to the receiver's own suite, I exercised standard Python PAX tar output with fractional timestamps and a long cache path, and forced ZIP64 end records on a tiny valid archive. Both positive receptions passed. These were synthetic fixtures only.

## Provider and workflow provenance

The verifier cross-checks the actual raw artifact, attempt-specific run, jobs response and original job log. It requires the exact original outer run identity, controller commit, branch, repository, workflow path, event, successful attempt, job, and required steps. The artifact must belong to that run and producer head, remain unexpired, and match the received bytes. The common pack receipt printed in the original job log must match the received gzip digest, size and member count.

Nested pull-request head and base SHA fields are deliberately not treated as immutable historical execution identity: GitHub may update them when the live PR moves. Their diagnostic values do not override the original run's outer head, the job-logged controller/workflow identity, the artifact producer identity, or raw Git ancestry. This is the correct distinction for a helper PR that has advanced since producing the original checkpoint.

The reception template fetches the original attempt-specific run and jobs endpoints, original full job log, artifact metadata and complete original artifact. It pins the receiver and expected-bundle hashes, and independently checks the original ZIP digest and byte count. It separately records the reception controller, so the receiving workflow is not confused with the original producer. `set -euo pipefail` prevents `tee` from masking verifier failure. The always-upload step can preserve failed diagnostics; the mere existence of that upload does not imply acceptance.

The template's shallow Git fetch is compatible with raw-parent verification. The repository was independently observed to be public, so later unauthenticated fetches remain compatible with checkout's `persist-credentials: false`. Artifact download still uses the scoped Actions token. The template retains read-only `contents` and `actions` permissions.

## Native receipts and imported inputs

The receiver requires the exact seven fresh roots, their successful native records, and all six output companions for each root: **42 fresh outputs**. It checks exact compiler, compiler digest, version, configuration, source digest, gate digest, command arguments, warning-as-error/fresh flags, root order and output identities. Original native commands must agree with the driver log and the full original job log. A merely successful producer summary is insufficient.

The actual source and import stability observations must hold. Each source's literal imports and `Init` must be represented by the expected companions. Owned dependencies must refer to preceding fresh outputs. Borrowed project modules must map to the actual inherited namespace, and a cached owned output cannot stand in for a fresh root.

The preserved input-body manifest must equal the union of all original strict-record input hashes. Its digest-indexed body inventory must supply every referenced body, with matching original member size and SHA256, including recorded `.trace` and `.hash` sidecars. Missing bodies are rejected; they are not inferred from a digest, recreated from a cache, or silently exempted. This closes the known limitation of the common checkpoint format by requiring the helper's separately preserved original bodies inside the same original artifact.

## Complete public types and recursive axiom audit

The accepted audit shape is exhaustive across **six actual origins, 75 declarations and eleven public theorem heads**. Declaration, origin and global summaries must reconcile, including private and generated declarations. Required public heads must have the expected owner and kind. Recursive axioms are restricted to the explicitly permitted standard three; a foreign recursive axiom fails reception.

I independently inspected the final proof's `Audit.lean` at `5f1978d14fd9caef9506e1492b15a154604e0185`, Git blob `8e31ba3c5ef487f67b2191b29567f14f2caefecb`. Its codec encodes the actual closed type, serializes and reparses JSON, decodes the expression, and checks strict `Expr.equal` and the complete universe-parameter `Name` list before reporting `type_roundtrip: true`. It rejects unresolved variables, loose bound variables, universe metavariables and metadata nodes rather than silently losing them.

I also checked Lean 4.36 source at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. `ExprStructMap` uses the strict `Expr.equal`; that equality preserves binder names, binder annotations and the let nondependency flag. This avoids substituting the weaker alpha-equivalence `BEq Expr` for a lossless structural round trip.

The Python DAG validator checks exact constructors and fields, backward references, canonical shared nodes, scope closure, binder annotation, let flags, names, levels and declared universe parameters. Cycles, unreachable rows, duplicate structural nodes and unknown constructors fail. Its summaries retain DAG node identifiers rather than expanding long shared names repeatedly. The independently bound universe-parameter lists for these eleven concrete public declarations are empty; that is a source-specific expectation, not a general restriction on Lean theorem types.

## Defects found during review and final repairs

The author repaired each of the following concrete findings before the exact final receiver bytes listed above:

1. Shallow-history parent reporting was replaced with raw commit-parent parsing.
2. ZIP central-directory limits are now checked before `ZipFile` allocation.
3. The ZIP byte limit is checked before any full ZIP hashing read.
4. Tar termination now also requires a complete 512-byte block boundary.
5. Shared `Name` summary expansion was removed; a 500-component/500-universe fixture keeps the summary bounded instead of expanding quadratically.
6. Final retained evidence is rebound to its already-verified original or immutable-source digest. The final loop cannot silently report a new digest if an original retained output or copied source drifts. Required retained files must also remain present.

For the sixth repair, I inspected both the `retained_inventory` helper and every construction of `required_retained`. They cover all retained original inventory members, the entire copied project closure, reviewed source/configuration/control files, raw provider records, expected-bundle bytes, receiver bytes and executed workflow bytes. The final suite includes independent regressions for original-output drift, immutable-source drift and disappearance. All passed by rejecting the altered fixture.

## Remaining acceptance boundary

The report does not assert that the original artifact is available, that reception has completed, or that its actual contents satisfy these checks. A successful future `verification.json` must be tied to the exact reviewed receiver, expectations, original provider records and original artifact. The template placeholders still require independently observed original-artifact identity before publication.

The receiver verifies original byte consistency and the reviewed native checker's observations. It does not rerun Lean, independently reconstruct every external dependency from source, or turn cache provenance into a new compiler execution. The original source-to-cache correspondence and locked dependency provenance remain subject to the reviewed native workflow and separately qualified cache provenance.

The retained small packet contains the 42 fresh outputs, original selected logs and receipts, complete original inventory, provider identity, exact complete type DAGs and immutable project source closure. It does not retain every bulk cache or imported-body byte. Replaying all inputs after the provider's original artifact expires therefore needs another durable copy of that original artifact; the verifier states this limitation explicitly.

Finally, the complete public types must still be compared with the literal original mathematical action: the same supplied coherent families, physical smoothness premises, ordinary and base stages, the nonzero-centre residual term, and the credited local-S consumer. Passing transport and native receipt checks does not discharge that independent contract comparison by itself.
