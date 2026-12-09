# Independent review: scoped blueprint renderer

Reviewer: `/root/paper_audit`  
Date: 2026-12-09  
Repository: `gexahedron/unit-vector-flows-lean`  
Action: `ordinary-low-dimensional-compactification--limit-uniqueness`

## Exact reviewed sources

| Component | Git blob | Independently recomputed SHA-256 |
|---|---|---|
| Corrected workflow template | `3c3beabca811f511517c875fa46c3f085f11bc7d` | `babdd37d2f6d8a2ce1c810cbae419df5324430265ee951d082c0e3990d0d45fe` |
| Corrected standalone guard | `cd4aafde55b157227a85c2a7afe2ff1cc59e0549` | `c4aef2ef2f0c5eb936de01d7845f769a4c5f5f6a74833c268886c8009d9dfe05` |

I independently fetched both exact Git blobs. The standalone guard is byte-identical to the Python heredoc extracted from the workflow. Read-only validation on the reconnected host passed YAML parsing, `bash -n` on the single execution block, Python AST parsing, and both SHA-256 comparisons. No candidate rendering or Lean compilation was performed by this template review.

The original draft workflow `c300f5fb7bcb62387bf66c3eee8ba3e82fbc9c59` and guard `1c6f9dfa60058ed7ae424860bd3e9068e3e31d64` contained one concrete integration mismatch: they required `lakefile.lean` in the accepted compiled-source inventory. The actual accepted inventory has `lakefile.toml`. I reported that failure before publication; the author corrected the literal in both sources. Independent full-content comparison confirms that this filename replacement is the entire delta. The corrected version is the reviewed version.

## Source and configuration preservation

The template requires six concrete immutable pins: integration commit/tree, base-main commit, accepted compiled-inventory SHA-256, primary run and primary proof. Its guard checks the repository identity, actual checkout commits/tree, clean worktrees, tracked files and safe paths. The inventory must be nonempty, digest-authenticated, and include all 28 implementation sources, Audit, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

Every listed source/configuration file is checked against its accepted digest. Every owned root and the exact contribution manifest are checked against the fixed 28-plus-one scope. Paths must be relative, normalized, inside the checkout, and neither symlinked nor missing. This agrees with the actual authenticated receiver inventory: 2519 entries, SHA-256 `6f186aa557e30e57b4ff59fdec5425ab9e3dd077fc85d8f72220c7f514d2733c`.

The primary run/proof fields are provenance labels in the renderer; the concrete pin review must bind them to the already accepted inventory and evidence. The renderer does not claim to rerun Lean or independently replace the compiler evidence receiver.

## Exact metadata scope

The guard preserves all milestone and atomic-catalogue node IDs and ordering. Every peer node remains equal to its base record. For the one target action it allows only status, evidence, file list and prerequisite changes; the original title, statement, assumptions and all other fields remain equal.

It requires the target's exact open-to-proved transition and appends exactly the three ordered prerequisites already independently reviewed:

1. disc-native-convergence;
2. stage-slice-closeness;
3. trine-slice-closeness.

The existing needs are preserved, duplicates are forbidden, all three new inputs must already be proved, and the target catalogue record must equal its milestone record.

Catalogue metadata and every peer source-evidence packet are preserved. Only the single new `nativeLimitUniquenessBa51` packet is allowed. The complete-source audit preserves all peer contract records and metadata, permits only owned source fingerprint changes/additions, verifies the target's actual action digest and nonempty source-review basis, and checks the exact 791-node, 2337-to-2340-edge and current status counts.

The blueprint input allowlist is intentionally narrow. It includes the six specified metadata/lock files, owned evidence, coordination and the four ordinary generated outputs. It does not silently permit unrelated README, template, layout-area, builder or peer evidence changes. If a candidate proposes such a change, it must be handled explicitly rather than weakening a failed guard without review.

## Frozen layout and actual rendering

The frozen structure must equal the actual milestone structure, with only the target's three appended inputs. All 791 node subtrees remain equal to the base, and all 2337 original edge subtrees remain equal. Exactly the three prescribed fresh edge IDs/titles are added, in order.

Deleting those three added edge groups recursively must reproduce the complete old layout object. This checks the viewport, surviving group order, old routes, node positions and every other surviving subtree together. The lock must retain its old date and all other fields except the exact three-edge count, two new file hashes and the exact reviewed appended reason.

The independently inspected edge proposal is recorded in immutable review [b5aca85f4216c73e07b3ecfd8d58edbc6c121e1d](https://api.github.com/repos/gexahedron/unit-vector-flows-lean/git/blobs/b5aca85f4216c73e07b3ecfd8d58edbc6c121e1d). Concrete candidate review must retain those approved routes; the template independently enforces their IDs/directions and all old geometry.

The exact existing builder must be byte-identical to the base. The only invocation is:

```text
python3 blueprint/build.py
```

No freeze or relayout option is supplied. The builder therefore runs its normal source-audit, action-input, graph, reference, frozen-lock, same-panel direction and layout validation. Afterward, the guard checks every tracked input again and permits changes only to `index.html`, `dependency_graph.svg`, `archived.html` and `bundled.html`. No unexpected untracked file is allowed. The generated SVG must have exactly the original node IDs and all 2340 expected edge titles.

The actual rendered output and all metadata checks remain to be executed on the final six-pin candidate. Template syntax validation alone is not represented as a successful render.

## Publication and transfer boundary

The workflow has read-only GitHub permissions, checks out fixed commits without persisted credentials, and performs no commit, push or ref mutation. It uploads only its local provenance/guard/inventory and the exact produced index/SVG.

For each published rendered file, the guard records size, SHA-256 and 192 KiB part hashes, rejects empty or over-64-MiB outputs, then emits bounded 8192-character base64 lines with explicit part and completion markers. A consumer must authenticate the final file and full transfer inventory; partial log receipt is not a completed render publication.

This template does not upload or republish the raw proof-artifact ZIP. The separate automatic-approval block on complete raw-ZIP Git archival publication remains in force. This review does not supply or suggest a bypass.

## Result

After the one actual configuration-filename correction, no remaining blocker was found in the scoped guard or rendering behavior. The template is suitable for the concrete integration candidate, subject to independent review of its six actual pins and the normal successful run/produced-artifact checks.

Mathematical and source-bound compiler acceptance for exact proof48 is recorded separately. This report does not claim that final integration, actual rendering, merge or complete raw-archive Git publication has already occurred. No repository ref was moved by the reviewer.
