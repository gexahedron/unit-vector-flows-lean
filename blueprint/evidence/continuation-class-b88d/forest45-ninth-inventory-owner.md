# Forest45 I9 bounded inventory owner receipt

Status: source-bound metadata preparation only. The actual I8 run failed in normal compilation; this receipt does not assert I9 compiler or fresh-audit acceptance. The conservation action remains Open.

## Immutable artifacts and exact replay

- Historical I8 effective inventory SHA256: `68030200ee4b8999ccfdb06bcfbf3f495387b8e53bff9f2b199e4d473810d4e9`.
- Bounded I9 delta: `0506239d5a09a2373567a0c5a4e9f220ee170ccb`.
- Pure resolver: `8ad879915e1273304f1aac591e83a799d62c6997`, SHA256 `cb81f34051e80f36f5f1006e052122574b322ec0973023284cff69ff7b56272f`.
- Replay receipt: `3141fde9f9b42117cbb83459aac294b10fd0548e`.
- Effective I9 SHA256: `d76dfb7a175f6028af3466b50617cda18aadb43da70bb22470c20b2341057faa`.
- Effective inventory: 558636 UTF-8 bytes; implementation source total: 504388 UTF-8 bytes.

The resolver is a pure function expression. Evaluate the complete saved source as an expression, then call it with the exact I8 pretty-printed JSON text, the exact saved delta text, and the verified UTF-8 SHA256 function. It verifies both input digests, applies the bounded fields, and returns the effective inventory and receipt in memory. A separately assembled expected result equals the resolver result byte for byte. A complete inverse restores the exact input I8 serialization.

The expanded inventory is retained only in memory/local working state. It has not been published, split, or reconstructed in remote blobs.

## Two repaired source records

| Module | Old blob | New blob | New UTF-8 bytes | Unchanged source lines |
| --- | --- | --- | ---: | ---: |
| OriginalRootCutLevelWindows | `9f8635cc22d9930d177c7b0fade0e5f7d8e8385c` | `3b0830d4a0fa221781e4d7af6cc01661650fe80e` | 6581 | 145 |
| FrozenGraphClassTransport | `c8ebce91003338a34881121c4f9cf76b8cde7f1e` | `d9acb678586c8c6155c86b3569febc1f5babafc2` | 18352 | 360 |

Windows new SHA256: `27efd3a59f6fcb3e7658ae8c602cbf65111c014ce101b7b35ed96e85e414aa3c`.
Graph new SHA256: `96a7adb741b0e716d08a6da466bc136961c64e8536e1ac2569ccf69f29aff530`.
The old and new Git blob identities, SHA256 values, UTF-8 sizes and line counts were independently recomputed from the exact fetched source texts.

Windows changes the one proof-local Function.comp_apply occurrence to Function.comp_def. Graph adds the explicit original ambient X to two disc congrArg expressions. Their combined source-size change is +46 bytes. The lower Graph site is observed in the complete failed diagnostic; the upper counterpart is documented same-pattern prevention, not a separately emitted failure.

## Full contracts and exact permitted metadata changes

The two module rows change only source identity/count fields. Eleven public declaration records and six material source-declaration records receive the new source blob identity. Every complete header, material declaration, source line count, declaration line position, import and import mode remains exact.

In the delta, `unchanged.all_source_lines` means unchanged total line counts and declaration positions. It does **not** mean unchanged proof text: both source files contain the explicitly reviewed proof edits.

All other 43 module records are byte-equivalent as JSON. Scope remains 45 implementation owners, 138 required public declarations, 34 printed material bodies, 20 required generated members and 46 fresh roots. The 138 public declarations still comprise 118 theorems, 19 public definitions and one structure.

The resolver checks the twelve protected sections without alteration: roots, topological_order, required_public_heads, known_generated_structure_members, existing_boundary_imports, prepared_root_stage, pin_binding, material_local_instances, acceptance_gates, controls_unchanged, eighth_failed_execution and eighth_bounded_revision. It adds only the bounded ninth failed-execution/revision provenance besides the stated source rows, source-blob rebindings, status/source baseline fields and total source bytes. No dependency graph was recomputed, no fixtures were expanded and no compiler settings changed.

## Paired source reviews and actual failure

Windows owner: `62f7401c7c763824cc174e4b7eb8500a9214cb66`; independent review: `2986ecb28d518995ec513d37c22906a37b360b08`; independent machine: `6ec8e8dcd0beaa59b37e65faa7e372e11e73af0e`.

Graph owner: `791e67df9fdd7c12fb35e9e0960d0145796db741`; machine: `204fbbc41bf84274d3ed5d7e074c856cb737e329`; root independent review: `a6c9227c36d35655a6149f5467a92a5490d8f72f`. This metadata review relies on that completed independent Graph source review and does not duplicate it.

Actual failed source: `b0a800abe6e1b2c3c1fd749360422e09edc43395`; run 48817534888, job 150097177199, attempt 1. Complete diagnostic packet: `97fd7991408899682d2483a3c4a0989012c5926f`; canonical raw manifest: `98f0c24fd16e8d08c758f9433b4fd3c130126d6f`; raw SHA256: `3a7d4e3030ab851f842f769e84762df6ceb83ee1403b0f74844ed5ed682cc61e`; execution/source/cache receipt: `ee2e8f15780010ebf315e69ba79dc27392ecee6e`. Normal failure, zero strict invocations, audit not reached.

## Control and publication boundary

Historical controls_unchanged and prior control receipts are preserved as history. The current audit is the separately paired-reviewed alpha-renamed audit `349ef66b1c942441745506b3730151e09aaf21f1`; the next exact-cache launcher and actual source/control map are bound by root's separate ninth control receipt. This layer does not reinterpret stale historical audit/launcher fields as current execution identities. Manifest, material selectors and validators remain unchanged.

No source, ref, workflow, claim or active blueprint status was mutated by this inventory preparation.
