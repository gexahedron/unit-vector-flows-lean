# Independent forest I9 bounded inventory review

**PASS for the two-source metadata layer.** This is not compiler or fresh-audit acceptance. The conservation action remains Open.

Machine checks: `dc6d5fc2a4ba66478936c9f8a4e6da8664aa3cf9`.

## Reviewed immutable layer

- Delta: `0506239d5a09a2373567a0c5a4e9f220ee170ccb`
- Pure resolver: `8ad879915e1273304f1aac591e83a799d62c6997`
- Expected replay: `3141fde9f9b42117cbb83459aac294b10fd0548e`
- Owner receipt: `8da49a02c389bb5e0f57224a25ee4e4d846d1d51`

I read all four artifacts, recomputed their Git blob identities, and replayed the resolver with the exact previously reviewed I8 text. No expanded inventory was published.

| Binding | Independently reproduced value |
| --- | --- |
| I8 input SHA256 | `68030200ee4b8999ccfdb06bcfbf3f495387b8e53bff9f2b199e4d473810d4e9` |
| I9 output SHA256 | `d76dfb7a175f6028af3466b50617cda18aadb43da70bb22470c20b2341057faa` |
| Serialized inventory | 558,636 UTF-8 bytes; JSON.stringify with two-space indentation and final LF |
| Implementation source total | 504,388 UTF-8 bytes |

Every returned replay field matches the saved expected receipt.

## Source and contract bindings

The only changed source records are:

- OriginalRootCutLevelWindows: `9f8635cc22d9930d177c7b0fade0e5f7d8e8385c` → `3b0830d4a0fa221781e4d7af6cc01661650fe80e`; 6,581 UTF-8 bytes, 145 source lines.
- FrozenGraphClassTransport: `c8ebce91003338a34881121c4f9cf76b8cde7f1e` → `d9acb678586c8c6155c86b3569febc1f5babafc2`; 18,352 UTF-8 bytes, 360 source lines.

I independently checked both actual source payloads against their Git identities, SHA256 values, byte counts and unchanged line counts. All eleven complete public header strings and all six full material declaration strings occur at their exact recorded positions in the new sources.

Each module record changes only sha, source_sha256, source_bytes and git_blob_computed. Eleven public records and six material records change only their source_blob reference. The other forty-three module records remain exact. All public names, kinds, order and complete headers, all material bodies, all imports and import modes, and all declaration positions remain unchanged.

The combined implementation change is +46 bytes. “All source lines unchanged” is interpreted only as unchanged line counts and declaration positions; the explicitly reviewed theorem proof texts do change.

## Independent inverse and unchanged gates

I independently restored the two module records, eleven public references, six material references, aggregate source byte count, source/status baseline fields and two appended ninth-revision provenance fields. This restores the exact I8 input serialization, not merely an equivalent object.

All twelve protected sections remain byte-equivalent as JSON, including the existing boundary imports, pins, acceptance gates, generated-member obligations and historical control records.

The scope is independently recounted and unchanged:

- 45 implementation owners.
- 138 public declarations: 118 theorems, 19 definitions and one structure.
- 34 printed material bodies.
- 20 generated members.
- 46 required fresh roots.

This metadata review relies on the completed paired source reviews: RootWindows `2986ecb28d518995ec513d37c22906a37b360b08` / `6ec8e8dcd0beaa59b37e65faa7e372e11e73af0e`, and Graph `a6c9227c36d35655a6149f5467a92a5490d8f72f`. It does not repeat their proof analysis.

## Execution and publication limits

The appended failure metadata is bound to actual source `b0a800abe6e1b2c3c1fd749360422e09edc43395`, run 48817534888 / job 150097177199, complete diagnostic `97fd7991408899682d2483a3c4a0989012c5926f`, and canonical raw manifest `98f0c24fd16e8d08c758f9433b4fd3c130126d6f`. That execution failed in normal compilation, with no strict phase or audit reached.

Historical audit/launcher records are preserved as history. The current audit remains `349ef66b1c942441745506b3730151e09aaf21f1`; the ninth actual source/control receipt must bind its exact new launcher separately. This layer neither treats launcher70b as the new launcher nor grants activation.

No graph walk, optional fixtures, archive download, expanded inventory upload, branch/workflow mutation or acceptance claim occurred.
