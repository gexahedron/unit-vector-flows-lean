# Local diagnostic checkpoint for composition pregluing

This is a diagnostic supplement for PR #246, source checkpoint `63059797f4d0c3bce619ba41c3ae927948f96889`. It records the exact source blobs checked before that checkpoint was published. It does **not** establish acceptance by the repository's standard current-recipe controller or the exhaustive Audit.

## Completed checks

All four implementation roots compiled with pinned Lean 4.36.0, the unchanged common Lean gate, `-DwarningAsError=true`, one compiler worker, and a 4096 MiB compiler limit. Inputs remained stable; each successful run produced six fresh private native facets, and its compiler log was empty.

| Root | Source Git blob | Seconds |
| --- | --- | ---: |
| Generic | `0f39ec88113450d4bb8c850d68e0d62434c2cf8d` | 19.9645 |
| Tracks | `e458459303718dd7d1df54b309fe720cdb4c3e75` | 59.7886 |
| Selected | `8b18948e08a3173d43994f243bafca73e9c96500` | 36.2167 |
| Main | `3d65019b2f7aced3c7d1bbf2e0f983d4b86bd1e1` | 43.8706 |

Twelve missing baseline modules were also compiled successfully from their exact current sources. The companion `local-diagnostic-progress.json` records all sixteen source hashes, output-facet hashes, receipt hashes, and completed run directories. No unqualified seed was used.

The baseline source closure was checked against `9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec`. A separate complete Git-subtree review found no changed or removed existing JainFirst source on the integrated main commit `21ca3137619885117cfc1190e93abbbeec0471dd`; its immutable review receipt is Git blob `27030f1068b1cd7cc235efc8995b960785bf6923`. The final Audit closure contains 1,455 baseline project modules and the five owned modules.

## Incomplete Audit

The unchanged Audit source is Git blob `76c49c2d79b84642b062d91344f6bba11ace2f81`, SHA256 `1aa22bdf980085839380c76bf05920946f9156b88d20f5734826e816459f3cde`.

The local Audit attempt returned gate exit 247 (compiler SIGKILL, signal 9) after 108.7762 seconds. It emitted zero raw log bytes and produced no output facets. Its inputs remained stable. The operating system's reason for terminating the compiler was not observed. There is no successful local Audit, public-type transcript, recursive axiom result, or mathematical failure conclusion from this attempt.

Standard Lean CI run [48531261156](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48531261156), job `149098968587`, was queued when this supplement was prepared. That standard route uses the repository's 10000 MiB limit. Acceptance still requires the standard controller's current recipes and scoped fresh checks, a complete successful Audit transcript, and independent review of the actual public contracts and actual-origin axiom/body records.

## Provenance and limits

The compiler SHA256 is `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`; the unchanged gate SHA256 is `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e`.

Private diagnostic runs used source-qualified read-only native inputs and fresh private outputs. They did not copy a shared mutable Lake build directory or substitute arbitrary oleans. The retained per-run preflights bind the actual import paths, configuration, source closure, and input/output hashes.

A separate final package-closure pass checked 8,180 locked package source modules and 49,080 native facets against the authenticated historical donor metadata, with no missing oleans, unmatched facets, or unresolved source imports. Its compressed report SHA256 is `1ec80217830709132881b48f8f9403707b1cdce105233d84d3db9e480e9e9625` (3,797,053 bytes). This donor/source qualification is distinct from current Lake recipe acceptance.

The donor review explicitly retains a limitation: the original large main-donor archive had already been cleaned, so part of that archive's verification chain relies on preserved historical verification and extraction receipts. No new full-archive rehash is claimed. The independent provider/transport metadata and source-closure review records remain part of the evidence chain.

Full local preflights, complete compiler logs, source snapshots, run receipts, and output facets are retained under the owned validation directory. Their publication packet was not yet assembled when the executor went offline; the compact inventory is already durable as Git blob `00314525d0e66d884fca969bdcc2e8b7da936b76`.
