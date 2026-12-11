# Held closure worker: current per-view layout metadata

Status: source-only compatibility preparation. No renderer or worker was run, and no active blueprint, source checkout, Git ref, or action status was changed.

The fixed current-main reconciliation is fcb0bd377bcc18e58639e0562d897d6db15ea111 at commit 795f192cdcfa3f100692009a84bef56660ba3236. It retains the original full conservation action and all 219 closure records. The new builder 82fe099c5b31a909bf5a7de581f69e1e63b1f2a8 adds a view-specific meta.viewLayout to each active page: SHA256 of that page's corresponding layout bytes, truncated to 16 hexadecimal characters. Both current locks and all referenced layout bytes were verified in that receipt.

## Exact source change

Old worker: e80ab03516cf9115de4a9bff9232b2af18219dcc.
New worker: df6a89253897bae8db1431fa41f82b477d59f4cc.
New SHA256: 5d419e66d3eca5a9ac9bc49329d3db8592aa97aaae7300a46440b1e28a8cac79.
New size: 25,416 UTF-8 bytes; 481 physical lines with terminal LF.

The sole replacement is recorded losslessly in bounded delta/machine 0a712c2410bf09c937e6fd5bd6781a654af27f05. It replaces the assignment to embedded_pages[view] with three operations: require the exact freshly bound view-layout hash prefix, copy the complete decoded payload, and delete only that validated field from the copy. The existing final complete equality of the two payloads remains in force.

The hash comes from the existing after snapshot for the corresponding VIEWS layout_path. The unchanged FROZEN check already requires that snapshot's layout bytes to equal the input snapshot, whose files and both lock maps were verified by copy_bound_inputs. No current layout key or file digest is hardcoded.

## Preservation and limits

The entire forward substitution and its inverse match exactly. All imports, constants, output schemas and the other 16 complete function bodies are byte-identical. This includes proof_gate, verify_proof_sources, mutate_one_action, copy_bound_inputs, geometry_signature and main. Within check_render, every other byte is unchanged: all node payload, source-digest, legend, view-link, audit-file-map, geometry, locked-byte and archive checks remain mandatory. Only the validated view-specific presentation field is omitted from cross-page equality; no mathematical field or other metadata is omitted.

The candidate and bounded delta were independently fetched after creation and compared byte-for-byte. No optional fixtures or fresh build were performed. The candidate remains held until the final accepted proof stages and fresh publication snapshot/request/seal are available. Both peer layouts, their locks, the current renderer and template must be preserved. This preparation does not mark the action proved or establish forest/topology acceptance.
