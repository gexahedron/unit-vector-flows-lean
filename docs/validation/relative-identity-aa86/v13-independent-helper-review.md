# Independent V13 helper and immutable-source review

## Decision

The exact five-file V13 candidate is ready for the root agent's authorized publication and compiler run. This is a source/transport binding review, not compiler or action acceptance.

It binds proof commit `688b8046af161c69431035ddbeb714a6d1b4ec11`, tree `701d21935c826c0f83afa5de02ed13b4d064b6ab`, whose sole parent is `2c4efc30e1ae9765bc23910c353b79ac030068a8`. I independently read that published GitHub identity.

Relative to the tested source, only the active `SelectedIdentityAdoption.lean` bytes and its inventory source hash change among the guarded inputs. The source repair was independently reviewed separately. The proof branch's additional evidence and review documents do not expand the compiler target list.

## Exact reviewed helper files

| File | Git blob | SHA256 |
|---|---|---|
| Exporter | `14094e81866dfff7715be79b88b819c8c8240cef` | `e2e54590ca672e33da2e2e320fdb40aeb697f6a97b70ff2f037507b8c67b836c` |
| Checker | `28c3a5d0ee4562b3cd00ae04ad32ca72da9c5de9` | `001fc76f8a9d9eed8a68fc5a0b422235398d3324d0b5cbb2ad46e5ec6b140dde` |
| Workflow | `a717e01a15ffda1778509a142f3f2f5e906388a4` | `8ca097a6d481720b55a02bd3a574344adafe1bae4389243efee6887624c7627f` |
| Control | `5d612f5b53df3cc1842d5d390635a310623f5056` | `4aa6ef35d0a54a9aa2126614bd63b719764dbf8d2429f933fb72077117dc1ed0` |
| Documentation | `6feb07781fba34fa8f92171cead7c154170883f2` | `c92d6bfef6560fd90cf02c550b472b6cf0a447c77d3108053b092138d543f50c` |

These are, respectively, `.github/scripts/identity-cache-export-aa863.py`, `.github/scripts/identity-cache-check-aa863.py`, `.github/workflows/identity-cache-export-aa863.yml`, `ci/cache-transport/identity-aa863.json`, and `docs/cache-transport-identity-aa863.md`.

I fetched each unreferenced candidate blob directly through GitHub and independently recomputed its UTF-8 byte length, SHA256, and Git-blob SHA1. The checker is byte-identical to the previously reviewed and executed helper.

## Source and control reconciliation

From the exact published proof tree I independently read and rehashed all 90 inputs:

- 80 Lean module Git blobs, SHA256 values, and direct-import lists;
- five configuration/controller files;
- four runtime-verification inputs;
- the unchanged contribution file.

All match the final control. The sole changed Lean record is `SelectedIdentityAdoption`, blob `bca1a2b236784d015fdb077b075723bd3537c459`, SHA256 `6e532e98740120ff98ccba9e48e2f064a3738f3ec6f07530b0de873e46edfec7`.

The inventory is blob `8733ad39caff8335ff7bb89726f3631ddc1ae0a8`, SHA256 `5723f71d1484b211277cb4370a2ceaa79dd496926f28e0609f2cd67934084975`. Its original 15-origin, 81-head, and 11-expanded-definition arrays are unchanged; only the reviewed source hash changes.

I mechanically reconstructed the complete exporter, workflow, and control changes from the reviewed V12 versions. They consist only of the new proof/source/inventory identities, matching script bindings, the authenticated V12 donor identities, and accurate descriptive text. No hidden code change remains outside those replacements.

## Exact native donor

The sole donor is the native checkpoint from failed run `48512621902`, attempt `1`, helper `598cf3b8d506dd5650deeb7a915e4310aa7c6e15`, proof source `2c4efc30e1ae9765bc23910c353b79ac030068a8`.

| Layer | Bytes | SHA256 |
|---|---:|---|
| Native artifact `16390391379` outer ZIP | 3,639,884,870 | `498d64161cbb5002e73b412586329ccffba133044dbb6e929c183220b3b4437d` |
| Inner checkpoint | 3,639,884,512 | `a42a09e2e4270d9faee3b6703ab58729d77329414c3bbe9f300dff5b9b78ef74` |

These values match the independently queried live artifact metadata and the completely authenticated V12 status ZIP. The control also binds diagnostic artifact `16390450305` and status artifact `16391096227` with their exact independently verified ZIP digests.

V12 established 64 dependency passes, the complete non-owned boundary, and 13 owned incremental passes. It also recorded one failed and one blocked root. No fresh cohort or Audit ran. The donor is progress to authenticate and restore, not proof acceptance.

The native archive was not downloaded or admitted locally during this review. The unchanged runner still must verify the complete outer and inner bytes, exact archive/marker membership, producer/source/ABI/compiler/configuration identities, and unchanged common-restorer checks before use.

## Gate equivalence

The following are unchanged:

- all 64 explicitly permitted dependency targets and their 11 stage boundaries;
- the 80-record guarded Lean scope and the prohibition on cold builds outside the permitted targets;
- complete non-owned import probes and each owned root's direct-import guard;
- existing resource limits, compiler, common controllers and restore logic;
- 15 implementation roots, 81 required heads, 11 expanded definitions;
- full `--fresh` scope of the 15 implementations plus Audit;
- the prerequisite that every owned incremental root and the complete parent boundary pass before full fresh;
- the runtime verifier at the actual output paths, followed by independent audit and mathematical-contract review.

The workflow permission and upload scopes are unchanged. Documentation accurately says the isolated helper PR must never be merged and the action remains Open.

## Publication boundary

The root agent explicitly authorized publication of these exact bytes using the previous helper head `598cf3b8d506dd5650deeb7a915e4310aa7c6e15` as the lease. This reviewer did not modify any proof/helper ref, run Lean, restore a cache, or launch the workflow.

This record binds the frozen candidate before the new run's metadata or results are available. Actual helper commit/run/job identity and all later compiler artifacts require their own readback. No successful V13 compilation, fresh build, Audit, runtime verification, or action acceptance is claimed.
