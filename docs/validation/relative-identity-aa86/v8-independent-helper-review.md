# Independent final v8 helper and source-binding review

## Approval boundary

The v8 helper is approved to run its reviewed bounded compiler workflow on the exact repaired source below. This review establishes source, infrastructure and provenance bindings; it does **not** establish successful compilation or mathematical acceptance.

The identity-face action remains Open until the actual current fresh-root receipts, complete exhaustive Audit transcript and independent original-contract review pass.

| Item | Immutable identity |
| --- | --- |
| Proof source | `2e643d5d167c11de370b4cca5cc3dbfd63384245` |
| Proof tree | `4379d2128a86abe11b2f855bdede29701340349a` |
| Proof parent | `926aef7c6c9e6d21f839f3ea452992e6cf49e163` |
| Published helper | `a40ff3b9acaebe232d382e1533e3ddc200f11928` |
| Helper tree | `13de1f0c9071022bf6d3652ddd8de7a42840bb28` |
| Helper parent | `1bafec5712a6074fa3ae9e6a49c12112fb463d0b` |
| Actual run | [48483109978](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48483109978), attempt 1 |
| Actual job | `148935308769`, `bounded-check` |

I independently fetched the published proof and helper Git commit metadata. The proof and helper tree/parent identities match the reviewed objects. GitHub's helper comparison reports exactly one commit and the five modified files listed below, with no additional changed paths.

## Exact five-file publication

I re-fetched all five files from the immutable published helper and compared their full contents and Git blobs to the reviewed final copies.

| File | Git blob | SHA256 |
| --- | --- | --- |
| `.github/scripts/identity-cache-export-aa863.py` | `1dec44cdf64cedcafbb5d6d22da5efca367ef392` | `eab54f6e69ff8a609f45d4330d82ecc78933336d5bcacb2b7f7b5b61619bd223` |
| `.github/scripts/identity-cache-check-aa863.py` | `28c3a5d0ee4562b3cd00ae04ad32ca72da9c5de9` | `001fc76f8a9d9eed8a68fc5a0b422235398d3324d0b5cbb2ad46e5ec6b140dde` |
| `.github/workflows/identity-cache-export-aa863.yml` | `94ba71788871673515cfee86823cc299f13c91c8` | `47c5ceb65f4da82b2f4fc83e4f87d253d0ab1c05e7179491b20cbbb45e6c4d52` |
| `ci/cache-transport/identity-aa863.json` | `924640afa7e7dbb520f8afe8c18db2c6c690f9b8` | `be393804c04a0f6902586e39bce7f3d38c6b053722107a784d898e7f5b657bf9` |
| `docs/cache-transport-identity-aa863.md` | `69c46b3e07d07ef42b30445bb8958528e77c404e` | `a6b9ff4f41a0a83062698a87689e32cdbceb50ed2004d52c509968150a4c18ac` |

After the environment interruption, I re-fetched the immutable v7 baseline scripts and checked the final v8 delta again. The checker differs only in the two version labels and the appended explicit twenty-module stage. Exporter/workflow differences are the final source pin, the reviewed combined-v7 donor, and removal of the redundant second restore and its two provenance-upload paths. The existing guard, common-restorer, source-stability, fresh-build, runtime-verifier, timeout-cleanup and checkpoint-space logic remains intact.

## Published-source bindings

I read all eighty source objects from the exact published proof tree and compared the final control against their Git blobs and direct import lists. These are fifteen implementation origins, their Audit, and sixty-four explicitly allowed dependency modules. All eighty entries are distinct.

The published implementation files match the approved aggregate: nine exact repair candidates and six unchanged implementations. The only ten changed active Lean paths relative to the proof parent are those nine implementations and Audit. No common controller, compiler configuration, workflow or blueprint change entered the proof commit.

The final control also matches:

- All five configuration/controller SHA256 values.
- All four source-pinned verifier inputs.
- The unchanged contribution blob `06ba44ff062aabec7db22563447712e26e6e7fc7`.
- The exact fifteen implementation roots and one Audit root.
- The reviewed inventory of 81 public heads and 11 expanded definitions.

The inventory SHA256 is `7f48c18024c7e947dd47035126850570e83ea7ba3e7c0a8bf2a00a2a841b88bc`; the runtime-verifier SHA256 is `e0a13982bfaa840445fb3827168d15bdeb8f6a3c305b903f2afbec82a3b04f9e`. The Audit SHA256 is `9e905e85bbcff00068bafe0122995ea00dea9f99715c9ab56109d093c30a3568`, with Git blob `6664dbc28423c139bb6482b66301864b699f232e`.

The detailed source review is already preserved in the proof source as `v8-independent-source-review.md` and its companion JSON. Its conclusion remains source-only: the audit engine and verifier gates were retained, but their repaired-source execution has not yet been accepted.

## Bounded dependency and fresh-root gates

The exact dependency stage sizes are `5, 16, 8, 1, 1, 1, 1, 1, 1, 9, 20`. Before any stage may compile, every direct parent outside that stage must pass the native no-build guard at the exact source/compiler identity.

The final twenty-module stage is the independently reviewed acyclic scope ending at selected all-strip regularity. I checked its twenty module records, all thirty-six outside-parent records, their source hashes and imports, the topological ordering and the exact outside-boundary calculation. It includes all five actual v7 frontier failures, and every allowed module lies on the target's import path. The thirty-six-parent guard remains mandatory; no missing outside dependency may become an implicit cold target.

Every owned root separately requires its complete direct import guard. Only all fifteen successful owned incremental checks plus a successful complete non-owned boundary permit the common fresh check on exactly those fifteen implementations and Audit. The pinned evidence verifier then runs while the original runtime paths exist. Its result still requires independent audit and mathematical review.

## Exact dependency donor

The single combined donor comes from failed diagnostic run `48471044711`, attempt 1, helper `1bafec5712a6074fa3ae9e6a49c12112fb463d0b`, proof source `926aef7c6c9e6d21f839f3ea452992e6cf49e163`.

| Layer | Identity |
| --- | --- |
| Artifact | `16368332923` |
| Outer ZIP | 3,622,348,019 bytes; SHA256 `89e2c6db73e6d6a2eb94c8d87b36591112abe5ed9c551f90b3660edbbf3a9268` |
| Inner archive | 3,622,347,661 bytes; SHA256 `db449b684b2f3fde1ddda2f12c3f8c6231edd6036504d092748a976d9f02209d` |
| Compiler executable | SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| Native ABI | `46bc52e7df9951794fac271d46a5013a` |

The runner must authenticate the exact producer, artifact, complete outer and inner bytes, checkpoint marker, source, repository, compiler and configuration before the unchanged common restorer admits entries. The restorer's complete per-file hashes and conflict checks remain unchanged. I did not download or restore the large native archive locally.

The donor's successful dependency progress does not change its failed proof status and grants no acceptance for the repaired source.

## Actual initial run identity

I independently fetched the run-attempt and job metadata after publication. Run `48483109978`, attempt 1, is a push at the exact published helper SHA on `codex/identity-cache-transport-20261210-aa863`, using `.github/workflows/identity-cache-export-aa863.yml`, with both repository identities equal to `gexahedron/unit-vector-flows-lean`. Job `148935308769` is the expected `bounded-check` job at that same helper SHA.

At this review's observation the run and job were queued, without a conclusion. No successful stage, owned-root pass, full fresh check or Audit result is asserted here. Later evidence must be authenticated against this exact run/attempt/helper/proof binding.
