# Independent final v9 helper and source binding review

**Approved for the authorized verification run. No compiler or proof acceptance is asserted.** This review binds the final published source, helper and actual queued run. The identity-face action remains Open.

## Immutable published identities

| Item | Identity |
| --- | --- |
| Proof commit | `9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b` |
| Proof tree | `804fb4896c6ac6d9bfd520cfe6b5d175d9332217` |
| Proof parent | `2e643d5d167c11de370b4cca5cc3dbfd63384245` |
| Helper commit | `c5749c6cb565e6c0c1a39fd72fc51c468b651efb` |
| Helper tree | `3f63f93ced5f57a2bd42850c6038c41bf7da70f1` |
| Helper parent and update lease | `a40ff3b9acaebe232d382e1533e3ddc200f11928` |
| Actual run / attempt | [48487997383](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48487997383) / 1 |
| Actual job | `148951588485`, bounded-check |

I independently fetched both Git commit records and their trees/parents, the final helper files, and complete source/helper comparisons. The source comparison contains 191 changed paths, below GitHub's 300-file cap: exactly one commit and exactly the three reviewed modified Lean files. No shared controller, contribution, compiler configuration or blueprint path changes. The helper comparison contains exactly one commit and four modified paths; the checker is unchanged.

The live run-attempt and jobs metadata independently confirm push event, run number 9, expected workflow/branch, helper commit, repository and head-repository identities, attempt and job. Both were queued with null conclusion when this review bound the run. No result has been inferred from launch or queue status.

## Final helper files

All five files were checked locally against the frozen final review, then independently fetched again at the published immutable helper commit.

| File | Git blob | SHA256 |
| --- | --- | --- |
| Checker | `28c3a5d0ee4562b3cd00ae04ad32ca72da9c5de9` | `001fc76f8a9d9eed8a68fc5a0b422235398d3324d0b5cbb2ad46e5ec6b140dde` |
| Exporter | `07e1f14535959e947a714bc96c73b644cae18aea` | `685f735f17e744fa6456e2f2ca88c2e9397e2f0b3af449982bd6a89d7ea4ff9a` |
| Workflow | `694672f27d250ca017d392dfc0b3dec4a893aff7` | `73304d15216ea2badb2819e2106cbd74d60d8790abe51d2c12f9d957fb383630` |
| Control | `6c551f28fa1c7f9a0e1d3767c4b859e60105c3a0` | `97f47b99219f0493994df2ba119cffce1c20bcdfc79a42d3c82051bda9628d8e` |
| Helper documentation | `738398c7c100f203c6429ffc31c1b438a46c451f` | `398ef5efdcceb043ec2c4363db6d7a4fbd0280a6814acb5faa039e1475e842c0` |

The paths are the existing identity-aa863 checker/exporter under `.github/scripts/`, workflow under `.github/workflows/`, control `ci/cache-transport/identity-aa863.json`, and `docs/cache-transport-identity-aa863.md`.

The checker is byte-identical to the reviewed v8 checker, including protocol schema v8. The exporter changes only immutable source and authenticated donor constants/name/comment. The workflow changes only its source ref and donor step title. Normalizing the final source ref back to the reviewed placeholder reproduces the exact previously reviewed draft exporter and workflow hashes.

## All source and verifier bindings

I checked all 80 actual committed Lean source blobs and their direct import lists. Exactly three records differ from the prior source:

- CertifiedIdentity: `ad93f32bf721fcdda68063183eddf559d4882ec4`.
- CertifiedMovingIdentity: `3d6a4789659e27b9f26c89b5a64367b5fa2e37d1`.
- ReferenceGeometry: `141b402504cfde819127e13cb7392d93d5ccd755`.

These are exactly the separately reviewed candidates. All fifteen effective implementation SHA256s match the final inventory; all imports remain unchanged. The inventory is blob `0de06077796e9744f69189354ec3bc6db27b3120`, SHA256 `fcecace514245f86dfc8d686f75a61537aca0f4a3b0531d1382578070f644ad4`.

All five configuration/controller hashes and four verifier-input hashes/blobs match the actual immutable source. Only the inventory changes among verifier inputs. The runtime evidence verifier, common gate and audit parser remain unchanged. The unchanged contribution blob is `06ba44ff062aabec7db22563447712e26e6e7fc7`.

The scope remains 15 implementation origins, 81 public heads, 11 expanded definitions, and sixteen full-fresh roots including Audit. The earlier aggregate source review records the unchanged source-head/definition inventories, exact three SHA substitutions and preserved evidence packet; it is included in the proof commit as `v9-independent-source-review.md` and its JSON companion.

## Authenticated combined v8 donor

The sole donor is run `48483109978`, attempt 1, helper `a40ff3b9acaebe232d382e1533e3ddc200f11928`, proof `2e643d5d167c11de370b4cca5cc3dbfd63384245`, native artifact `16373070850`.

I independently re-fetched its final live run metadata and confirmed completed/failure at the expected helper. The failure is the preserved compiler outcome; it does not invalidate authenticated dependency-cache progress and does not confer proof acceptance.

| Layer | Bytes | SHA256 |
| --- | ---: | --- |
| Native artifact ZIP | 3,636,607,534 | `1bc9e03179de4d00fa9bc11cca52327281652d8180f482ce25eea62751fb8c80` |
| Inner checkpoint | 3,636,607,176 | `f97ffe5712c7cf2e05cdf3c480975408fb07a61dfb4411a99f60e32a3d3a4441` |

The small diagnostic and status archives were independently authenticated in the durable v8 evidence review. Their guards agree; their receipt supplies the inner checkpoint identity. The large native archive was not downloaded locally.

The final exporter retains all producer/repository/run/attempt/workflow/branch/conclusion, outer/inner hash, checkpoint marker, source/compiler/platform/configuration and membership guards before the unchanged common restorer. The restorer retains per-file hash and conflict checks. Metadata alone does not admit a cache.

## Unchanged gates and limits

The 64 explicit dependency targets remain in stage sizes `5,16,8,1,1,1,1,1,1,9,20`. There is no added dependency scope. Every stage requires its complete outside direct-import no-build guard. Every owned root independently requires all its direct imports before an explicit one-root common-controller build.

The full fresh build remains gated on all fifteen owned incremental passes and the complete non-owned boundary. It requests exactly the fifteen implementations plus Audit. The pinned runtime verifier runs only after fresh success while original runtime paths exist; independent exhaustive transcript and original-contract review are still required. Compilation limits, timeout cleanup, disk-space gate, common checkpoint writer and narrow evidence uploads are unchanged.

No source, proof/helper ref, native cache or compiler process was mutated by this review. Helper publication was performed separately under the already authorized leased update. The helper PR remains verification-only and must never be merged.
